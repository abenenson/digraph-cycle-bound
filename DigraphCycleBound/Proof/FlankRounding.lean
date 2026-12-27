module

public import DigraphCycleBound.Proof.PivotRows
public import DigraphCycleBound.Proof.WeightedRecursion

@[expose] public section

/-! Section 3.2 rounds the conditional cost in (14) to actual outer blocks while keeping the
pivot’s neighbors on their forced sides. Read FlankEstimate.lean next for the bound on the sum
of outer costs in (5). -/

open Finset
open scoped Classical
noncomputable section
namespace CycleBound.Graph
open CycleBound.Internal

variable {V K : Type*} [Field K]
variable (D : Graph V) (S : Finset V) (z : V → K) (τ : Scale) (i j k : V)

/-- With p giving the right probabilities π and τ selecting the slope, this is the
product-weighted cost polynomial (14) on the supplied set, which can still include the pivot. -/
def productCost (p : V → K) :=
  plane S z fun x y ↦ D.pivotCoeff (K := K) τ x y * (p x * (1-p y))

/-- The diagonal coefficient vanishes, so changing one right probability interpolates linearly
between the costs of its two placements. -/
lemma product_affine (p : V → K) :
    D.productCost S z τ p = (1-p i)*D.productCost S z τ (Function.update p i 0) +
      p i*D.productCost S z τ (Function.update p i 1) := by
  simp only [productCost,plane,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
  by_cases hx : x = i <;> by_cases hy : y = i <;>
    simp [hx,hy,Function.update,pivot_self] <;> ring

variable [LinearOrder K] [IsStrictOrderedRing K]

omit [IsStrictOrderedRing K] in
/-- Once every probability is zero or one, the polynomial gives the actual outer cost with the
zeros on the left and the ones on the right. -/
lemma product_binary (p : V → K) (hp : ∀ x ∈ S, p x = 0 ∨ p x = 1) :
    D.productCost S z τ p =
      D.outerCost z τ (S.filter fun x ↦ p x = 0) (S.filter fun x ↦ p x = 1) := by
  simp only [productCost,plane,outerCost,prodEdges,prodHoles,sum_filter,mul_sum,
    ← sum_sub_distrib]
  refine sum_congr rfl fun x hx ↦ ?_
  rcases hp x hx with H | H
  · simp [H]
  simp only [H,ite_true,one_mul,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun y hy ↦ ?_
  rcases hp y hy with J | J
  · simp only [J,sub_zero,mul_one,ite_true,pivotCoeff]
    split_ifs <;> ring
  simp [J]

/-- With its neighbors fixed, a fair pivot contributes no backward arc and credits half its
incident hole price Iᵢ, so removing it adds Iᵢ/2 to the cost. -/
lemma product_erase (hi : i ∈ S) (p : V → K) (hp : p i = 1/2)
    (hl : ∀ x, D.edge x i → p x = 0) (hr : ∀ x, D.edge i x → p x = 1) :
    D.productCost S z τ p = D.productCost (S.erase i) z τ p - D.incidentMass S z i/2 := by
  unfold productCost plane
  rw [peel_field S i hi (fun x y ↦
    z x*z y*(D.pivotCoeff (K := K) τ x y * (p x * (1-p y)))) (by simp [pivot_self])]
  conv_rhs => rw [D.incident_eq,sub_eq_add_neg,sum_div,← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun x _ ↦ ?_
  by_cases g : D.gap i x
  · simp only [pivotCoeff,hp,ite_eq_left g,ite_eq_left (D.flip g),
      ite_eq_right g.2.1,ite_eq_right g.2.2]
    ring
  have g' : ¬D.gap x i := fun e ↦ g (D.flip e)
  by_cases e : D.edge i x
  · simp [pivotCoeff,g,g',e,D.asymm e,hr x e]
  by_cases a : D.edge x i
  · simp [pivotCoeff,g,g',e,a,hl x a]
  simp [pivotCoeff,g,g',e,a]

/-- A separately affine objective can be rounded on A without increasing it or changing any
fixed endpoint or any coordinate outside A. -/
lemma round_affine (A : Finset V) (F : (V → K) → K)
    (aff : ∀ x ∈ A, ∀ p, F p = (1-p x)*F (Function.update p x 0) +
      p x*F (Function.update p x 1))
    (p : V → K) (hp : ∀ x, Internal.UnitFrac (p x)) :
    ∃ q, F q ≤ F p ∧
      (∀ x ∈ A, q x = 0 ∨ q x = 1) ∧ (∀ x ∉ A, q x = p x) ∧
      (∀ x, p x = 0 ∨ p x = 1 → q x = p x) := by
  induction A using Finset.induction_on generalizing p with
  | empty => exact ⟨p,le_rfl,by simp,by simp,by simp⟩
  | @insert x A hx ih =>
    have get : ∃ t : K, (t = 0 ∨ t = 1) ∧
        F (Function.update p x t) ≤ F p ∧
        (p x = 0 ∨ p x = 1 → t = p x) := by
      by_cases h : p x = 0 ∨ p x = 1
      · exact ⟨p x,h,by simp,fun _ ↦ rfl⟩
      have ha := aff x (mem_insert_self _ _) p
      rcases le_total (F (Function.update p x 0)) (F (Function.update p x 1))
        with hc | hc
      · exact ⟨0,Or.inl rfl,by linarith only [ha,mul_le_mul_of_nonneg_left hc (hp x).lo],
          fun a ↦ (h a).elim⟩
      have hmul := mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr (hp x).hi)
      exact ⟨1,Or.inr rfl,by linarith only [ha,hmul],fun a ↦ (h a).elim⟩
    obtain ⟨t,ht,he,hp'⟩ := get
    have hu : ∀ y, Internal.UnitFrac (Function.update p x t y) := by
      intro y
      by_cases hy : y = x
      · rw [hy,Function.update_self]
        rcases ht with rfl | rfl <;> constructor <;> norm_num
      simpa [hy] using hp y
    obtain ⟨q,hq,hA,hB,hC⟩ := ih (fun y hy ↦ aff y (mem_insert_of_mem hy)) _ hu
    refine ⟨q,hq.trans he,?_,?_,?_⟩
    · intro y hy
      rcases mem_insert.mp hy with rfl | hy
      · rw [hB _ hx,Function.update_self]; exact ht
      exact hA y hy
    · intro y hy
      simp only [mem_insert,not_or] at hy
      rw [hB y hy.2,Function.update_of_ne hy.1]
    · intro y hy
      have ht' : Function.update p x t y = p y := by
        by_cases e : y = x
        · subst y; rw [Function.update_self,hp' hy]
        exact Function.update_of_ne e _ _
      rw [hC y (by rw [ht']; exact hy),ht']

/-- Rounding only the vertices other than i as in Section 3.2 produces valid outer blocks whose
cost Cᵢ is at most the full polynomial cost plus Iᵢ/2. -/
theorem round_product_flanks (hi : i ∈ S) (p : V → K) (hp : ∀ x, Internal.UnitFrac (p x))
    (fair : p i = 1/2) (hl : ∀ x, D.edge x i → p x = 0) (hr : ∀ x, D.edge i x → p x = 1) :
    ∃ L T, D.Flanks S i L T ∧
      D.outerCost z τ L T ≤ D.productCost S z τ p + D.incidentMass S z i/2 := by
  obtain ⟨q,hq,hb,_,hf⟩ := round_affine (S.erase i) (D.productCost (S.erase i) z τ)
    (fun x _ ↦ D.product_affine _ z τ x) p hp
  rw [D.product_binary _ z τ q hb] at hq
  refine ⟨(S.erase i).filter fun x ↦ q x = 0,(S.erase i).filter fun x ↦ q x = 1,
    ⟨?_,?_,?_,?_⟩,?_⟩
  · apply disjoint_left.mpr
    intro x h₁ h₂
    exact zero_ne_one ((mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2)
  · ext x
    simp only [mem_union,mem_filter]
    exact ⟨fun h ↦ h.elim And.left And.left,fun h ↦
      (hb x h).elim (fun e ↦ Or.inl ⟨h,e⟩) (fun e ↦ Or.inr ⟨h,e⟩)⟩
  · intro x hx e
    exact zero_ne_one (((mem_filter.mp hx).2.symm.trans (hf x (Or.inr (hr x e)))).trans (hr x e))
  · intro x hx e
    exact one_ne_zero (((mem_filter.mp hx).2.symm.trans (hf x (Or.inl (hl x e)))).trans (hl x e))
  rw [D.product_erase S z τ i hi p fair hl hr,sub_add_cancel]
  exact hq
