module

public import DigraphCycleBound.Geometry
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Finset.SDiff
public import Mathlib.Tactic.Push

@[expose] public section

/-! This file defines the unit counts of Section 1.2 and proves the rounding step after (14) in
Section 3.2 for rational right probabilities using the fixed λ from RationalTransfer. Read
Proof/FlankRounding.lean next for rounding with product prices and a separate pivot. -/

open Finset CycleBound.Internal.RationalTransfer
open scoped Classical
noncomputable section
namespace CycleBound.Graph
variable {V : Type*} (D : Graph V) (S : Finset V) (i j k : V)

/-- For an ordered cut (L,T), edges T L counts the backward arcs e(T,L) from right to left at
unit prices, with prodEdges giving the product-price version e_z. -/
def edges (T L : Finset V) : ℚ :=
  ∑ x ∈ T, ∑ y ∈ L, if D.edge x y then 1 else 0

/-- The unit count of ordered holes in T × L gives u(L,T) once per crossing hole on disjoint
sides, with prodHoles giving the product-price version u_z. -/
def missing (T L : Finset V) : ℚ :=
  ∑ x ∈ T, ∑ y ∈ L, if D.gap x y then 1 else 0

/-- The unit count γ of unordered holes in S halves the ordered count on S × S, with
weightedGamma giving the product-price version γ_z. -/
def gamma : ℚ := D.missing S S / 2

/-- A proper ordered cut (L,T) in Section 1.2 partitions S into two nonempty blocks with L
first, even when a block has zero mass. -/
def Proper (S L T : Finset V) : Prop :=
  L.Nonempty ∧ T.Nonempty ∧ Disjoint L T ∧ L ∪ T = S

/-- For i on the right and j on the left, the unit cost in (14) charges λ for an arc i → j,
credits one for a hole and otherwise contributes zero. -/
def coeff := (if D.edge i j then lam else 0) - (if D.gap i j then (1:ℚ) else 0)

/-- With independent right probabilities p (π in Section 3.2), the unit-price polynomial (14)
gives the expected backward-arc charge minus the expected number of crossing holes on S. -/
def cost (p : V → ℚ) := ∑ x ∈ S, ∑ y ∈ S, D.coeff x y*p x*(1-p y)

/-- Exchanging the two sets preserves the ordered hole count, so missing T L agrees with the
paper’s order u(L,T) for a cut. -/
lemma missing_comm (L : Finset V) : D.missing S L = D.missing L S := by
  unfold missing
  rw [sum_comm]
  exact sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦
    if_congr ⟨D.flip,D.flip⟩ rfl rfl

/-- The hole count is nonnegative for any two sets, including the repeated set used to count γ. -/
lemma missing_nn (L : Finset V) : 0 ≤ D.missing S L := by
  apply sum_nonneg
  intro x _
  apply sum_nonneg
  intro y _
  split <;> norm_num

/-- A vertex paired with itself contributes neither an arc nor a hole, removing the only
possible quadratic term in its own right probability. -/
lemma coeff_self : D.coeff i i = 0 := by simp [coeff]

/-- With all other choices fixed, the cost interpolates between placing i left and placing it
right, so one endpoint costs at most the current average. -/
lemma affine (p : V → ℚ) :
    D.cost S p = (1-p i)*D.cost S (Function.update p i 0) +
      p i*D.cost S (Function.update p i 1) := by
  unfold cost
  simp only [mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
  by_cases hx : x = i <;> by_cases hy : y = i <;>
    simp [hx,hy,Function.update,coeff_self] <;> ring

/-- The rounding step after (14) assigns each vertex in A to a side without increasing cost,
preserving every forced choice and every probability outside A. -/
lemma round (A : Finset V) (p : V → ℚ) (hp : ∀ x, UnitFrac (p x)) :
    ∃ q, D.cost S q ≤ D.cost S p ∧
      (∀ x ∈ A, q x = 0 ∨ q x = 1) ∧ (∀ x ∉ A, q x = p x) ∧
      (∀ x, p x = 0 ∨ p x = 1 → q x = p x) := by
  induction A using Finset.induction_on generalizing p with
  | empty => exact ⟨p,le_rfl,by simp,by simp,by simp⟩
  | @insert x A hx ih =>
    have get : ∃ t : ℚ, (t = 0 ∨ t = 1) ∧
        D.cost S (Function.update p x t) ≤ D.cost S p ∧
        (p x = 0 ∨ p x = 1 → t = p x) := by
      by_cases h : p x = 0 ∨ p x = 1
      · exact ⟨p x,h,by simp,fun _ ↦ rfl⟩
      have ha := D.affine S x p
      rcases le_total (D.cost S (Function.update p x 0)) (D.cost S (Function.update p x 1))
        with hc | hc
      · exact ⟨0,Or.inl rfl,by linarith only [ha,mul_le_mul_of_nonneg_left hc (hp x).lo],
          fun a ↦ (h a).elim⟩
      have hmul := mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr (hp x).hi)
      exact ⟨1,Or.inr rfl,by linarith only [ha,hmul],fun a ↦ (h a).elim⟩
    obtain ⟨t,ht,he,hp'⟩ := get
    have hu : ∀ y, UnitFrac (Function.update p x t y) := by
      intro y
      by_cases hy : y = x
      · rw [hy,Function.update_self]
        rcases ht with rfl | rfl <;> constructor <;> norm_num
      simpa [hy] using hp y
    obtain ⟨q,hq,hA,hB,hC⟩ := ih _ hu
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

/-- When the right probabilities on S are zero or one, the polynomial gives exactly λe − u for
the resulting blocks, with probability one marking the right block T. -/
lemma cost_binary (p : V → ℚ) (hp : ∀ x ∈ S, p x = 0 ∨ p x = 1) :
    D.cost S p = lam*D.edges (S.filter fun x ↦ p x = 1) (S.filter fun x ↦ p x = 0)
      - D.missing (S.filter fun x ↦ p x = 1) (S.filter fun x ↦ p x = 0) := by
  have hh (x : V) (a : ℚ) : lam * (if p x = 1 then a else 0) =
      if p x = 1 then lam*a else 0 := by split <;> simp
  unfold edges missing cost
  simp only [sum_filter,mul_sum,← sum_sub_distrib,hh]
  refine sum_congr rfl fun x hx ↦ ?_
  rcases hp x hx with H | H
  · simp [H]
  simp only [H,ite_true,← sum_sub_distrib,mul_one]
  refine sum_congr rfl fun y hy ↦ ?_
  rcases hp y hy with J | J <;> simp [J,coeff,mul_ite]
