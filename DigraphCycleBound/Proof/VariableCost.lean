module

public import DigraphCycleBound.Proof.SlopeOne

@[expose] public section

/-! This file rounds the cost in Section 3.2 at a chosen arc multiplier for Theorem 10 in
Appendix B.1. For cuts the pivot can be rounded with the other vertices. For feedback the fair
experiment leaves the pivot between the two rounded blocks. Read
DigraphCycleBound/Interpolation.lean next for the feedback bounds and
DigraphCycleBound/CutInterval.lean for the choice of a cut at the requested slope. -/

open Finset CycleBound.Internal
open scoped Classical
noncomputable section
namespace CycleBound.Graph.Interpolation

variable {V : Type*} (D : Graph V) (S : Finset V) (z : V → ℝ)
variable (a : ℝ) (i : V) (p : V → ℝ)

/-- In the expected cost (14), p gives the independent right probabilities π on the supplied set
and a stands for the arc multiplier λ, written 1/t in Appendix B.1, while Section 3.2 uses a for
the hit amplitude. -/
def cost :=
  plane S z fun x y ↦ ((if D.edge x y then a else 0) -
    (if D.gap x y then (1:ℝ) else 0))*(p x*(1-p y))

/-- With the other probabilities fixed, the cost is affine in pᵢ, so rounding i to the cheaper
side cannot raise the cost when pᵢ lies in the unit interval. -/
lemma affine :
    cost D S z a p = (1-p i)*cost D S z a (Function.update p i 0) +
      p i*cost D S z a (Function.update p i 1) := by
  simp only [cost,plane,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
  by_cases hx : x = i <;> by_cases hy : y = i <;>
    simp [hx,hy,Function.update] <;> ring

/-- Once all choices are zero or one, the cost charges the arcs from the ones in T to the zeros
in L at multiplier a and credits each crossing hole once. -/
lemma binary (hp : ∀ x ∈ S, p x = 0 ∨ p x = 1) :
    cost D S z a p =
      a*D.prodEdges z (S.filter fun x ↦ p x = 1) (S.filter fun x ↦ p x = 0) -
        D.prodHoles z (S.filter fun x ↦ p x = 1) (S.filter fun x ↦ p x = 0) := by
  simp only [cost,plane,prodEdges,prodHoles,sum_filter,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun x hx ↦ ?_
  rcases hp x hx with H | H
  · simp [H]
  simp only [H,ite_true,one_mul,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun y hy ↦ ?_
  rcases hp y hy with J | J
  · simp only [J,sub_zero,mul_one,ite_true]
    split_ifs <;> ring
  simp [J]

/-- Rounding the right probabilities gives a partition of S that respects every forced choice
and costs at most the mean, although either side may be empty. -/
lemma rounded (hp : ∀ x, Internal.UnitFrac (p x)) :
    ∃ L T, Disjoint L T ∧ L ∪ T = S ∧ (∀ x ∈ L, p x ≠ 1) ∧ (∀ x ∈ T, p x ≠ 0) ∧
      a*D.prodEdges z T L - D.prodHoles z T L ≤ cost D S z a p := by
  obtain ⟨q,hq,hb,_,hf⟩ := round_affine S (cost D S z a)
    (fun x _ ↦ affine D S z a x) p hp
  rw [binary D S z a q hb] at hq
  refine ⟨S.filter fun x ↦ q x = 0,S.filter fun x ↦ q x = 1,?_,?_,?_,?_,hq⟩
  · apply disjoint_left.mpr
    intro x h₁ h₂
    exact zero_ne_one ((mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2)
  · ext x
    simp only [mem_union,mem_filter]
    exact ⟨fun h ↦ h.elim And.left And.left,fun h ↦
      (hb x h).elim (fun e ↦ Or.inl ⟨h,e⟩) (fun e ↦ Or.inr ⟨h,e⟩)⟩
  · intro x hx e
    exact zero_ne_one (((mem_filter.mp hx).2.symm.trans (hf x (Or.inr e))).trans e)
  intro x hx e
  exact one_ne_zero (((mem_filter.mp hx).2.symm.trans (hf x (Or.inl e))).trans e)

/-- At multiplier one, including the fair pivot creates no backward arc and credits half the
incident hole price Iᵢ, so erasing it increases the expected cost by Iᵢ/2. -/
lemma fair_erase (hi : i ∈ S) :
    cost D S z 1 (fair D i) =
      cost D (S.erase i) z 1 (fair D i) - D.incidentMass S z i/2 := by
  unfold cost plane
  rw [peel_field S i hi (fun x y ↦ z x*z y*
    (((if D.edge x y then (1:ℝ) else 0) - (if D.gap x y then 1 else 0))*
      (fair D i x*(1-fair D i y)))) (by simp)]
  conv_rhs => rw [D.incident_eq,sub_eq_add_neg,sum_div,← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun x _ ↦ ?_
  by_cases g : D.gap i x
  · simp [fair,g,D.flip g,g.2.1,g.2.2]
    ring
  have g' : ¬D.gap x i := fun e ↦ g (D.flip e)
  by_cases e : D.edge i x
  · simp [fair,g,g',e,D.asymm e]
  by_cases f : D.edge x i <;> simp [fair,g,g',e,f]

/-- For the feedback step of Theorem 10, rounding the fair choices with i set aside gives outer
blocks whose backward arc price minus their crossing hole price is at most the fair outer mean. -/
lemma fair_flanks (hi : i ∈ S) :
    ∃ L T, D.Flanks S i L T ∧
      D.prodEdges z T L - D.prodHoles z T L ≤
        D.outerMean S z i (score D (fun i j k ↦ fair D i j*(1-fair D i k)) 1) := by
  obtain ⟨L,T,hd,hu,hl,hr,h⟩ := rounded D (S.erase i) z 1 (fair D i) (fair_ok D i)
  refine ⟨L,T,⟨hd,hu,fun x hx e ↦ hl x hx ((fair_marginals D).out i x e),
    fun x hx e ↦ hr x hx ((fair_marginals D).incoming e)⟩,?_⟩
  change _ ≤ cost D S z 1 (fair D i) + D.incidentMass S z i/2
  rw [fair_erase D S z i hi,sub_add_cancel]
  rwa [one_mul] at h

end CycleBound.Graph.Interpolation
