module

public import DigraphCycleBound.Proof.VariableCost

@[expose] public section

/-! This file proves the feedback bounds of Theorem 10 in Appendix B.1 for slopes from 173/246
to 1. Independent fair choices give the endpoint at one, and both endpoints bound the same
minimum β_z even at zero total mass. The unit four-cycle shows the correction is sharp. Read
CutInterval.lean next for the cut part of Theorem 10. -/

open Finset
open scoped Classical
noncomputable section
namespace CycleBound.Graph

variable {V : Type*} (D : Graph V) (S : Finset V) (z : V → ℝ)

namespace Interpolation

/-- Nonnegative vertex masses give a nonnegative hole price γ_z, so increasing the slope
preserves the uniform feedback bound. -/
lemma gamma_nonneg (hz : ∀ x ∈ S, 0 ≤ z x) : 0 ≤ D.weightedGamma S z := by
  have h : 0 ≤ D.prodHoles z S S :=
    sum_nonneg fun i hi ↦ sum_nonneg fun j hj ↦ by
      split
      · exact mul_nonneg (hz i hi) (hz j hj)
      exact le_rfl
  rw [D.prodHoles_weighted] at h
  linarith only [h]

/-- The main bound supplies ranks in the unit interval for either child of the split, with
deletion price at most the price of its internal holes. -/
lemma child (hz : ∀ x ∈ S, 0 ≤ z x) :
    ∃ r, (∀ x, UnitFrac (r x)) ∧ D.prodLoss z r S S ≤ D.weightedGamma S z := by
  obtain ⟨r,hr,h,_⟩ := D.ranks_of_outer S z .primary hz
    (fun A ha ↦ D.outer_estimate A z .primary (fun x hx ↦ hz x (ha hx)))
  simp only [Internal.Scale.p,Internal.Scale.q] at h
  exact ⟨r,hr,by linarith only [h,gamma_nonneg D S z hz]⟩

/-- Placing i between the two ranked children bounds the minimum deletion price plus the
incident hole price Iᵢ by γ_z plus the expected outer cost under independent fair choices at
slope one. -/
lemma per_pivot (hz : ∀ x ∈ S, 0 ≤ z x) (i : V) (hi : i ∈ S) :
    D.weightedBeta S z + D.incidentMass S z i ≤ D.weightedGamma S z +
      D.outerMean S z i (score D (fun i j k ↦ fair D i j*(1-fair D i k)) 1) := by
  obtain ⟨L,T,hf,h⟩ := fair_flanks D S z i hi
  have sub : L ∪ T ⊆ S := by rw [hf.2.1]; exact erase_subset _ _
  obtain ⟨p,hp,a⟩ := child D L z (fun x hx ↦ hz x (sub (mem_union_left T hx)))
  obtain ⟨q,hq,b⟩ := child D T z (fun x hx ↦ hz x (sub (mem_union_right L hx)))
  obtain ⟨r,_,e⟩ := D.prod_flanks S i z hi L T hf p q hp hq
  have g := D.weightedGamma_erase S i z hi
  rw [← hf.2.1,D.weightedGamma_split z L T hf.1] at g
  have u := D.weightedBeta_le S z _ (D.is_feedback S r)
  rw [← D.prodLoss_back,e] at u
  linarith only [a,b,g,u,h]

end Interpolation

/-- Slope one from independent fair coins on the nonneighbors.
Summation with pivot weights avoids dividing by the total mass. -/
theorem fair_weighted_feedback (hz : ∀ x ∈ S, 0 ≤ z x) :
    vertexMass S z * D.weightedBeta S z + D.holeMoment S z ≤
      vertexMass S z * D.weightedGamma S z := by
  have h := sum_le_sum fun i hi ↦
    mul_le_mul_of_nonneg_left (Interpolation.per_pivot D S z hz i hi) (hz i hi)
  simp only [mul_add,sum_add_distrib,← sum_mul] at h
  unfold vertexMass holeMoment
  linarith only [h,Interpolation.fair_mean D S z hz]

/-- For every slope t from 173/246 to 1, Theorem 10 bounds the minimum deletion price by t times
the hole price and saves a further (2t−1)H in the bound for Wβ_z at every order. -/
theorem weighted_feedback_at (hz : ∀ x ∈ S, 0 ≤ z x)
    (t : ℝ) (lo : 173/246 ≤ t) (hi : t ≤ 1) :
    D.weightedBeta S z ≤ t * D.weightedGamma S z ∧
    vertexMass S z * D.weightedBeta S z + (2*t-1)*D.holeMoment S z ≤
      t * vertexMass S z * D.weightedGamma S z := by
  obtain ⟨u,h⟩ := D.primary_weighted_feedback S z hz
  constructor
  · linarith only [u,mul_le_mul_of_nonneg_right lo (Interpolation.gamma_nonneg D S z hz)]
  have left := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hi)
  have right := mul_le_mul_of_nonneg_left (D.fair_weighted_feedback S z hz) (sub_nonneg.mpr lo)
  linarith only [left,right]

/-- At unit masses W = n and H = 2γ, so Theorem 10 gives the uniform deletion bound and a saving
of (4t−2)γ in the bound for nβ at every order. -/
theorem unit_feedback_at (t : ℝ) (lo : 173/246 ≤ t) (hi : t ≤ 1) :
    (D.beta S : ℝ) ≤ t*(D.gamma S : ℝ) ∧
    (S.card : ℝ)*(D.beta S : ℝ) + (4*t-2)*(D.gamma S : ℝ) ≤
      t*(S.card : ℝ)*(D.gamma S : ℝ) := by
  have h := D.weighted_feedback_at S (fun _ ↦ 1) (by simp) t lo hi
  rw [D.holeMoment_unit,D.weightedBeta_unit,D.weightedGamma_unit] at h
  simp only [vertexMass,sum_const,nsmul_eq_mul,mul_one] at h
  exact ⟨h.1,by linarith only [h.2]⟩

/-- For n ≥ 2, dividing the finite unit bound of Theorem 10 by n lowers the coefficient of γ
from t by (4t−2)/n. -/
theorem feedback_rate_at (n : 2 ≤ S.card) (t : ℝ) (lo : 173/246 ≤ t) (hi : t ≤ 1) :
    (D.beta S : ℝ) ≤ (t-(4*t-2)/(S.card : ℝ))*(D.gamma S : ℝ) := by
  have hn : 0 < (S.card : ℝ) := by exact_mod_cast (show 0 < S.card by omega)
  apply le_of_mul_le_mul_left _ hn
  rw [← mul_assoc,mul_sub,mul_div_cancel₀ _ hn.ne']
  linarith only [(D.unit_feedback_at S t lo hi).2]

open FourCycle in
/-- The unit four-cycle of Proposition 8 needs one deletion and has two holes, so its finite
feedback equation with coefficient 2t−1 on H holds with equality for every real t. -/
theorem FourCycle.weighted_feedback_eq (t : ℝ) :
    vertexMass vertices (fun _ ↦ (1:ℝ)) * four.weightedBeta vertices (fun _ ↦ 1) +
      (2*t-1)*four.holeMoment vertices (fun _ ↦ 1) =
      t*vertexMass vertices (fun _ ↦ (1:ℝ))*four.weightedGamma vertices (fun _ ↦ 1) := by
  rw [four.holeMoment_unit,four.weightedBeta_unit,four.weightedGamma_unit,
    beta_eq,holes]
  norm_num [vertexMass,size]
  ring

/-- Theorem 10 attains the ceiling from Proposition 8 at each slope t in [173/246, 1], making
2t−1 the largest coefficient of H valid across all orders n ≥ 2, even on natural-number
vertices. -/
theorem weighted_feedback_sharp (t : ℝ) (lo : 173/246 ≤ t) (hi : t ≤ 1) :
    IsGreatest {c : ℝ | ∀ (G : Graph ℕ) (A : Finset ℕ) (w : ℕ → ℝ),
      2 ≤ A.card → (∀ i ∈ A, 0 ≤ w i) →
        vertexMass A w*G.weightedBeta A w + c*G.holeMoment A w ≤
          t*vertexMass A w*G.weightedGamma A w} (2*t-1) :=
  ⟨fun G A w _ hw ↦ (G.weighted_feedback_at A w hw t lo hi).2,
    fun c hc ↦ weighted_correction_le t c hc⟩

end CycleBound.Graph
