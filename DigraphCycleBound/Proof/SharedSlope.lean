module

public import DigraphCycleBound.Proof.VariableCost

@[expose] public section

/-! Appendix B.1 proves the cut part of Theorem 10 by varying the backward arc multiplier λ
while keeping the main experiment fixed. This file interpolates the expected cost including fair
placement of the pivot. Read CutInterval.lean next to see how to select a proper cut at the
chosen slope. -/

open Finset CycleBound.Internal
open scoped Classical
noncomputable section
namespace CycleBound.Graph.Interpolation

variable {V : Type*} (D : Graph V) (S : Finset V) (z : V → ℝ) (i j k : V)

/-- For distinct vertices j and k away from pivot i, χᵢ in (11) is the probability that the main
experiment puts j on the right and k on the left. -/
def cross :=
  D.pivotCenter S z .primary i j*(1-D.pivotCenter S z .primary i k) -
    D.pivotCov S z .primary (D.flankJoint S z) i j k/4

/-- For distinct j and k away from the pivot, the product in (14) gives their right-left
probability conditional on sample e and sign s. -/
def draw (e : V × V) (s : ℝ) :=
  D.flankProb S z .primary i e s j*(1-D.flankProb S z .primary i e s k)

/-- Averaging draw over both signs and then over samples with flankMean, the product-mass
counterpart of the unit average avg, gives cross as in (11). -/
lemma cross_mean :
    D.flankMean S z i (fun e ↦ (draw D S z i j k e 1 + draw D S z i j k e (-1))/2) =
      cross D S z i j k := by
  have eq (e : V × V) :
      (draw D S z i j k e 1 + draw D S z i j k e (-1))/2 =
      D.pivotCenter S z .primary i j*(1-D.pivotCenter S z .primary i k) -
        (1/4)*(D.flankDelta S z .primary i j e*D.flankDelta S z .primary i k e) := by
    unfold draw flankProb
    ring
  simp only [eq,flankMean_sub,flankMean_const,flankMean_scale,flankMean_delta,cross]
  ring

/-- The right-left probability lies between zero and the probability that j goes right, which
lets the first hole credit cover the single arc in Appendix B.1. -/
lemma cross_bounds (hz : ∀ x ∈ S, 0 ≤ z x) :
    0 ≤ cross D S z i j k ∧ cross D S z i j k ≤ D.pivotCenter S z .primary i j := by
  have bound (e : V × V) (s : ℝ) (hs : s = 1 ∨ s = -1) :
      0 ≤ draw D S z i j k e s ∧
      draw D S z i j k e s ≤ D.flankProb S z .primary i e s j := by
    have x := D.flankProb_ok S z .primary i j hz e s hs
    have y := D.flankProb_ok S z .primary i k hz e s hs
    exact ⟨mul_nonneg x.lo (sub_nonneg.mpr y.hi),
      mul_le_of_le_one_right x.lo (sub_le_self _ y.lo)⟩
  rw [← cross_mean]
  constructor
  · rw [← D.flankMean_const S z i 0]
    apply D.flankMean_mono S z i hz
    intro e
    linarith only [(bound e 1 (Or.inl rfl)).1,(bound e (-1) (Or.inr rfl)).1]
  rw [← D.flankMean_const S z i (D.pivotCenter S z .primary i j)]
  apply D.flankMean_mono S z i hz
  intro e
  have u := (bound e 1 (Or.inl rfl)).2
  have v := (bound e (-1) (Or.inr rfl)).2
  unfold flankProb at u v
  linarith only [u,v]

/-- The main experiment has the complementary right probabilities, forced neighbor placements
and crossing bounds needed for the calculation at multiplier one. -/
lemma shared_marginals (hz : ∀ x ∈ S, 0 ≤ z x) :
    Marginals D (D.pivotCenter S z .primary) (cross D S z) where
  self i := by simp [pivotCenter]
  rev i j := by
    by_cases g : D.gap i j
    · simp only [pivotCenter,ite_eq_left g,ite_eq_left (D.flip g),
        D.pathBias_rev S z i j,Internal.P]
      ring
    have h : ¬D.gap j i := fun e ↦ g (D.flip e)
    by_cases e : D.edge i j
    · simp [pivotCenter,g,h,e,D.asymm e]
    by_cases f : D.edge j i <;> norm_num [pivotCenter,g,h,e,f]
  out i j e := by simp [pivotCenter,D.ng e,e]
  low i j k := (cross_bounds D S z i j k hz).1
  high i j k := (cross_bounds D S z i j k hz).2
  fixed i j k h := by
    rcases h with h | h <;> simp [cross,pivotCov,h]

/-- For the main experiment, the nonnegative coefficient b of the path bias makes paired paths
contribute at most zero and gives F(1) ≤ 0 in Appendix B.1. -/
lemma shared_endpoint (hz : ∀ x ∈ S, 0 ≤ z x) :
    (∑ i ∈ S, z i * D.outerMean S z i (score D (cross D S z) 1)) ≤ 0 := by
  apply endpoint D S z _ _ hz (shared_marginals D S z hz) (Scale.primary.biasSlope ℝ)
  · norm_num [Scale.biasSlope,Scale.mu,Scale.lam,Scale.p,Scale.q]
  intro i j g
  simp only [pivotCenter,ite_eq_left g,Internal.P]
  ring

/-- At multiplier 246/173 the triple estimates and diagonal bound keep the weighted sum F of
expected outer costs at most μH before rounding. -/
lemma shared_primary (hz : ∀ x ∈ S, 0 ≤ z x) :
    (∑ i ∈ S, z i * D.outerMean S z i (score D (cross D S z) (246/173))) ≤
      (246/173-1)*D.holeMoment S z := by
  have u := D.mean_le_diagonal S z .primary (D.pivotScore S z .primary (D.flankJoint S z))
    hz (fun i hi j hj k hk ↦ D.pivot_nonpos S z .primary _ i j k hz
      (D.sampled_inputs S z .primary hz) hi hj hk)
  exact (le_trans (le_add_of_nonneg_right (D.fee_nonneg S z .primary hz)) u).trans
    (D.diagonal_total_le S z .primary hz)

variable (a : ℝ)

/-- With the probabilities fixed, the expected cost is affine in the arc multiplier λ, written a
here and distinct from the hit amplitude in Section 3. -/
lemma total_affine :
    cube S z (score D (cross D S z) a) =
      cube S z (score D (cross D S z) 1) +
      (a-1)*cube S z (fun i j k ↦ if D.edge j k then cross D S z i j k else 0) := by
  simp only [cube,score,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ ?_
  split_ifs <;> ring

/-- For Theorem 10, interpolating the two bounds on F and crediting H/2 for fair pivot placement
bounds the total expected cut cost by (λ − 3/2)H throughout the interval. -/
theorem shared_mean (hz : ∀ x ∈ S, 0 ≤ z x) (lo : 1 ≤ a) (hi : a ≤ 246/173) :
    cube S z (score D (cross D S z) a) ≤ (a-3/2)*D.holeMoment S z := by
  have h := shared_primary D S z hz
  have e := shared_endpoint D S z hz
  rw [D.mean_total,total_affine] at h
  rw [D.mean_total] at e
  have inc : cube S z (fun i j k ↦ D.incidentEntry i j k ℝ) = D.holeMoment S z/2 := by
    rw [cube_rows,holeMoment,sum_div]
    exact sum_congr rfl fun i hi ↦ by rw [D.incident_row S z i hi,mul_div_assoc]
  rw [inc] at e h
  rw [total_affine]
  linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr lo),
    mul_le_mul_of_nonneg_left e (sub_nonneg.mpr hi)]

/-- Averaging the conditional cost over the common sign and the sample gives the sum of the
expected ordered pair costs at one pivot before rounding. -/
lemma cost_mean :
    D.flankMean S z i (fun e ↦
      (cost D S z a (D.flankProb S z .primary i e 1) +
       cost D S z a (D.flankProb S z .primary i e (-1)))/2) =
      plane S z (score D (cross D S z) a i) := by
  have eq (e : V × V) :
      (cost D S z a (D.flankProb S z .primary i e 1) +
       cost D S z a (D.flankProb S z .primary i e (-1)))/2 =
      plane S z (fun j k ↦ ((if D.edge j k then a else 0) -
        (if D.gap j k then (1:ℝ) else 0))*
          ((draw D S z i j k e 1 + draw D S z i j k e (-1))/2)) := by
    simp only [cost,plane,← sum_add_distrib,sum_div,draw]
    refine sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ ?_
    ring
  simp only [eq,plane,flankMean_sum,flankMean_scale,cross_mean,score]

end CycleBound.Graph.Interpolation
