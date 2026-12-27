module

public import DigraphCycleBound.Proof.PathLedger
public import DigraphCycleBound.ArcCertificate
public import Mathlib.Tactic.Choose

@[expose] public section

/-! Sections 3.3 and 3.4 collect the expected costs Cᵢ with the pivot set aside. This file
proves the master identity (21) and shows how a bound on each triple and rounding at each pivot
give the averaged estimate (5). The parameter τ selects a row of Appendix A, and its fee is the
margin parameter η in (22). Read DigraphCycleBound/Proof/PivotResiduals.lean next for the cases
of the triple inequality. -/

open Finset
open scoped Classical
noncomputable section
namespace CycleBound.Graph
open CycleBound.Internal

variable {V K : Type*} [Field K]
variable (D : Graph V) (S : Finset V) (z : V → K) (τ : Scale) (i j k : V)

variable (score : V → V → V → K)

/-- For a score that includes a fair placement of i, adding back half the incident hole price Iᵢ
recovers the expected cost Cᵢ of the two outer blocks alone. -/
def outerMean := plane S z (score i) + D.incidentMass S z i/2

/-- In the expansion of μVᵢ²/gᵢ in Section 3.3 this is the coefficient of the ordered product
zⱼzₖ, with value zero when the sample mass gᵢ vanishes. -/
def squareEntry :=
  τ.mu K * (D.weightedPart S z τ i j * D.weightedPart S z τ i k) / D.sampleMass S z i

/-- This sums the terms with j = k in the expanded squares, weighting each by zᵢzⱼ² before
comparing the total with μH in (21). -/
def diagonalTotal :=
  ∑ i ∈ S, ∑ j ∈ S, z i*z j^2*D.squareEntry S z τ i j j

/-- The loss subtracted with factor μ in (21) sums the squared differences between Vᵢ and gᵢ
with weights zᵢ/gᵢ, taking a zero term when gᵢ vanishes. -/
def squareLoss :=
  ∑ i ∈ S, z i*(D.rowVolume S z τ i-D.sampleMass S z i)^2 / D.sampleMass S z i

/-- The ordered triple (i,i,k) carries half a unit when ik is a hole, so the pair sum at i
restores the incident credit Iᵢ/2. -/
def incidentEntry (K : Type*) [Field K] : K :=
  if i = j then (if D.gap i k then 1/2 else 0) else 0

/-- For distinct nonneighbors j and k of i, the order (j,k) contributes the share η(1 − rᵢⱼ)/2
of the margin Δᵢ in (22). -/
def feeEntry := if D.gap i j ∧ D.gap i k ∧ j ≠ k then
    τ.fee K*(1-D.hitRate S z i j)/2 else 0

/-- To form one ordered contribution to the triple test (22), restore the incident credit,
cancel the middle and endpoint costs of open paths and add the off-diagonal square term and the
margin share. -/
def accountingEntry :=
  score i j k + D.middleEntry i j k K - D.endpointBill S z τ i j k +
    offDiag (D.squareEntry S z τ) i j k + D.incidentEntry i j k K + D.feeEntry S z τ i j k

/-- Adding the two orders of distinct nonneighbors at i recovers the full margin Δᵢ in (22) from
their two hit rates. -/
lemma fee_pair [CharZero K] (hj : D.gap i j) (hk : D.gap i k) (hne : j ≠ k) :
    bothOrders (D.feeEntry S z τ) i j k =
      request τ (D.hitRate S z i j) (D.hitRate S z i k) := by
  simp only [bothOrders,feeEntry,hj,hk,hne,hne.symm,ne_eq,not_false_eq_true,
    and_self,ite_true,request]
  ring

/-- Summing the incident entries with pair prices gives exactly the half credit Iᵢ/2 needed to
undo a fair placement of i. -/
lemma incident_row (hi : i ∈ S) :
    plane S z (fun j k ↦ D.incidentEntry i j k K) = D.incidentMass S z i/2 := by
  rw [D.incident_eq,plane,sum_comm]
  simp only [div_eq_mul_inv,sum_mul]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [sum_eq_single_of_mem i hi]
  · by_cases h : D.gap i k <;> simp [incidentEntry,h]
  intro j _ h
  simp [incidentEntry,Ne.symm h]

/-- Writing the weighted sum of outer means as two sums over ordered triples puts the score and
the incident credit in the same form for the master identity. -/
lemma mean_total :
    (∑ i ∈ S, z i*D.outerMean S z i score) =
      cube S z score + cube S z (fun i j k ↦ D.incidentEntry i j k K) := by
  rw [cube_rows,cube_rows,← sum_add_distrib]
  exact sum_congr rfl fun i hi ↦ by rw [outerMean,mul_add,D.incident_row S z i hi]

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- Completing the square at each pivot separates the path term μ(2Vᵢ − gᵢ) from the squared
difference in (21), including the case gᵢ = 0. -/
lemma square_total (hz : ∀ x ∈ S, 0 ≤ z x) :
    cube S z (D.squareEntry S z τ) =
      τ.mu K*(D.squareLoss S z τ + 2*(∑ i ∈ S, z i*D.rowVolume S z τ i) -
        ∑ i ∈ S, z i*D.sampleMass S z i) := by
  unfold squareEntry
  rw [cube_square]
  unfold squareLoss
  congr 1
  rw [mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  change z i * (D.rowVolume S z τ i)^2 / D.sampleMass S z i = _
  by_cases e : D.sampleMass S z i = 0
  · simp [D.volume_at_zero S z τ i hz e,e]
  field_simp
  ring

/-- The ordered form of (21) expresses the weighted outer means plus the margins as the exact
diagonal minus the square loss scaled by μ plus the sum over triples, averaging over the six
orders. -/
theorem outer_identity (hz : ∀ x ∈ S, 0 ≤ z x) :
    (∑ i ∈ S, z i*D.outerMean S z i score) + cube S z (D.feeEntry S z τ) =
      D.diagonalTotal S z τ - τ.mu K*D.squareLoss S z τ +
        cube S z (six (D.accountingEntry S z τ · · · score))/6 := by
  rw [D.mean_total,cube_six]
  simp only [accountingEntry,cube_add,cube_sub,cube_off,D.paths_total,D.bill_total S z τ hz,
    D.square_total S z τ hz,diagonalTotal]
  ring

/-- For a hole ij, the path identity (10) turns the diagonal coefficient into μRᵢⱼ(1 − xᵢⱼ²),
where xᵢⱼ is the path bias of (9). -/
lemma diagonal_exact (hz : ∀ x ∈ S, 0 ≤ z x) (g : D.gap i j) :
    D.squareEntry S z τ i j j =
      τ.mu K * Internal.R τ (D.hitRate S z i j) (D.hitRate S z j i) * (1-D.pathBias S z i j ^ 2) := by
  simp only [squareEntry,weightedPart,ite_eq_left g,← sq,mul_pow,D.harmonic_sq S z i j hz]
  unfold Internal.R hitRate
  ring

/-- The adjusted hit rate bound (16) caps each diagonal coefficient at μ on holes, and the
coefficient vanishes on all other pairs. -/
lemma diagonal_bound (hz : ∀ x ∈ S, 0 ≤ z x) :
    D.squareEntry S z τ i j j ≤ if D.gap i j then τ.mu K else 0 := by
  by_cases g : D.gap i j
  · rw [D.diagonal_exact S z τ i j hz g,ite_eq_left g]
    have hr := D.hitRate_bounds S z i j hz
    have ht := D.hitRate_bounds S z j i hz
    have hr' : 0 ≤ Internal.R τ (D.hitRate S z i j) (D.hitRate S z j i) := mul_nonneg hr.lo (sq_nonneg _)
    have hu := (hr.adjust τ ht).2
    have hm := (τ.positive (K := K)).1.le
    apply le_trans (mul_le_of_le_one_right (mul_nonneg hm hr')
      (sub_le_self _ (sq_nonneg _)))
    apply mul_le_of_le_one_right hm
    apply hu.trans
    cases τ <;> simp only [Scale.theta] <;> linarith only [hr.hi]
  simp [squareEntry,weightedPart,g]

/-- Reversing the ordered holes converts the weights zᵢzⱼ² to those in H and bounds the whole
diagonal by μH. -/
lemma diagonal_total_le (hz : ∀ x ∈ S, 0 ≤ z x) :
    D.diagonalTotal S z τ ≤ τ.mu K * D.holeMoment S z := by
  rw [← D.moment_reverse]
  simp only [diagonalTotal,mul_sum]
  refine sum_le_sum fun i hi ↦ sum_le_sum fun j _ ↦ ?_
  have h := mul_le_mul_of_nonneg_left (D.diagonal_bound S z τ i j hz)
    (mul_nonneg (hz i hi) (sq_nonneg (z j)))
  split <;> rename_i e
  · rw [ite_eq_left e] at h
    exact h.trans_eq (mul_comm _ _)
  rw [ite_eq_right e] at h
  simpa using h

/-- Since each hit rate is at most one, dropping the total margin can only weaken the upper
bound on the weighted outer means. -/
lemma fee_nonneg (hz : ∀ x ∈ S, 0 ≤ z x) : 0 ≤ cube S z (D.feeEntry S z τ) := by
  apply cube_nonneg S z _ hz
  intro i _ j _ k _
  unfold feeEntry
  split
  · exact div_nonneg (mul_nonneg (τ.positive (K := K)).2.2.2
      (sub_nonneg.mpr (D.hitRate_bounds S z i j hz).hi)) (by norm_num)
  exact le_rfl

/-- Nonnegative vertex and sample masses allow the subtracted square term in (21) to be
discarded when bounding the cost from above. -/
lemma squareLoss_nonneg (hz : ∀ x ∈ S, 0 ≤ z x) : 0 ≤ D.squareLoss S z τ :=
  sum_nonneg fun i hi ↦ div_nonneg (mul_nonneg (hz i hi) (sq_nonneg _)) (D.sample_nn S z i hz)

/-- When the six orders of each triple sum to at most zero, the exact diagonal bounds the
weighted outer means plus the margins, as needed before placing the pivot in Appendix C (28). -/
theorem mean_le_diagonal (hz : ∀ x ∈ S, 0 ≤ z x)
    (localBound : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, six (D.accountingEntry S z τ · · · score) i j k ≤ 0) :
    (∑ i ∈ S, z i*D.outerMean S z i score) + cube S z (D.feeEntry S z τ) ≤
      D.diagonalTotal S z τ := by
  rw [D.outer_identity S z τ score hz]
  have h := cube_nonpos S z _ hz localBound
  linarith only [h,mul_nonneg (τ.positive (K := K)).1.le (D.squareLoss_nonneg S z τ hz)]

/-- A nonpositive sum over the six orders of each triple and a choice of outer blocks costing at
most the mean at every pivot, including those of mass zero, give the averaged estimate (5). -/
theorem outer_of_local (hz : ∀ x ∈ S, 0 ≤ z x)
    (localBound : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, six (D.accountingEntry S z τ · · · score) i j k ≤ 0)
    (rounded : ∀ i ∈ S, ∃ L T, D.Flanks S i L T ∧ D.outerCost z τ L T ≤ D.outerMean S z i score) :
    D.OuterEstimate S z τ := by
  have all (i : V) : ∃ L T, i ∈ S → D.Flanks S i L T ∧
      D.outerCost z τ L T ≤ D.outerMean S z i score := by
    by_cases hi : i ∈ S
    · obtain ⟨L,T,h⟩ := rounded i hi
      exact ⟨L,T,fun _ ↦ h⟩
    exact ⟨∅,∅,fun h ↦ (hi h).elim⟩
  choose L T h using all
  refine ⟨L,T,fun i hi ↦ (h i hi).1,?_⟩
  have e := D.mean_le_diagonal S z τ score hz localBound
  have u : (∑ i ∈ S, z i * D.outerCost z τ (L i) (T i)) ≤
      ∑ i ∈ S, z i * D.outerMean S z i score :=
    sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (h i hi).2 (hz i hi)
  linarith only [u,e,D.fee_nonneg S z τ hz,D.diagonal_total_le S z τ hz]
