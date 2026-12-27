module

public import DigraphCycleBound.Proof.OuterAccounting
public import DigraphCycleBound.IndependentCertificate

@[expose] public section

/-! This file derives the contributions of individual pivots to the weighted triple calculation
in Sections 3.3 and 3.4. Here τ selects a row of constants from Appendix A and J supplies the
double-hit probabilities Jᵢ. Read Proof/PivotResiduals.lean next for the cases distinguished by
the arcs of the triple. -/

open Finset
open scoped Classical
noncomputable section
namespace CycleBound.Graph
open CycleBound.Internal

variable {V K : Type*} [Field K]
variable (D : Graph V) (S : Finset V) (z : V → K) (τ : Scale)
variable (J : V → V → V → K) (i j k : V)

/-- The right marginal at pivot i is P(xᵢⱼ) on a hole, where b scales the path bias xᵢⱼ, and
takes the values one for an out-neighbor, zero for an in-neighbor and one half for i itself. -/
def pivotCenter := if D.gap i j then Internal.P τ (D.pathBias S z i j)
  else if D.edge i j then 1 else if D.edge j i then 0 else 1/2

/-- The common sign contributes Γᵢ in (11), four times the covariance of the two conditional
right probabilities, with zero contribution unless both vertices are free. -/
def pivotCov := if D.gap i j ∧ D.gap i k then
    Internal.corr τ (D.hitRate S z i j) (D.hitRate S z i k) (J i j k)
      (D.pathBias S z i j) (D.pathBias S z i k) else 0

/-- In (14) an ordered crossing from right to left costs λ for an arc in that direction and
earns one unit of credit for a hole before applying the pair price. -/
def pivotCoeff := (if D.edge i j then τ.lam K else 0) - (if D.gap i j then (1:K) else 0)

/-- Combining the right-left probability from (11) with the coefficient from (14) gives the
expected cost of one ordered pair before weighting by its masses. -/
def pivotScore := D.pivotCoeff (K := K) τ j k *
  (D.pivotCenter S z τ i j*(1-D.pivotCenter S z τ i k)-D.pivotCov S z τ J i j k/4)

/-- At pivot i the row combines both orders of the opposite pair after accounting for paths, the
square and the margin in (22). -/
def pivotRow := bothOrders (D.accountingEntry S z τ · · · (D.pivotScore S z τ J)) i j k

/-- The six orders of a triple collect all three pivot contributions to the test in (22) before
multiplication by the common mass factor. -/
def pivotTotal := six (D.accountingEntry S z τ · · · (D.pivotScore S z τ J)) i j k

/-- Grouping the six orders by their first vertex gives the three rows to check at the possible
pivots. -/
lemma pivot_expand : D.pivotTotal S z τ J i j k =
    D.pivotRow S z τ J i j k + D.pivotRow S z τ J j k i + D.pivotRow S z τ J k i j := rfl

/-- Rotating the triple preserves its total, so any of the three vertices can be treated first. -/
lemma pivot_rot : D.pivotTotal S z τ J j k i = D.pivotTotal S z τ J i j k := six_rot _ i j k
/-- Exchanging the last two vertices preserves the total, so the opposite arc can be oriented as
in (19). -/
lemma pivot_swap : D.pivotTotal S z τ J i k j = D.pivotTotal S z τ J i j k := six_swap _ i j k

/-- A single pivot row already includes both orders of the opposite pair, so either vertex can
be named first. -/
lemma pivot_row_flip : D.pivotRow S z τ J i k j = D.pivotRow S z τ J i j k := add_comm _ _

/-- A repeated endpoint carries neither an arc cost nor a hole credit in (14). -/
lemma pivot_self : D.pivotCoeff (K := K) τ i i = 0 := by simp [pivotCoeff]

/-- Reversing the endpoints negates the weighted path bias xᵢⱼ in (10), so the two right
marginals on a hole are complementary. -/
lemma pathBias_rev : D.pathBias S z j i = -D.pathBias S z i j := by
  unfold pathBias Internal.bias
  rw [add_comm (D.middleMass S z j i),← neg_div,neg_sub]

/-- The weighted factor X in (17) combines the harmonic weights for j and k at pivot i and
divides by the sample mass gᵢ, with value zero when gᵢ vanishes. -/
def harmonicCross := D.harmonic S z i j * D.harmonic S z i k / D.sampleMass S z i

/-- For two nonneighbors of i, adding both orders of the square term gives the charge Aᵢ of
(17). -/
lemma square_pair (hj : D.gap i j) (hk : D.gap i k) :
    D.squareEntry S z τ i j k + D.squareEntry S z τ i k j =
    Internal.charge τ (D.hitRate S z i j) (D.hitRate S z i k) (D.hitRate S z j i)
      (D.hitRate S z k i) (D.harmonicCross S z i j k) := by
  simp only [squareEntry,weightedPart,hj,hk,ite_true,Internal.charge,harmonicCross]
  ring

/-- Symmetry of the double-hit probability lets both crossing directions use the same Γᵢ. -/
lemma pivotCov_rev (hs : J i k j = J i j k) :
    D.pivotCov S z τ J i k j = D.pivotCov S z τ J i j k := by
  unfold pivotCov
  simp only [and_comm,hs]
  split
  · unfold Internal.corr Internal.U
    ring
  rfl

/-- For two distinct free vertices the row consists of the two directed crossing costs, the
square charge Aᵢ and the margin Δᵢ. -/
lemma pivot_free [CharZero K] (hj : D.gap i j) (hk : D.gap i k) (hne : j ≠ k)
    (hs : J i k j = J i j k) :
    D.pivotRow S z τ J i j k =
      D.pivotCoeff (K := K) τ j k * (Internal.P τ (D.pathBias S z i j)*
        (1-Internal.P τ (D.pathBias S z i k))-D.pivotCov S z τ J i j k/4) +
      D.pivotCoeff (K := K) τ k j * (Internal.P τ (D.pathBias S z i k)*
        (1-Internal.P τ (D.pathBias S z i j))-D.pivotCov S z τ J i j k/4) +
      Internal.charge τ (D.hitRate S z i j) (D.hitRate S z i k) (D.hitRate S z j i)
        (D.hitRate S z k i) (D.harmonicCross S z i j k) +
      request τ (D.hitRate S z i j) (D.hitRate S z i k) := by
  rw [← D.square_pair S z τ i j k hj hk,← D.fee_pair S z τ i j k hj hk hne]
  simp only [pivotRow,bothOrders,accountingEntry,Internal.offDiag,pivotScore,middleEntry,
    endpointBill,incidentEntry,pivotCenter,hj,hk,hj.1,hk.1,hj.2.1,hj.2.2,hk.2.1,hk.2.2,
    hne,hne.symm,ite_true,ite_false,false_and,and_false,D.pivotCov_rev S z τ J i j k hs]
  ring

/-- The summand at i in the three-hole expression (20) is the charge Aᵢ less the probability
that j and k are separated. -/
def independentRow := Internal.independent τ (D.hitRate S z i j) (D.hitRate S z i k)
  (D.hitRate S z j i) (D.hitRate S z k i) (D.harmonicCross S z i j k) (J i j k)
  (D.pathBias S z i j) (D.pathBias S z i k)

/-- On a triple with three holes, the pivot row adds exactly the margin Δᵢ of (22) to the
summand in (20). -/
lemma pivot_ind [CharZero K] (hj : D.gap i j) (hk : D.gap i k) (he : D.gap j k)
    (hs : J i k j = J i j k) :
    D.pivotRow S z τ J i j k = D.independentRow S z τ J i j k +
      request τ (D.hitRate S z i j) (D.hitRate S z i k) := by
  rw [D.pivot_free S z τ J i j k hj hk he.1 hs]
  simp only [independentRow,Internal.independent,pivotCoeff,he,D.flip he,he.2.1,he.2.2,
    ite_true,ite_false,pivotCov,hj,hk,and_self,Internal.P]
  ring

/-- When neither of the other positions is free, the pivot row vanishes after the path terms
have been accounted for. -/
lemma pivot_fixed (hj : ¬D.gap i j) (hk : ¬D.gap i k) :
    D.pivotRow S z τ J i j k = 0 := by
  have h₁ : ¬D.gap j i := fun e ↦ hj (D.flip e)
  have h₂ : ¬D.gap k i := fun e ↦ hk (D.flip e)
  have h₃ : D.gap j k ↔ D.gap k j := ⟨D.flip,D.flip⟩
  have dirs (x : V) (hx : ¬ D.gap i x) : i = x ∨ D.edge i x ∨ D.edge x i := by
    unfold gap at hx
    tauto
  unfold pivotRow bothOrders accountingEntry Internal.offDiag feeEntry pivotScore
  rcases dirs j hj with rfl | h | h
  · rcases dirs k hk with rfl | g | g
    · simp [pivot_self,middleEntry,endpointBill,incidentEntry]
    all_goals simp [pivotCoeff,pivotCenter,middleEntry,endpointBill,squareEntry,
      weightedPart,incidentEntry, *,D.asymm g,pivotCov]
  all_goals
    have rh := D.asymm h
    rcases dirs k hk with rfl | g | g
    · simp [pivotCoeff,pivotCenter,middleEntry,endpointBill,squareEntry,
        weightedPart,incidentEntry, *,pivotCov]
    all_goals
      have rg := D.asymm g
      try have ban := D.triangle g h
      try have ban := D.triangle h g
      simp [pivotCoeff,pivotCenter,middleEntry,endpointBill,squareEntry,
        weightedPart,incidentEntry, *,pivotCov]

/-- When j is free at i and k is adjacent to both, the path accounting leaves no contribution at
i. -/
lemma pivot_mix (hj : D.gap i j) (hk : ¬D.gap i k) (he : ¬ D.gap j k) :
    D.pivotRow S z τ J i j k = 0 := by
  have hk' : ¬ D.gap k j := fun u ↦ he (D.flip u)
  have ne : i ≠ k := by rintro rfl; exact he (D.flip hj)
  have hc : D.edge i k ∨ D.edge k i := by unfold gap at hk; tauto
  rcases hc with e | e <;>
    simp [pivotRow,bothOrders,accountingEntry,Internal.offDiag,feeEntry,pivotScore,
        pivotCoeff,pivotCenter,pivotCov,endpointBill,middleEntry,
        weightedPart,squareEntry,incidentEntry, *,D.asymm e,
      hj.1,hj.2.1,hj.2.2]

/-- A repeated vertex opposite the pivot contributes zero to the row once the diagonal of the
square is handled separately. -/
lemma pivot_diag : D.pivotRow S z τ J i j j = 0 := by
  by_cases h : D.gap i j
  · simp [pivotRow,bothOrders,accountingEntry,Internal.offDiag,feeEntry,pivotScore,
        pivot_self,endpointBill,middleEntry,incidentEntry,h.1]
  exact D.pivot_fixed S z τ J i j j h h

/-- When the pivot itself appears in the opposite pair, the incident correction cancels the cost
of its half placement. -/
lemma pivot_same [CharZero K] : D.pivotRow S z τ J i i j = 0 := by
  by_cases h : D.gap i j
  · simp [pivotRow,bothOrders,accountingEntry,Internal.offDiag,feeEntry,pivotScore,
        pivotCoeff,pivotCenter,pivotCov,endpointBill,middleEntry,incidentEntry,squareEntry,
        weightedPart,h,D.flip h,
      h.1.symm,h.2.1,h.2.2]
    ring
  exact D.pivot_fixed S z τ J i i j (D.self _) h
