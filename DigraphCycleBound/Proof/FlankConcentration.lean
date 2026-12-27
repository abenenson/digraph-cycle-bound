module

public import DigraphCycleBound.Proof.FlankBoxes
public import DigraphCycleBound.Concentration

@[expose] public section

/-! When the three double-hit probabilities sum to 1−ε, Lemma 7 in Section 5.2 shows that any
pivot of largest raw intersection mass has double-hit probability at least 1−3ε/2. Read
FlankEstimate.lean next for how the three slopes use these bounds. -/

open Finset
open scoped Classical
noncomputable section
namespace CycleBound.Graph
open CycleBound.Internal

variable {V K : Type*} [Field K]
variable (D : Graph V) (S : Finset V) (z : V → K) (i j k : V)

variable [LinearOrder K] [IsStrictOrderedRing K] (hz : ∀ x ∈ S, 0 ≤ z x)
include hz

/-- With the raw intersection masses ordered as Ξᵢ ≥ Ξⱼ ≥ Ξₖ, the cross areas in Section 5.2
bound the three sample masses from below and yield the concentration estimate at i. -/
lemma flank_ordered (hab : D.flankMass S z j k i ≤ D.flankMass S z i j k)
    (hbc : D.flankMass S z k i j ≤ D.flankMass S z j k i) :
    let m := D.flankJoint S z i j k + D.flankJoint S z j k i + D.flankJoint S z k i j
    m ≤ 1 ∧ 2*(1-D.flankJoint S z i j k) ≤ 3*(1-m) := by
  let A := D.flankMass S z i j k
  let B := D.flankMass S z j k i
  let C := D.flankMass S z k i j
  have ha : 0 ≤ A := D.flankMass_nn S z i j k hz
  have hb : 0 ≤ B := D.flankMass_nn S z j k i hz
  have hc : 0 ≤ C := D.flankMass_nn S z k i j hz
  have ab : B^2 ≤ A*B := by rw [sq]; exact mul_le_mul_of_nonneg_right hab hb
  have ac : C^2 ≤ A*C := by rw [sq]; exact mul_le_mul_of_nonneg_right (hbc.trans hab) hc
  have bc : (crossFloor B C)^2 ≤ B*C := (crossFloor_bounds hc hbc).2
  have ca : (crossFloor B C)^2 ≤ C*A :=
    bc.trans (by rw [mul_comm C]; exact mul_le_mul_of_nonneg_right hab hc)
  have cb : (crossFloor B C)^2 ≤ C*B := by rw [mul_comm C]; exact bc
  have ba : B^2 ≤ B*A := by rw [mul_comm B]; exact ab
  dsimp only
  refine Internal.concentration ha hc hbc hab ?_ ?_ ?_
    (D.flankMass_zero S z i j k) (D.flankMass_zero S z j k i)
    (D.flankMass_zero S z k i j) (D.flankJoint_law S z j k i hz).both
    (D.flankJoint_law S z k i j hz).both
  · linarith only [D.flank_rate_space S z i j k hz ab ac]
  · linarith only [D.flank_rate_space S z j k i hz bc ba]
  · linarith only [D.flank_rate_space S z k i j hz ca cb]

/-- Swapping the other two vertices proves the bound 1−Jᵢ ≤ 3ε/2 of Lemma 7 for any pivot i
maximizing the raw intersection mass Ξᵢ, including ties. -/
lemma flank_largest (hab : D.flankMass S z j k i ≤ D.flankMass S z i j k)
    (hac : D.flankMass S z k i j ≤ D.flankMass S z i j k) :
    let m := D.flankJoint S z i j k + D.flankJoint S z j k i + D.flankJoint S z k i j
    m ≤ 1 ∧ 2*(1-D.flankJoint S z i j k) ≤ 3*(1-m) := by
  rcases le_total (D.flankMass S z k i j) (D.flankMass S z j k i) with h | h
  · exact D.flank_ordered S z i j k hz hab h
  have t := D.flank_ordered S z i k j hz
    (by rw [D.flankMass_swap S z k i j,D.flankMass_swap S z i j k]; exact hac)
    (by rw [D.flankMass_swap S z j k i,D.flankMass_swap S z k i j]; exact h)
  dsimp only at t ⊢
  rw [D.flankJoint_swap S z i j k,D.flankJoint_swap S z j k i,
    D.flankJoint_swap S z k i j,add_right_comm] at t
  exact t

/-- Lemma 7 gives the form used by flank_bounds, where the three double-hit probabilities sum to
m ≤ 1 and at least one lies within 3ε/2 of one for ε = 1−m. -/
theorem flank_concentration :
    let m := D.flankJoint S z i j k + D.flankJoint S z j k i + D.flankJoint S z k i j
    m ≤ 1 ∧ (2*(1-D.flankJoint S z i j k) ≤ 3*(1-m) ∨
      2*(1-D.flankJoint S z j k i) ≤ 3*(1-m) ∨
      2*(1-D.flankJoint S z k i j) ≤ 3*(1-m)) := by
  dsimp only
  have last (h : D.flankMass S z i j k ≤ D.flankMass S z k i j)
      (h' : D.flankMass S z j k i ≤ D.flankMass S z k i j) := D.flank_largest S z k i j hz h h'
  rcases le_total (D.flankMass S z j k i) (D.flankMass S z i j k) with a | a
  · rcases le_total (D.flankMass S z k i j) (D.flankMass S z i j k) with b | b
    · obtain ⟨u,v⟩ := D.flank_largest S z i j k hz a b
      exact ⟨u,Or.inl v⟩
    obtain ⟨u,v⟩ := last b (a.trans b)
    exact ⟨by linarith only [u],Or.inr (Or.inr (by linarith only [v]))⟩
  rcases le_total (D.flankMass S z k i j) (D.flankMass S z j k i) with b | b
  · obtain ⟨u,v⟩ := D.flank_largest S z j k i hz b a
    exact ⟨by linarith only [u],Or.inr (Or.inl (by linarith only [v]))⟩
  obtain ⟨u,v⟩ := last (a.trans b) b
  exact ⟨by linarith only [u],Or.inr (Or.inr (by linarith only [v]))⟩
