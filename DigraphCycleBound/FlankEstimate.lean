module

public import DigraphCycleBound.Proof.FlankConcentration
public import DigraphCycleBound.Proof.FlankSpread
public import DigraphCycleBound.Proof.FlankWitness
import Mathlib.Data.Rat.BigOperators

@[expose] public section

/-! The overlap and concentration bounds give the averaged outer cost bound (5) at all three
slopes of Appendix A. At 83/118 the two pivot placements in Lemma 3 give the cut and feedback
bounds of Appendix A.3. Read Headline.lean next for the main and no-transfer bounds. -/

open Finset
open scoped Classical
noncomputable section
namespace CycleBound.Graph

section Estimate
open CycleBound.Internal

variable {V K : Type*} [Field K]
variable (D : Graph V) (S : Finset V) (z : V → K) (τ : Scale)

variable [LinearOrder K] [IsStrictOrderedRing K] (hz : ∀ x ∈ S, 0 ≤ z x)
include hz

/-- The sampled double-hit rates satisfy the overlap bound of Lemma 5 and sum to at most one,
with Lemma 7 supplying the concentration needed in the two rows with transfer. -/
theorem flank_bounds : D.FlankBounds S z τ where
  spread i _ j _ k _ _ _ _ := D.flank_spread S z i j k hz
  triple i _ j _ k _ _ _ _ := by
    obtain ⟨m,h⟩ := D.flank_concentration S z i j k hz
    refine ⟨m,fun _ ↦ ?_⟩
    rcases h with a | a | a
    · exact Or.inl (by linarith only [m,a])
    · exact Or.inr (Or.inl (by linarith only [m,a]))
    exact Or.inr (Or.inr (by linarith only [m,a]))

/-- The shared sample satisfies all local conditions in the pivot estimate. -/
theorem sampled_inputs : D.PivotInputs S z τ (D.flankJoint S z) :=
  D.flank_inputs S z τ hz (D.flank_bounds S z τ hz)

/-- At each slope in Appendix A, nonnegative masses on S allow outer blocks at every pivot with
total weighted cost at most μH as in (5), so the same estimate applies on each subset in the
recursion. -/
theorem outer_estimate : D.OuterEstimate S z τ :=
  D.outer_of_flank_bounds S z τ hz (D.flank_bounds S z τ hz)

end Estimate

/-! ## The comparison coefficient 83/118

Unit masses give one unit per arc, one per crossing hole and two per
unordered hole in the moment. The two placements give different savings.
-/

variable {V : Type*} (D : Graph V) (S : Finset V)

/-- The fair placement in Proposition 12 at 83/118 gives a proper unit cut for n ≥ 2 with a
saving of 13γ in the scaled inequality, counting all holes in γ. -/
theorem cut_finite (n : 2 ≤ S.card) :
    ∃ L T, Proper S L T ∧
      118*(S.card : ℚ)*D.edges T L + 13*D.gamma S ≤ 83*(S.card : ℚ)*D.missing T L := by
  obtain ⟨L,T,hp,h⟩ := D.scaled_cut_of_outer S (fun _ ↦ (1:ℚ)) .comparison (by simp) n
    (D.outer_estimate S _ .comparison (by simp))
  refine ⟨L,T,hp,?_⟩
  rw [D.moment_unit] at h
  simp only [Internal.Scale.p,Internal.Scale.q,vertexMass,sum_const,nsmul_eq_mul,
    prodEdges,prodHoles,mul_one] at h
  unfold edges missing
  linarith only [h]

/-- Dropping the finite saving gives the uniform proper cut bound. -/
theorem cut (n : 2 ≤ S.card) :
    ∃ L T, Proper S L T ∧ 118*D.edges T L ≤ 83*D.missing T L := by
  obtain ⟨L,T,hp,h⟩ := D.cut_finite S n
  refine ⟨L,T,hp,?_⟩
  have hn : 0 < (S.card : ℚ) := by exact_mod_cast (show 0 < S.card by omega)
  apply le_of_mul_le_mul_left _ hn
  unfold gamma at h
  linarith only [h,D.missing_nn S S]

/-- At 83/118 the unit version of (8) saves 96γ by counting every hole incident to the middle
pivot across blocks, even when an outer block is empty. -/
theorem singleton_split (n : 2 ≤ S.card) :
    ∃ i ∈ S, ∃ L T, D.Flanks S i L T ∧
      118*(S.card : ℚ)*D.edges T L + 96*D.gamma S ≤
        83*(S.card : ℚ)*(D.missing T L + D.count S i) := by
  obtain ⟨i,hi,L,T,hf,h⟩ := D.scaled_split_of_outer S (fun _ ↦ (1:ℚ)) .comparison
    (by simp) (card_pos.mp (by omega)) (D.outer_estimate S _ .comparison (by simp))
  refine ⟨i,hi,L,T,hf,?_⟩
  rw [D.moment_unit,D.incident_eq] at h
  simp only [Internal.Scale.p,Internal.Scale.q,vertexMass,sum_const,nsmul_eq_mul,
    prodEdges,prodHoles,mul_one] at h
  unfold edges missing Graph.count
  linarith only [h]

/-- With unit masses, the construction in Lemma 3 assigns rational ranks in [0,1] so that at
most 83γ/118 arcs fail to go strictly up in rank. -/
theorem ordering : ∃ p, (∀ x, UnitFrac (p x)) ∧
    118*D.losses p S S ≤ 83*D.gamma S := by
  obtain ⟨p,hp,h,_⟩ := D.ranks_of_outer S (fun _ ↦ 1) .comparison (by simp)
    (fun A _ ↦ D.outer_estimate A _ .comparison (by simp))
  refine ⟨p,hp,?_⟩
  have cost (F : Finset (V × V)) : pairWeight (fun _ ↦ 1) F = (F.card : ℝ) := by
    simp [pairWeight]
  rw [D.prodLoss_back,cost,D.weightedGamma_unit] at h
  simp only [Internal.Scale.p,Internal.Scale.q] at h
  rw [D.loss_card]
  exact_mod_cast h

/-- Lemma 3 assigns rational ranks even to zero-mass vertices so that arcs whose ranks fail to
increase strictly cost at most 83/118 of the total hole price. -/
theorem weighted_ordering (w : V → ℝ) (hw : ∀ x ∈ S, 0 ≤ w x) :
    ∃ p : V → ℚ, 118*pairWeight w (D.back S p) ≤ 83*D.weightedGamma S w := by
  obtain ⟨p,_,h,_⟩ := D.ranks_of_outer S w .comparison hw
    (fun A ha ↦ D.outer_estimate A w .comparison (fun x hx ↦ hw x (ha hx)))
  rw [D.prodLoss_back] at h
  exact ⟨p,h⟩

/-- Treating positive vertex multiplicities m as real masses gives the rank bound with both
orders of each hole counted, which doubles the coefficient on the arc price. -/
lemma cast_integer_ranks (m : V → ℕ) (hm : ∀ x ∈ S, 0 < m x) :
    ∃ p : V → ℚ, 236*pairWeight (fun x ↦ (m x : ℝ)) (D.back S p) ≤
      83*pairWeight (fun x ↦ (m x : ℝ)) (D.orderedGaps S) := by
  obtain ⟨p,h⟩ := D.weighted_ordering S (fun x ↦ (m x : ℝ))
    (fun x hx ↦ (Nat.cast_pos.mpr (hm x hx)).le)
  unfold weightedGamma at h
  exact ⟨p,by linarith only [h]⟩

/-- For positive integer multiplicities, the rational rank bound prices each pair by the product
of its multiplicities and uses 83/236 of the total ordered hole price because each hole occurs
twice. -/
theorem integer_ranks (m : V → ℕ) (hm : ∀ x ∈ S, 0 < m x) :
    ∃ p : V → ℚ, 236*(∑ e ∈ D.back S p, (m e.1 : ℚ)*m e.2) ≤
      83*(∑ e ∈ D.orderedGaps S, (m e.1 : ℚ)*m e.2) := by
  obtain ⟨p,h⟩ := D.cast_integer_ranks S m hm
  refine ⟨p,(Rat.cast_le (K := ℝ)).mp ?_⟩
  unfold pairWeight at h
  push_cast
  exact h

/-- At every order the uniform bound in (7) limits the minimum deletion price to 83/118 of the
total hole price for nonnegative vertex masses. -/
theorem weighted_feedback_bound (w : V → ℝ) (hw : ∀ x ∈ S, 0 ≤ w x) :
    118*D.weightedBeta S w ≤ 83*D.weightedGamma S w :=
  (D.feedback_of_outer S w .comparison hw
    (fun A ha ↦ D.outer_estimate A w .comparison (fun x hx ↦ hw x (ha hx)))).1

/-- With unit masses the uniform bound in (7) allows deletion of at most 83/118 times the number
of holes to break all directed cycles, even at orders zero and one. -/
theorem feedback_bound : 118*(D.beta S : ℚ) ≤ 83*D.gamma S := by
  have h := D.weighted_feedback_bound S (fun _ ↦ 1) (by simp)
  rw [D.weightedBeta_unit,D.weightedGamma_unit] at h
  exact_mod_cast h

/-- Keeping the first pivot in its own block gives the finite unit feedback bound of Appendix
A.3 at every order, with a saving of 96γ at slope 83/118 in the scaled inequality. -/
theorem feedback_singleton :
    118*(S.card : ℚ)*(D.beta S : ℚ) + 96*D.gamma S ≤ 83*(S.card : ℚ)*D.gamma S := by
  have h := (D.feedback_of_outer S (fun _ ↦ 1) .comparison (by simp)
    (fun A _ ↦ D.outer_estimate A _ .comparison (by simp))).2
  rw [D.holeMoment_unit,D.weightedBeta_unit,D.weightedGamma_unit] at h
  simp only [vertexMass,sum_const,nsmul_eq_mul,mul_one,Internal.Scale.p,Internal.Scale.q] at h
  have g : 118*(S.card : ℝ)*(D.beta S : ℝ)+96*(D.gamma S : ℝ) ≤
      83*(S.card : ℝ)*(D.gamma S : ℝ) := by linarith only [h]
  exact_mod_cast g

/-- Weakening the saving to 13 matches the coefficient in `cut_finite`. -/
theorem feedback_finite :
    118*(S.card : ℚ)*(D.beta S : ℚ) + 13*D.gamma S ≤ 83*(S.card : ℚ)*D.gamma S := by
  have h := D.feedback_singleton S
  unfold gamma at h ⊢
  linarith only [h,D.missing_nn S S]
