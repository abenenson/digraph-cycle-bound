module

public import DigraphCycleBound.Proof.FlankMass

@[expose] public section

/-! This file proves Lemma 5 of Section 4.1. The more often a single sampled pair hits both
rectangles, the closer the path biases of the two vertices must be. Here middleMass and
sampleMass are the masses mᵢⱼ and gᵢ of Section 3.1, whose unit counts are m and g. Read
ArcCertificate.lean next for the one-arc estimate that uses this bound. -/

open Finset
open scoped Classical
noncomputable section
namespace CycleBound.Graph
open CycleBound.Internal

variable {V K : Type*} [Field K]
variable (D : Graph V) (S : Finset V) (z : V → K) (i j k : V)

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- The path bias xᵢⱼ of (9) lies between −1 and 1, so two biases differ by at most two even
when their rectangles never overlap. -/
lemma bias_bound (hz : ∀ x ∈ S, 0 ≤ z x) : |D.pathBias S z i j| ≤ 1 := by
  have b : D.pathBias S z i j ^ 2 ≤ 1 :=
    (Internal.path_id .primary (D.middle_nn S z i j hz) (D.middle_nn S z j i hz)).1
  exact le_of_sq_le_sq (by simpa using b) zero_le_one

/-- Lemma 5 bounds the absolute difference δ between two path biases using the probability ξ = 1
− Jᵢ that at least one test misses, giving 4δ ≤ ξ(2 + 3δ). -/
theorem flank_spread (hz : ∀ x ∈ S, 0 ≤ z x) :
    Internal.Spread (D.pathBias S z i j) (D.pathBias S z i k) (D.flankJoint S z i j k) := by
  have law := D.flankJoint_law S z i j k hz
  have jf : Internal.UnitFrac (D.flankJoint S z i j k) :=
    ⟨law.both,law.onlyL.trans (D.hitRate_bounds S z i j hz).hi⟩
  by_cases h : D.flankJoint S z i j k = 0
  · have he : |D.pathBias S z i j - D.pathBias S z i k| ≤ 2 := by
      have h1 := abs_le.mp (D.bias_bound S z i j hz)
      have h2 := abs_le.mp (D.bias_bound S z i k hz)
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    unfold Internal.Spread
    rw [h]
    linarith only [he]
  have gp : 0 < D.sampleMass S z i := (D.sample_nn S z i hz).lt_of_ne (by
    intro e
    exact h (by simp [flankJoint,← e]))
  have cp : 0 < D.flankMass S z i j k := by
    rw [← D.flankMass_eq S z i j k hz]
    exact mul_pos (lt_of_le_of_ne jf.lo (Ne.symm h)) gp
  have mj := D.middle_nn S z i j hz
  have mj' := D.middle_nn S z j i hz
  have mk := D.middle_nn S z i k hz
  have mk' := D.middle_nn S z k i hz
  have ap := cp.trans_le (D.flankMass_le S z i j k hz)
  have ak := cp.trans_le (show D.flankMass S z i j k ≤
      D.middleMass S z i k * D.middleMass S z k i by
    rw [← D.flankMass_swap]
    exact D.flankMass_le S z i k j hz)
  have sp := add_pos_of_pos_of_nonneg (pos_of_mul_pos_left ap mj') mj'
  have sk := add_pos_of_pos_of_nonneg (pos_of_mul_pos_left ak mk') mk'
  apply Internal.overlap
    (A := D.middleMass S z i j * D.middleMass S z k i)
    (B := D.middleMass S z i k * D.middleMass S z j i)
    (D := D.middleMass S z i j * D.middleMass S z i k +
      D.middleMass S z j i * D.middleMass S z k i)
    jf gp (mul_nonneg mj mk') (mul_nonneg mk mj')
    (add_nonneg (mul_nonneg mj mk) (mul_nonneg mj' mk'))
  · rw [D.flankMass_eq S z i j k hz,← D.flankMass_swap]
    exact D.flankMass_cross S z i k j hz
  · rw [D.flankMass_eq S z i j k hz]
    exact D.flankMass_cross S z i j k hz
  · have h1 : D.middleMass S z i j * D.middleMass S z j i +
        D.middleMass S z i k * D.middleMass S z k i ≤
        (1+D.flankJoint S z i j k)*D.sampleMass S z i := by
      rw [add_mul,one_mul,D.flankMass_eq S z i j k hz]
      exact D.flankMass_union S z i j k hz
    have hh := pow_le_pow_left₀ (add_nonneg ap.le ak.le) h1 2
    linarith only [hh,sq_nonneg (D.middleMass S z i j * D.middleMass S z j i -
      D.middleMass S z i k * D.middleMass S z k i)]
  · linarith only [sq_nonneg (D.middleMass S z i j * D.middleMass S z i k -
      D.middleMass S z j i * D.middleMass S z k i)]
  · linarith only [mul_pos sp sk]
  · unfold pathBias Internal.bias
    field_simp
    ring
