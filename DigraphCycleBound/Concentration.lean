module

public import DigraphCycleBound.Scalar

@[expose] public section

/-! This file proves the scalar part of Lemma 7 in Section 5.2, bounding the double-hit deficit
at a pivot of largest intersection mass by 3ε/2. Read Proof/FlankConcentration.lean next for the
rectangle bounds that supply its hypotheses. -/

namespace CycleBound.Internal

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {A B C i j k : K}

/-- The quantity d₀ in Lemma 7 gives a lower bound for half the combined area of the two cross
blocks when the smaller intersection masses are B = a₂ and C = a₃. -/
def crossFloor (B C : K) := C*(3*B+C)/(B+3*C)

/-- For ordered nonnegative masses, d₀ lies between a₃ and the geometric mean of a₂ and a₃,
which justifies both lower bounds used for the cross blocks in Lemma 7. -/
lemma crossFloor_bounds (hc : 0 ≤ C) (h : C ≤ B) :
    C ≤ crossFloor B C ∧ crossFloor B C ^ 2 ≤ B*C := by
  rcases (hc.trans h).eq_or_lt with e | e
  · have z : C = 0 := by linarith
    simp [z,crossFloor]
  have pos : 0 < B+3*C := by linarith
  unfold crossFloor
  constructor
  · rw [le_div_iff₀ pos]
    linarith only [mul_nonneg hc (sub_nonneg.mpr h)]
  rw [div_pow,div_le_iff₀ (sq_pos_of_pos pos)]
  linarith only [mul_nonneg hc (pow_nonneg (sub_nonneg.mpr h) 3)]

/-- When the largest intersection mass is positive, the three sample mass bounds of Lemma 7
limit the other two double-hit probabilities together to one third of the first pivot’s deficit. -/
lemma sharpMass (ha : 0 < A) (hc : 0 ≤ C) (hcb : C ≤ B) (hba : B ≤ A)
    (hi : i*(A+3*B+3*C) ≤ A)
    (hj : j*(A+3*B+C+2*crossFloor B C) ≤ B)
    (hk : k*(A+B+C+4*crossFloor B C) ≤ C) :
    3*(j+k) ≤ 1-i := by
  let u := crossFloor B C
  let M := A+3*B+3*C
  let P := A+3*B+C+2*u
  let Q := A+B+C+4*u
  have hu : C ≤ u := (crossFloor_bounds hc hcb).1
  have hm : 0 < M := by unfold M; linarith
  have hp : 0 < P := by unfold P; linarith
  have hq : 0 < Q := by unfold Q; linarith
  have cmp : C*(M-Q)*P ≤ B*(P-M)*Q := by
    rcases (hc.trans hcb).eq_or_lt with e | e
    · rw [← e,show C = 0 by linarith]
      simp
    apply le_of_mul_le_mul_right _ (show 0 < B+3*C by linarith)
    have id : u*(B+3*C) = C*(3*B+C) :=
      div_mul_cancel₀ _ (show B+3*C ≠ 0 by linarith)
    have hh : 0 ≤ 2*B*Q-(B-C)*P := by
      have h2 : P ≤ 2*Q := by unfold P Q; linarith
      linarith only [mul_le_mul_of_nonneg_left h2 e.le,mul_nonneg hc hp.le]
    have h3 := mul_nonneg (mul_nonneg hc (sub_nonneg.mpr hcb)) hh
    have h4 := congrArg (fun x ↦ x*(2*B*Q+4*C*P)) id
    unfold M P Q at *
    linarith only [h3,h4]
  apply le_of_mul_le_mul_right _ hm
  have hsum : (j+k)*M ≤ B+C := by
    apply le_of_mul_le_mul_right _ (mul_pos hp hq)
    change j*P ≤ B at hj
    change k*Q ≤ C at hk
    linarith only [mul_le_mul_of_nonneg_right hj (mul_pos hm hq).le,
      mul_le_mul_of_nonneg_right hk (mul_pos hm hp).le,cmp]
  change i*M ≤ A at hi
  unfold M at *
  linarith only [hsum,hi]

/-- Under the cross-area bounds of Lemma 7 the three double-hit probabilities sum to at most one
and the deficit at a pivot of largest intersection mass is at most 3ε/2, even when all three
intersection masses vanish. -/
lemma concentration (ha : 0 ≤ A) (hc : 0 ≤ C) (hcb : C ≤ B) (hba : B ≤ A)
    (hi : i*(A+3*B+3*C) ≤ A)
    (hj : j*(A+3*B+C+2*crossFloor B C) ≤ B)
    (hk : k*(A+B+C+4*crossFloor B C) ≤ C)
    (zi : A = 0 → i = 0) (zj : B = 0 → j = 0) (zk : C = 0 → k = 0)
    (hn : 0 ≤ j) (hn' : 0 ≤ k) :
    i+j+k ≤ 1 ∧ 2*(1-i) ≤ 3*(1-(i+j+k)) := by
  rcases ha.eq_or_lt with e | e
  · rw [zi e.symm,zj (by linarith),zk (by linarith)]
    norm_num
  have h := sharpMass e hc hcb hba hi hj hk
  constructor <;> linarith only [h,hn,hn']
