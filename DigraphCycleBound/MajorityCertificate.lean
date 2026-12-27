module

public import DigraphCycleBound.Scalar

@[expose] public section

/-! These inequalities prove the numerical bounds for the majority column of Proposition 12 in
Appendix C. They combine a saving from pairing the two directions of a hole with a fourth-moment
bound on the imbalance of the pivot’s nonneighbors. Read MajorityMoments.lean next for joint
rounding of cost and gain. -/

namespace CycleBound.Internal

namespace Majority

/-- The comparison row uses μ = 35/83 to price the diagonal terms in paired. -/
def base : ℚ := Scale.comparison.mu ℚ
/-- The amplitude a = 0.74905 sets the response to the shared sign when the sample hits a
nonneighbor’s rectangle. -/
def hit : ℚ := Scale.comparison.a ℚ
/-- The amplitude d = 0.61757 gives the response −d to the shared sign on a miss. -/
def miss : ℚ := Scale.comparison.d ℚ
/-- At cut slope 83/118, this is the coefficient b = 35/59 of the path bias x in the mean side
sign. -/
def slope : ℚ := Scale.comparison.biasSlope ℚ
/-- Both transferred rows have the same hit rate h₀ = 61757/136662 at which the mean amplitude
vanishes. -/
def offset := miss/(hit+miss)
/-- The factor M(x) = 1 − x²/2 weakens the response to the shared sign as the absolute path bias
grows. -/
def modulation (x : ℚ) := 1-x^2/2
/-- The primary and comparison plans select the majority parameters in Appendix C for slopes
173/246 and 83/118 respectively. -/
inductive Plan | primary | comparison

/-- Each plan uses its corresponding row of Appendix A for the placement amplitudes, transfer
and margin η. -/
def Plan.scale : Plan → Scale
  | .primary => .primary
  | .comparison => .comparison

/-- The variance weight ψ vanishes once the nonneighbor count reaches N₀, which is 546 for the
primary plan and 188 for the comparison plan. -/
def Plan.cutoff : Plan → ℚ
  | .primary => 546
  | .comparison => 188

/-- The multiplier t₀ sets the scale L∗ in the fourth-moment bound, with values 24 and 277/20
for the primary and comparison plans. -/
def Plan.time : Plan → ℚ
  | .primary => 24
  | .comparison => 277/20

/-- The extra saving G retained per ordered hole is 0.0058 in the primary plan and 0.010 in the
comparison plan. -/
def Plan.gain : Plan → ℚ
  | .primary => 58/10000
  | .comparison => 1/100

/-- The required saving c/p per unordered hole in Proposition 12 is 109/173 for the primary plan
and 53/83 for the comparison plan. -/
def Plan.target : Plan → ℚ
  | .primary => 109/173
  | .comparison => 53/83

/-- For any row, h₀ = d/(a + d) is the hit rate at which the positive and negative amplitudes
balance. -/
def center (τ : Scale) := τ.d ℚ / (τ.a ℚ + τ.d ℚ)

/-- Pairing the two directions of a hole before dropping the nonnegative transfer term leaves at
least 0.18x² beyond the baseline saving 1 − 2μh₀, even with zero transfer. -/
lemma pairedAt (τ : Scale) {r t x : ℚ} (hr : UnitFrac r) (ht : UnitFrac t) (hx : x^2 ≤ 1) :
    τ.mu ℚ*(R τ r t + R τ t r)*(1-x^2) +
      1-2*τ.mu ℚ*center τ + 18/100*x^2 ≤
    1+τ.mu ℚ*(r+t-2*center τ)*modulation x := by
  have e := mul_nonneg (mul_nonneg (sub_nonneg.mpr hx) (sq_nonneg (r-t)))
    (show 0 ≤ 2 - 179/10000*(r+t) by linarith [hr.hi,ht.hi])
  unfold R factor modulation center
  cases τ <;>
    simp only [Scale.theta,Scale.mu,Scale.lam,Scale.p,Scale.q,Scale.a,Scale.d] <;>
    linarith only [e,mul_nonneg (add_nonneg hr.lo ht.lo) (sq_nonneg x),sq_nonneg x]

/-- At slope 83/118 the paired estimate reserves 0.09x² for each direction of the hole. -/
lemma paired {r t x : ℚ} (hr : UnitFrac r) (ht : UnitFrac t) (hx : x^2 ≤ 1) :
    base*(R .comparison r t + R .comparison t r)*(1-x^2) +
      1-2*base*offset + 18/100*x^2 ≤
    1+base*(r+t-2*offset)*modulation x := by
  exact pairedAt .comparison hr ht hx

variable (π : Plan)

/-- The weight ψ = κ max(0, N₀ − s) measures how much conditional variance the majority gain can
cover when the pivot has s nonneighbors. -/
def majorWeight (s : ℚ) := max 0 ((π.cutoff-s)*π.scale.fee ℚ/2)
/-- After reserving ψ from κ(N₀ − 1), the remainder T₀ is the coefficient of the miss
probability retained in the gain estimate. -/
def rebate (s : ℚ) := (π.cutoff-1)*π.scale.fee ℚ/2 - majorWeight π s
/-- The increment B₀ combines T₀ with 0.177ψ so that the terms in the miss probability 1 − r
cancel in the lower bound. -/
def extra (s : ℚ) := rebate π s + 177/1000 * majorWeight π s
/-- The coefficient (μ + B₀)/(a + d) weights the signed imbalance σY in the lower bound for the
gain |Y|/2. -/
def majorSlope (s : ℚ) := (π.scale.mu ℚ+extra π s)/(hit+miss)

/-- With at least one nonneighbor the weights are nonnegative, T₀ fits within the available
margin and the coefficient of σY leaves room for 0.177|Y|. -/
lemma weights {s : ℚ} (hs : 1 ≤ s) :
    0 ≤ majorWeight π s ∧ 0 ≤ rebate π s ∧ rebate π s ≤ (s-1)*π.scale.fee ℚ/2 ∧
    0 ≤ extra π s ∧ 0 ≤ majorSlope π s ∧ majorSlope π s + 177/1000 ≤ 1/2 := by
  unfold majorSlope extra rebate majorWeight hit miss
  rcases le_total 0 ((π.cutoff-s)*π.scale.fee ℚ/2) with h | h
  · rw [max_eq_right h]
    cases π <;>
      simp only [Plan.cutoff,Plan.scale,Scale.fee,Scale.mu,Scale.lam,Scale.p,Scale.q,
        Scale.a,Scale.d] at h ⊢ <;>
      rw [show (74905/100000+61757/100000 : ℚ) = 68331/50000 by norm_num] <;>
      refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith
  rw [max_eq_left h]
  cases π <;>
    simp only [Plan.cutoff,Plan.scale,Scale.fee,Scale.mu,Scale.lam,Scale.p,Scale.q,
      Scale.a,Scale.d] at h ⊢ <;>
    rw [show (74905/100000+61757/100000 : ℚ) = 68331/50000 by norm_num] <;>
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith

/-- Averaging the conditional sign variance vⱼ over the draws gives a lower bound that increases
with the miss probability and loses at most 0.07x² to path bias. -/
lemma variance {r x : ℚ} (hr : UnitFrac r) (hx : x^2 ≤ 1) :
    438/1000+177/1000*(1-r)-7/100*x^2 ≤
    1-(π.scale.biasSlope ℚ)^2*x^2-(miss^2+(hit^2-miss^2)*r)*modulation x^2 := by
  have hm : modulation x^2 ≤ 1-3*x^2/4 := by
    unfold modulation
    linarith only [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hx)]
  unfold hit miss
  cases π <;>
    simp only [Plan.scale,Scale.biasSlope,Scale.mu,Scale.lam,Scale.p,Scale.q,Scale.a,Scale.d] <;>
  linarith only [hm,mul_le_mul_of_nonneg_left hm hr.lo,
    mul_nonneg hr.lo (sq_nonneg x),sq_nonneg x,hr.lo,hr.hi]

/-- The reserved bias term, miss margin and extra contributions from the shared sign and
variance together yield at least G per ordered hole. -/
lemma per_gap {s r x : ℚ} (hs : 1 ≤ s) (hr : UnitFrac r) (hx : x^2 ≤ 1) :
    π.gain ≤ 9/100*x^2 + (s-1)*π.scale.fee ℚ/2*(1-r) +
      extra π s*(r-offset)*modulation x +
      majorWeight π s*(1-(π.scale.biasSlope ℚ)^2*x^2-(miss^2+(hit^2-miss^2)*r)*modulation x^2) := by
  obtain ⟨hw,ht,he,hb,_⟩ := weights π hs
  have h := mul_le_mul_of_nonneg_left (variance π hr hx) hw
  have l : r-offset-275/1000*x^2 ≤ (r-offset)*modulation x := by
    unfold offset hit miss modulation
    simp only [Scale.a,Scale.d]
    linarith only [mul_nonneg (sub_nonneg.mpr hr.hi) (sq_nonneg x),sq_nonneg x]
  have e := mul_le_mul_of_nonneg_left l hb
  have t := mul_le_mul_of_nonneg_right he (sub_nonneg.mpr hr.hi)
  simp only [extra,rebate,offset,hit,miss,Scale.a,Scale.d] at e t ht h ⊢
  cases π <;> norm_num [Plan.gain,Plan.cutoff,Plan.scale,Scale.fee] at e h ht hw t ⊢ <;>
    linarith only [h,e,t,hw,ht,sq_nonneg x,mul_nonneg hw (sq_nonneg x)]

/-- Adding G in both directions to the baseline saving exceeds the target c/p for each of the
two majority numerators in Proposition 12. -/
lemma numerator : π.target < 1-2*π.scale.mu ℚ*offset+2*π.gain := by
  cases π <;> norm_num [Plan.target,Plan.gain,Plan.scale,offset,hit,miss,Scale.mu,
    Scale.lam,Scale.p,Scale.q,Scale.d,Scale.a]

/-- For a realized imbalance u = Y and scale l = L∗, the quadratic and quartic terms give a
pointwise lower bound on 2L∗³|Y| that can be averaged during rounding. -/
lemma endpoint (u l : ℚ) (hl : 0 ≤ l) :
    3*l^2*u^2-u^4 ≤ 2*l^3*|u| := by
  have e := mul_nonneg (mul_nonneg (abs_nonneg u) (sq_nonneg (|u|-l)))
    (add_nonneg (abs_nonneg u) (show 0 ≤ 2*l by linarith))
  have id : |u|^4 = u^4 := by
    convert congrArg (fun a : ℚ ↦ a^2) (sq_abs u) using 1 <;> ring
  linarith only [e,id,congrArg (fun x ↦ x*l^2) (sq_abs u)]

/-- Bounding the mixed term in the fourth moment of Y controls vΣ² E[Y⁴] by (3s + 10)Q₂³ for s
nonneighbors. -/
lemma fourth_bound {s u v t q : ℚ} (hv : 0 ≤ v) (hs : v ≤ s)
    (ht : |t| ≤ v) (hq : 0 ≤ q) :
    v^2*(3*(v+u^2)^2-2*u^4-8*u*t+4*v-6*q) ≤ (3*s+10)*(v+u^2)^3 := by
  have hw : 0 ≤ v+u^2 := by positivity
  have h : -8*u*t ≤ (3*u^2+6)*v := by
    have hh : 8*|u| ≤ 3*u^2+6 := by
      linarith only [sq_nonneg (3*|u|-4),sq_abs u]
    have l := neg_le_abs (u*t)
    rw [abs_mul] at l
    linarith only [l,mul_le_mul_of_nonneg_left ht (abs_nonneg u),
      mul_le_mul_of_nonneg_right hh hv]
  have low := mul_le_mul_of_nonneg_left
    (show 3*(v+u^2)^2-2*u^4-8*u*t+4*v-6*q ≤ 3*(v+u^2)^2+(3*u^2+10)*v by
      linarith only [h,hq,pow_nonneg (sq_nonneg u) 2]) (sq_nonneg v)
  have le : v ≤ v+u^2 := by linarith [sq_nonneg u]
  linarith only [low,pow_le_pow_left₀ hv le 3,
    mul_le_mul_of_nonneg_right hs (pow_nonneg hw 3),
    mul_nonneg (mul_nonneg hv (sq_nonneg u))
      (sub_nonneg.mpr (pow_le_pow_left₀ hv le 2))]

/-- When ψ and vΣ are positive, choosing L∗ from the second moment W = Q₂ makes the polynomial
bound using the fourth moment p cover the variance credit ψvΣ. -/
lemma poly_credit {s v W p : ℚ} (hs : 0 ≤ s) (hv : 0 < v) (hw : 0 < W)
    (hp : v^2*p ≤ (3*s+10)*W^3) (h : 0 < majorWeight π s) :
    let l := π.time*W/v
    majorWeight π s*v ≤ 177/1000*((3*l^2*W-p)/(2*l^3)) := by
  have h' : 0 < (π.cutoff-s)*π.scale.fee ℚ/2 :=
    (lt_max_iff.mp h).resolve_left (lt_irrefl _)
  dsimp only [majorWeight]
  rw [max_eq_right h'.le]
  cases π <;> simp only [Plan.time,Plan.cutoff,Plan.scale,Scale.fee] <;> field_simp <;>
    linarith only [hp,pow_pos hw 3,mul_nonneg hs (pow_pos hw 3).le]
