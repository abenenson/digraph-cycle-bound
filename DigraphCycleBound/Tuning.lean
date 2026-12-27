module

public import DigraphCycleBound.Scalar
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-! Proposition 14 in Appendix D bounds how far the slope can fall when seven real parameters
vary subject to the scalar tests. The proof does not require a graph realizing the parameters.
Read ArcCertificate.lean next for the one-arc estimate at the three chosen slopes. -/

noncomputable section
namespace CycleBound.Tuning

/-- In Section 3.2, b = 2μ/(1+μ) scales the path imbalance in the right-placement probability,
while bias in Transfer and Scalar denotes the imbalance x = (m−n)/(m+n), with n written ℓ in
(9). -/
def bias (μ : ℝ) := 2*μ/(1+μ)
/-- The constant K₀ in Section 4.1 is the one-arc residual bound when both biases vanish and
both vertices always hit. -/
def K0 (μ a : ℝ) := (9*μ-3-(1+μ)*a^2)/4
/-- In Section 4.1, K₁ multiplies the double-hit deficit ξ = 1−Jᵢ in the term subtracted from
the one-arc bound. -/
def K1 (μ a d θ : ℝ) := μ*(1-2*θ)-(1+μ)*(a^2+a*d)/4
/-- In Section 4.1, K₂ measures the linear increase allowed in the one-arc bound as the bias
difference δ = |x−y| grows. -/
def K2 (μ : ℝ) := μ*(1-μ)/(2*(1+μ))
/-- The coefficient ℬ(ξ) of Section 4.1 multiplies the subtracted sum of squared biases Q, which
the test in (29) replaces by its lower bound δ²/2. -/
def curvature (μ a θ ξ : ℝ) :=
  μ*(1-(1-2*θ)*ξ/2)-(1+μ)*((1-ξ)*a^2+bias μ^2)/8

/-- Equation (29) tests the one-arc bound throughout the overlap range of Lemma 5, with k = K₀
for the full test and k = 0 for the additional test. -/
def Test (μ a d θ k : ℝ) : Prop :=
  ∀ δ ξ : ℝ, 0 ≤ δ → δ ≤ 2 → 4*δ/(2+3*δ) ≤ ξ → ξ ≤ 1 →
    k-K1 μ a d θ*ξ+K2 μ*δ-curvature μ a θ ξ*δ^2/2 ≤ 0

/-- These are the parameter ranges and scalar inequalities of Proposition 14 before either
one-arc test, with c denoting the paper’s c_* for the saving from transfer. -/
structure Conditions (μ a d θ ρ α c : ℝ) : Prop where
  mu_pos : 0 < μ
  mu_le : μ ≤ 1/2
  d_pos : 0 < d
  d_le : d ≤ a
  a_le : a ≤ 1
  theta_pos : 0 < θ
  theta_le : θ ≤ 1/2
  rho_pos : 0 < ρ
  rho_lt : ρ < 1
  amp : 2*μ ≤ d*(a+d)
  total : 2*μ+a^2/2+d^2 ≤ 3/2+μ*c
  reserve : a*d/2+bias μ^2/4 ≤ μ*(1-ρ)*(1-θ)^2
  alpha_pos : 0 < α
  alpha_le : α ≤ 2*θ-(2+12*ρ)*θ^2
  c_pos : 0 < c
  c_le : c ≤ (2/α+8/(3*ρ))⁻¹

variable {μ a d θ ρ α c : ℝ}

/-- The full test at δ = ξ = 0 forces the squared hit amplitude a² to reach the threshold ℓ_* of
Appendix D. -/
lemma origin (h : Test μ a d θ (K0 μ a)) : 0 ≤ (1+μ)*a^2-9*μ+3 := by
  have e := h 0 0 le_rfl (by norm_num) (by norm_num) (by norm_num)
  unfold K0 at e
  linarith only [e]

/-- The identity λb = 2μ lets the tuning estimates simplify products of λ with b or b². -/
lemma bias_eq (hp : 0 < μ) : (1+μ)*bias μ = 2*μ := by
  unfold bias
  exact mul_div_cancel₀ _ (by linarith only [hp] : (1:ℝ)+μ ≠ 0)

/-- Writing 2K₂ as μ(1−b) removes the denominator from the linear term when combining either
test with the bound on K₁. -/
lemma K2_eq (hp : 0 < μ) : 2*K2 μ = μ*(1-bias μ) := by
  have h : 0 < 1+μ := by linarith only [hp]
  have e : K2 μ*(2*(1+μ)) = μ*(1-μ) := div_mul_cancel₀ _ (by positivity)
  apply mul_left_cancel₀ h.ne'
  linarith only [e,congrArg (fun x : ℝ ↦ μ*x) (bias_eq hp)]

/-- Along the lower overlap boundary ξ = 4δ/(2+3δ), the zero-constant test bounds the excess of
2K₂ over 4K₁ by 2δ. -/
lemma boundary (H : Conditions μ a d θ ρ α c) (z : Test μ a d θ 0)
    (δ : ℝ) (hp : 0 < δ) (hd : δ ≤ 2) :
    2*K2 μ-4*K1 μ a d θ ≤ 2*δ := by
  let ξ := 4*δ/(2+3*δ)
  have hm := H.mu_pos
  have hl : 0 < 2+3*δ := by linarith only [hp]
  have hx : 0 ≤ ξ := div_nonneg (by positivity) hl.le
  have hu : ξ ≤ 1 := (div_le_iff₀ hl).mpr (by linarith only [hd])
  have he : ξ*(2+3*δ) = 4*δ := div_mul_cancel₀ _ hl.ne'
  have hc : curvature μ a θ ξ ≤ 1/2 := by
    have u : 0 ≤ 1-2*θ := by linarith only [H.theta_le]
    have v : 0 ≤ 1-ξ := sub_nonneg.mpr hu
    unfold curvature
    linarith only [H.mu_le, mul_nonneg hm.le (mul_nonneg u hx),
      mul_nonneg (show 0 ≤ 1+μ by positivity)
        (add_nonneg (mul_nonneg v (sq_nonneg a)) (sq_nonneg (bias μ)))]
  have h2 : 0 ≤ K2 μ := by
    unfold K2
    exact div_nonneg (mul_nonneg hm.le (by linarith only [H.mu_le])) (by positivity)
  have hc' : curvature μ a θ ξ*(2+3*δ) ≤ 4 := by
    linarith only [mul_le_mul_of_nonneg_right hc hl.le, hd]
  have e := mul_le_mul_of_nonneg_right (z δ ξ hp.le hd le_rfl hu) hl.le
  apply le_of_mul_le_mul_right _ hp
  linarith only [e, congrArg (fun x : ℝ ↦ K1 μ a d θ*x) he,
    mul_le_mul_of_nonneg_right hc' (sq_nonneg δ), mul_nonneg h2 (sq_nonneg δ)]

/-- A sufficiently small positive δ on the overlap boundary rules out K₂ > 2K₁ in the
zero-constant test. -/
lemma first_order (H : Conditions μ a d θ ρ α c) (z : Test μ a d θ 0) :
    K2 μ ≤ 2*K1 μ a d θ := by
  apply le_of_not_gt
  intro h
  let g := 2*K2 μ-4*K1 μ a d θ
  have hg : 0 < g := by unfold g; linarith only [h]
  have e := boundary H z (min 1 (g/4)) (lt_min (by norm_num) (by positivity))
    ((min_le_left _ _).trans (by norm_num))
  change g ≤ _ at e
  linarith only [hg, e, min_le_right (1:ℝ) (g/4)]

/-- Eliminating the miss amplitude d gives the lower bound in (30) on the transfer saving μc_*
needed for a given hit amplitude. -/
lemma expenditure (H : Conditions μ a d θ ρ α c) :
    13*μ/4+23*a^2/96-3/2 ≤ μ*c := by
  linarith only [H.amp,H.total,sq_nonneg (d-5*a/6)]

/-- Dropping the factor (1−θ)² from the reserve constraint lets both proofs bound ρ without
first bounding θ. -/
lemma reserve_simple (H : Conditions μ a d θ ρ α c) :
    a*d/2+bias μ^2/4 ≤ μ*(1-ρ) := by
  have e : (1-θ)^2 ≤ 1 := by
    linarith only [mul_nonneg H.theta_pos.le (show 0 ≤ 2-θ by linarith only [H.theta_le])]
  have h := mul_nonneg H.mu_pos.le (sub_nonneg.mpr H.rho_lt.le)
  linarith only [H.reserve,mul_le_mul_of_nonneg_left e h]

/-- A denominator-free form of 1/c ≥ 1/θ + 1 + 8/(3ρ). -/
lemma reciprocal (H : Conditions μ a d θ ρ α c) {k : ℝ}
    (h : (k-1)*(3*ρ) ≤ 8) : c+k*c*θ ≤ θ := by
  have ha := H.alpha_pos
  have hr := H.rho_pos
  have ht := H.theta_pos
  have hα : α*(1+θ) ≤ 2*θ := by
    have e : α ≤ 2*θ-2*θ^2 := by
      linarith only [H.alpha_le,mul_nonneg hr.le (sq_nonneg θ)]
    linarith only [mul_le_mul_of_nonneg_right e (show 0 ≤ 1+θ by positivity),
      mul_nonneg ht.le (sq_nonneg θ)]
  have h1 : 1+θ ≤ 2/α*θ := by
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ ha).mpr (by linarith only [hα])
  have h2 := (le_div_iff₀ (show 0 < 3*ρ by positivity)).mpr h
  have hb : c*(2/α+8/(3*ρ)) ≤ 1 := by
    apply (le_div_iff₀ (by positivity : (0:ℝ) < 2/α+8/(3*ρ))).mp
    rw [one_div]
    exact H.c_le
  have hl : 1+k*θ ≤ (2/α+8/(3*ρ))*θ := by
    linarith only [h1,mul_le_mul_of_nonneg_right h2 ht.le]
  linarith only [mul_le_mul_of_nonneg_left hl H.c_pos.le,
    mul_le_mul_of_nonneg_right hb ht.le]

/-- The quantity λ(a²−ℓ_*) measures how far a² exceeds the threshold in Appendix D and equals
four times the slack −K₀ at the origin. -/
def excess (μ a : ℝ) := (1+μ)*a^2-9*μ+3

/-- Eliminating ad from K₁ bounds the benefit of the double-hit deficit while retaining the loss
from any excess at the origin. -/
lemma linear_budget (H : Conditions μ a d θ ρ α c) :
    4*K1 μ a d θ ≤ 6-12*μ-4*μ^2-8*μ*θ+(1+μ)*μ*c-3*excess μ a/2 := by
  have e : 4*μ-3/2+a^2/2-μ*c ≤ a*d := by linarith only [H.amp,H.total]
  have hp : 0 ≤ 1+μ := by linarith only [H.mu_pos]
  unfold K1 excess
  linarith only [mul_le_mul_of_nonneg_left e hp]

/-- Evaluating the full test at δ = 1/4 and ξ = 4/11 bounds the transfer weight θ in terms of μ,
c_* and the slack at the origin. -/
lemma interior (H : Conditions μ a d θ ρ α c) (t : Test μ a d θ (K0 μ a)) :
    63*μ*θ/8 ≤ 6+21/256-(13+87/256)*μ-4*μ^2+
      165*μ*bias μ/128+(1+μ)*μ*c+5*excess μ a/4 := by
  have e := t (1/4) (4/11) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have eb : (1+μ)*bias μ^2 = 2*μ*bias μ := by
    rw [pow_two,← mul_assoc,bias_eq H.mu_pos]
  have h0 := origin t
  have h1 := linear_budget H
  unfold K0 curvature at e
  unfold excess at h1 ⊢
  linarith only [e,h0,h1,K2_eq H.mu_pos,eb]

/-- For μ ≥ m the bias rises by at most twice the increase in μ. -/
lemma bias_upper (hp : 0 < μ) {m : ℝ} (hm : 0 < m) (h : m ≤ μ) :
    bias μ ≤ 2*m/(1+m)+2*(μ-m) := by
  have e := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ bias m by
    unfold bias
    positivity)
  change bias μ ≤ bias m+2*(μ-m)
  apply le_of_mul_le_mul_left _ (show 0 < 1+μ by positivity)
  linarith only [bias_eq hp,bias_eq hm,e,mul_nonneg hp.le (sub_nonneg.mpr h)]

/-- For μ ≥ 0.4224 the first four terms in Appendix D’s upper bound on 63θ/8 total less than
0.137. -/
lemma interior_numeric (h : 4224/10000 ≤ μ) :
    6+21/256-(13+87/256)*μ-4*μ^2+165*μ*bias μ/128 < 137*μ/1000 := by
  have hp : 0 < μ := by linarith only [h]
  have e := bias_upper hp (by norm_num) h
  norm_num at e
  linarith only [h,mul_le_mul_of_nonneg_left e hp.le,mul_nonneg hp.le (sub_nonneg.mpr h)]

/-- For μ ≥ 0.42207 the bound 𝒦(μ) < 0.1214 limits the transfer weight allowed by the
first-order test. -/
lemma first_numeric (h : 42207/100000 ≤ μ) :
    6-13*μ-4*μ^2+μ*bias μ < 1214*μ/10000 := by
  have hp : 0 < μ := by linarith only [h]
  have e := bias_upper hp (by norm_num) h
  norm_num at e
  linarith only [h,mul_le_mul_of_nonneg_left e hp.le,mul_nonneg hp.le (sub_nonneg.mpr h)]

/-- For μ ≥ 0.4224 the reserve constraint forces ρ below 0.3, allowing the reciprocal estimate
with k = 9. -/
lemma rho_bound (H : Conditions μ a d θ ρ α c) (h : 4224/10000 ≤ μ) :
    ρ < 3/10 := by
  have hp : 0 < 1+μ := by linarith only [h]
  have hb : 2*(1+μ)/5 < bias μ := by
    apply lt_of_mul_lt_mul_left _ hp.le
    linarith only [bias_eq H.mu_pos,h,
      mul_le_mul_of_nonneg_left H.mu_le H.mu_pos.le]
  have hb0 : 0 < bias μ := by linarith only [hb,h]
  have hb2 : 4*μ/5 < bias μ^2 := by
    linarith only [mul_lt_mul_of_pos_right hb hb0,bias_eq H.mu_pos]
  have had : μ ≤ a*d := by
    linarith only [H.amp,mul_le_mul_of_nonneg_left H.d_le H.d_pos.le]
  apply lt_of_mul_lt_mul_left _ H.mu_pos.le
  linarith only [reserve_simple H,had,hb2]

/-- For μ ≥ 0.4224 the full test forces c_* above 0.018 and limits the slack at the origin by
the amount left above that threshold. -/
lemma spending_gap (H : Conditions μ a d θ ρ α c) (t : Test μ a d θ (K0 μ a))
    (h : 4224/10000 ≤ μ) :
    18/1000 < c ∧ 23*excess μ a ≤ 144*μ*(c-18/1000) := by
  have hp : 0 < 1+μ := by linarith only [h]
  have he : 0 ≤ excess μ a := origin t
  have e : 23*excess μ a < 96*(1+μ)*μ*(c-18/1000) := by
    have b : 3+(1+μ)*(5635/10000) < 9*μ := by linarith only [h]
    have f : 13*μ/4+23*(5635/10000)/96-3/2 > μ*(18/1000) := by
      linarith only [h]
    unfold excess
    linarith only [b,mul_le_mul_of_nonneg_left (expenditure H) hp.le,
      mul_lt_mul_of_pos_left f hp]
  have hc : 18/1000 < c := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ (1+μ)*μ from mul_nonneg hp.le H.mu_pos.le)
    linarith only [e,he]
  have u := mul_le_mul_of_nonneg_right H.mu_le
    (mul_nonneg H.mu_pos.le (sub_nonneg.mpr hc.le))
  exact ⟨hc,by linarith only [e,u]⟩

/-- The full test alone under the parameter conditions forces μ below 0.4224 because the
transfer required by (30) would otherwise exceed what the test permits. -/
lemma full_ceiling (H : Conditions μ a d θ ρ α c) (t : Test μ a d θ (K0 μ a)) :
    μ < 4224/10000 := by
  apply lt_of_not_ge
  intro h
  obtain ⟨hc,hg⟩ := spending_gap H t h
  have hr := rho_bound H h
  have ht : c+9*c*θ ≤ θ := reciprocal H (by linarith only [hr])
  have fee := mul_le_mul_of_nonneg_right H.mu_le (mul_nonneg H.mu_pos.le H.c_pos.le)
  have u : 63*θ/8 < 137/1000+3*c/2+180/23*(c-18/1000) := by
    apply lt_of_mul_lt_mul_left _ H.mu_pos.le
    linarith only [interior H t,interior_numeric h,fee,hg]
  linarith only [u,ht,hc,mul_le_mul_of_nonneg_right hc.le H.theta_pos.le]

/-- For μ ≥ 0.42207 the full test at the origin and the additional first-order constraint
together force 8θ−3c_*/2 below 0.1214. -/
lemma tightened (H : Conditions μ a d θ ρ α c) (t : Test μ a d θ (K0 μ a))
    (z : Test μ a d θ 0) (h : 42207/100000 ≤ μ) :
    8*θ-3*c/2 < 1214/10000 := by
  have he : 0 ≤ excess μ a := origin t
  have fee := mul_le_mul_of_nonneg_right H.mu_le (mul_nonneg H.mu_pos.le H.c_pos.le)
  apply lt_of_mul_lt_mul_left _ H.mu_pos.le
  linarith only [he,linear_budget H,first_order H z,K2_eq H.mu_pos,first_numeric h,fee]

/-- With both tests on the same parameters, the reserve constraint and the reciprocal bound on
c_* rule out μ ≥ 0.42207. -/
lemma zero_ceiling (H : Conditions μ a d θ ρ α c) (t : Test μ a d θ (K0 μ a))
    (z : Test μ a d θ 0) : μ < 42207/100000 := by
  apply lt_of_not_ge
  intro h
  have hp : 0 < 1+μ := by linarith only [h]
  have ha : 56159/100000 < a^2 := by
    apply lt_of_mul_lt_mul_left _ hp.le
    linarith only [origin t,h]
  have hc : 1485/100000 < c := by
    apply lt_of_mul_lt_mul_left _ H.mu_pos.le
    linarith only [ha,expenditure H,h]
  have u := tightened H t z h
  have ct : c ≤ θ := by
    have e : c+1*c*θ ≤ θ := reciprocal H (by norm_num)
    linarith only [e,mul_nonneg H.c_pos.le H.theta_pos.le]
  have small : c < 187/10000 := by linarith only [ct,u]
  have hd : d^2 < 385/1000 := by
    linarith only [H.total,h,ha,mul_le_mul_of_nonneg_right H.mu_le H.c_pos.le,small]
  have hb : 59/100 < bias μ := by
    apply lt_of_mul_lt_mul_left _ hp.le
    linarith only [bias_eq H.mu_pos,h]
  have hb2 : 385/1000 < μ/2+bias μ^2/2 := by
    linarith only [sq_nonneg (bias μ-59/100),hb,h]
  have hr : ρ < 1/4 := by
    apply lt_of_mul_lt_mul_left _ H.mu_pos.le
    linarith only [reserve_simple H,H.amp,hd,hb2]
  have ht : c+35/3*c*θ ≤ θ := reciprocal H (by linarith only [hr])
  linarith only [u,ht,hc,mul_le_mul_of_nonneg_right hc.le H.theta_pos.le]

/-- Under the scalar conditions of Proposition 14, the full test forces the slope 1/λ above
625/889, and imposing the zero-constant test as well on the same parameters forces it above
100000/142207. -/
theorem floors (H : Conditions μ a d θ ρ α c) (t : Test μ a d θ (K0 μ a)) :
    625/889 < 1/(1+μ) ∧ (Test μ a d θ 0 → 100000/142207 < 1/(1+μ)) := by
  have hp : 0 < 1+μ := by linarith only [H.mu_pos]
  constructor
  · rw [lt_div_iff₀ hp]
    linarith only [full_ceiling H t]
  intro z
  rw [lt_div_iff₀ hp]
  linarith only [zero_ceiling H t z]

end CycleBound.Tuning
