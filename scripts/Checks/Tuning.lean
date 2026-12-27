module

import DigraphCycleBound.Tuning
import DigraphCycleBound.ArcCertificate

/-! # The full scalar tests and examples separating their hypotheses -/

open CycleBound.Tuning

namespace TuningChecks

/-- Direct application with all numerical hypotheses and both test domains exposed. -/
theorem paper (μ a d θ ρ α c : ℝ)
    (hm : 0 < μ ∧ μ ≤ 1/2) (hd : 0 < d ∧ d ≤ a ∧ a ≤ 1)
    (ht : 0 < θ ∧ θ ≤ 1/2) (hr : 0 < ρ ∧ ρ < 1)
    (amp : d*(a+d) ≥ 2*μ) (total : 2*μ+a^2/2+d^2 ≤ 3/2+μ*c)
    (res : μ*(1-ρ)*(1-θ)^2 ≥ a*d/2+(2*μ/(1+μ))^2/4)
    (ha : 0 < α ∧ α ≤ 2*θ-(2+12*ρ)*θ^2)
    (hc : 0 < c ∧ c ≤ (2/α+8/(3*ρ))⁻¹)
    (test : ∀ δ ξ : ℝ, 0 ≤ δ → δ ≤ 2 → 4*δ/(2+3*δ) ≤ ξ → ξ ≤ 1 →
      (9*μ-3-(1+μ)*a^2)/4-(μ*(1-2*θ)-(1+μ)*(a^2+a*d)/4)*ξ+
        μ*(1-μ)/(2*(1+μ))*δ-
        (μ*(1-(1-2*θ)*ξ/2)-(1+μ)*((1-ξ)*a^2+(2*μ/(1+μ))^2)/8)*δ^2/2 ≤ 0) :
    625/889 < 1/(1+μ) ∧
    ((∀ δ ξ : ℝ, 0 ≤ δ → δ ≤ 2 → 4*δ/(2+3*δ) ≤ ξ → ξ ≤ 1 →
      0-(μ*(1-2*θ)-(1+μ)*(a^2+a*d)/4)*ξ+μ*(1-μ)/(2*(1+μ))*δ-
        (μ*(1-(1-2*θ)*ξ/2)-(1+μ)*((1-ξ)*a^2+(2*μ/(1+μ))^2)/8)*δ^2/2 ≤ 0) →
      100000/142207 < 1/(1+μ)) := by
  have H : Conditions μ a d θ ρ α c :=
    ⟨hm.1,hm.2,hd.1,hd.2.1,hd.2.2,ht.1,ht.2,hr.1,hr.2,amp,total,res,
      ha.1,ha.2,hc.1,hc.2⟩
  exact floors H test

lemma chord {θ k : ℝ} (hk : k ≤ 0)
    (hl : 429/10000 ≤ K1 (2/5) (2/3) (2/3) θ-k)
    (ht : 3/200 ≤ θ) : Test (2/5) (2/3) (2/3) θ k := by
  intro δ ξ hd _ hs hu
  have hp : 0 < 2+3*δ := by linarith only [hd]
  have hx : 0 ≤ ξ := (div_nonneg (by positivity) hp.le).trans hs
  have e := CycleBound.Internal.arcChord ξ δ hd hu ((div_le_iff₀ hp).mp hs)
  have hb : (1-ξ)*259/1000+ξ*148/1000 ≤ curvature (2/5) (2/3) θ ξ := by
    unfold curvature bias
    norm_num
    linarith only [hx,hu,mul_le_mul_of_nonneg_right ht hx]
  have h2 : K2 (2/5) ≤ 858/10000 := by norm_num [K2]
  linarith only [e,mul_le_mul_of_nonneg_right hb (sq_nonneg δ),
    mul_le_mul_of_nonneg_right h2 hd,mul_le_mul_of_nonneg_right hl hx,
    mul_nonpos_of_nonpos_of_nonneg hk (sub_nonneg.mpr hu)]

theorem simultaneous :
    Conditions (2/5) (2/3) (2/3) (3/200) (1/10) (1/50) (1/200) ∧
    Test (2/5) (2/3) (2/3) (3/200) (K0 (2/5) (2/3)) ∧
    Test (2/5) (2/3) (2/3) (3/200) 0 := by
  refine ⟨?_,?_,?_⟩
  · constructor <;> norm_num [bias]
  · apply chord <;> norm_num [K0,K1]
  · apply chord <;> norm_num [K1]

theorem separate :
    Conditions (2/5) (2/3) (2/3) (3/50) (1/10) (1/50) (1/200) ∧
    Test (2/5) (2/3) (2/3) (3/50) (K0 (2/5) (2/3)) ∧
    ¬ Test (2/5) (2/3) (2/3) (3/50) 0 := by
  have H : Conditions (2/5) (2/3) (2/3) (3/50) (1/10) (1/50) (1/200) := by
    constructor <;> norm_num [bias]
  refine ⟨H,chord (by norm_num [K0]) (by norm_num [K1,K0]) (by norm_num),?_⟩
  intro z
  have e := first_order H z
  norm_num [K1,K2] at e

end TuningChecks
