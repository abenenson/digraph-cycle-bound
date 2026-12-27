module

public import DigraphCycleBound.Scalar

@[expose] public section

/-! This file proves the one-arc case of (22) in Section 4.1 for all three rows of Appendix A.
Lemma 5 bounds the gap between two path biases using the probability of a double hit. In Scalar
and Transfer, bias gives (m − n)/(m + n) for opposite path masses m and n, written m and ℓ in
(9). Tuning.bias is the slope b in P. Read IndependentCertificate.lean next for triples with
three holes. -/

namespace CycleBound.Internal

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable (τ : Scale) {r s t u x y X j : K}

/-- The charge Aᵢ in (17) combines both cross terms of the transferred square, with r and s the
hit rates at i and t and u the corresponding rates at the opposite pivots. -/
def charge (r s t u X : K) := 2*τ.mu K*X*factor τ r t*factor τ s u
/-- The shared sign contributes Γᵢ/4 to the covariance of two distinct free placements, where
corr gives Γᵢ from the double-hit probability j = Jᵢ and the modulation U = Ω of Section 3.2. -/
def corr (r s j x y : K) :=
  (j*τ.a K^2-(r+s-2*j)*τ.a K*τ.d K+(1+j-r-s)*τ.d K^2)*U x y

/-- Equation (18) bounds the charge Aᵢ using the adjusted hit rates and the squared path biases
x and y, allowing Pair.oneArc to eliminate the cross term X. -/
lemma Pair.bias (H : Pair r s t u x y X) :
    charge τ r s t u X ≤ τ.mu K*(R τ r t+R τ s u)*(1-Q x y/2) := by
  have h1 : 0 ≤ R τ r t := mul_nonneg H.left.lo (sq_nonneg _)
  have h2 : 0 ≤ R τ s u := mul_nonneg H.right.lo (sq_nonneg _)
  have h3 : 0 ≤ 1-Q x y/2 := by unfold Q; linarith [H.bx,H.byy]
  have h4 : (1-x^2)*(1-y^2) ≤ (1-Q x y/2)^2 := by
    unfold Q
    linarith only [sq_nonneg (x^2-y^2)]
  have h5 : 4*R τ r t*R τ s u ≤ (R τ r t+R τ s u)^2 := by
    linarith only [sq_nonneg (R τ r t-R τ s u)]
  have h6 := mul_le_mul h5 h4 (mul_nonneg (sub_nonneg.mpr H.bx) (sub_nonneg.mpr H.byy))
    (sq_nonneg _)
  apply le_of_sq_le_sq _ (mul_nonneg (mul_nonneg (τ.positive (K := K)).1.le
    (add_nonneg h1 h2)) h3)
  calc
    _ = (τ.mu K)^2*(4*R τ r t*R τ s u*((1-x^2)*(1-y^2))) := by
      unfold charge R
      simp only [mul_pow, H.det]
      ring
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left h6 (sq_nonneg (τ.mu K))]

/-- Keeping the double-hit contribution and bounding the loss on a single hit from above gives
the lower bound on Γᵢ needed to limit the backward-arc probability in (11). -/
lemma corr_lower (J : Joint r s j) (hx : x^2 ≤ 1) (hy : y^2 ≤ 1) :
    j*τ.a K^2*(1-Q x y/2)-(1-j)*τ.a K*τ.d K ≤ corr τ r s j x y := by
  obtain ⟨hl,_,h0,h1⟩ := modulation hx hy
  have hm : 0 ≤ r+s-2*j := by linarith [J.onlyL,J.onlyR]
  have hn : 0 ≤ 1+j-r-s := by linarith [J.neither]
  unfold corr
  cases τ <;> simp only [Scale.a,Scale.d] <;>
    linarith only [mul_le_mul_of_nonneg_left hl J.both, mul_le_mul_of_nonneg_left h1 hm,
      mul_nonneg hn h0, hn]

/-- The overlap constraint of Lemma 5 makes the affine lower bound Φ in Section 4.1 nonnegative
for z = ξ, the probability of missing at least one test, and bias gap δ. -/
lemma arcChord (z δ : K) (hd : 0 ≤ δ) (hu : z ≤ 1) (hs : 4*δ ≤ z*(2+3*δ)) :
    858/10000*δ ≤ 429/10000*z + ((1-z)*259/1000+z*148/1000)*δ^2/2 := by
  rcases le_total (429/10000 - 111/2000*δ^2) 0 with h | h
  · linarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu) h,
      sq_nonneg (1480*δ-858)]
  apply le_of_mul_le_mul_right _ (show 0 < 2+3*δ by linarith)
  linarith only [mul_le_mul_of_nonneg_right hs h, sq_nonneg δ, mul_nonneg (sq_nonneg δ) hd]

/-- The margin Δᵢ in (22) assigns each center its mean miss probability times the row constant
η, called fee here. -/
def request (r s : K) := τ.fee K*(1-(r+s)/2)

/-- Since a miss on either individual test precludes a double hit, the margin is at most η times
the probability ξ of missing at least one test. -/
lemma request_le (J : Joint r s j) : request τ r s ≤ τ.fee K*(1-j) := by
  apply mul_le_mul_of_nonneg_left _ (τ.positive (K := K)).2.2.2
  linarith only [J.onlyL,J.onlyR]

/-- For a triple with one arc, the two hole credits strictly exceed the backward-arc cost, the
charge Aᵢ and the margin Δᵢ together, proving (22) in this case. -/
lemma Pair.oneArc (H : Pair r s t u x y X) (J : Joint r s j) (ho : Spread x y j) :
    charge τ r s t u X + τ.lam K*(P τ x*(1-P τ y)-corr τ r s j x y/4) +
      request τ r s < P τ x+(1-P τ y) := by
  have e := corr_lower τ J H.bx H.byy
  have hu : R τ r t+R τ s u ≤ 2-(1-2*τ.theta K)*(1-j) := by
    have l := H.left.adjust τ H.revL
    have m := H.right.adjust τ H.revR
    cases τ <;> simp only [Scale.theta] at l m ⊢ <;> linarith only [l.2,m.2,J.neither]
  have hq : 0 ≤ 1-Q x y/2 := by unfold Q; linarith [H.bx,H.byy]
  have hc := (H.bias τ).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hu (τ.positive (K := K)).1.le) hq)
  have hj : 0 ≤ 1-j := by linarith [J.onlyL,H.left.hi]
  have hδ := arcChord (1-j) _ (abs_nonneg (x-y)) (by linarith [J.both]) ho
  rw [sq_abs] at hδ
  have he := request_le τ J
  have Hq : 0 ≤ Q x y := by unfold Q; positivity
  have l := mul_nonneg J.both Hq
  have m := mul_nonneg hj Hq
  have n := mul_nonneg J.both (sq_nonneg (x+y))
  have o := mul_nonneg hj (sq_nonneg (x+y))
  cases τ <;>
    simp only [P,Q,Scale.biasSlope,Scale.mu,Scale.lam,Scale.theta,Scale.q,Scale.p,
      Scale.a,Scale.d,Scale.fee] at e hc he l m ⊢ <;>
    linarith only [hc,e,he,hδ,l,m,n,o,hj,J.both,neg_le_abs (x-y),abs_nonneg (x-y)]
