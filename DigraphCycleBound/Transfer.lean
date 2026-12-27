module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.Ring.Abs

@[expose] public section

/-! This file proves rational bounds for triples with one arc or three holes using the transfer
argument of Sections 3–5 at slope 83/118. The amplitudes, transfer weight and reserve differ
from Appendix A, and the public cut and feedback bounds use the weighted proof. Read
Triples.lean next for the companion calculation. -/

namespace CycleBound

namespace Internal.RationalTransfer

/-- The excess μ of the backward arc multiplier λ over one weights the remaining path costs in
Section 3.3 at slope 83/118. -/
abbrev μ : ℚ := 35/83
/-- The reciprocal slope λ of Section 2.2 charges 118/83 for a backward arc against one unit of
credit for a crossing hole. -/
abbrev lam : ℚ := 118/83
/-- The transfer weight θ here is 29/2000 and controls how much path cost moves to the endpoint
with the lower hit rate in Section 3.3. -/
abbrev θ : ℚ := 29/2000
/-- A hit gives the shared sign the positive coefficient a in Section 3.2, here 7479/10000
before modulation. -/
abbrev a : ℚ := 7479/10000
/-- A miss gives the shared sign the negative coefficient −d in Section 3.2, with d here equal
to 61763/100000 before modulation. -/
abbrev d : ℚ := 61763/100000
/-- The constant b of Section 3.2, called Tuning.bias in the tuning tests, scales the path
imbalance x in the mean placement probability P(x). -/
abbrev b : ℚ := 35/59
/-- The factor fᵢⱼ of Section 3.3 reduces the path contribution at i when its hit rate r exceeds
the reverse rate t at j. -/
abbrev f (r t : ℚ) := 1 - θ * (r-t)
/-- The adjusted rate Rᵢⱼ of Section 3.3 includes the square of the transfer factor because it
enters the square of the path sum. -/
abbrev R (r t : ℚ) := r * f r t ^ 2
/-- For a nonneighbor of bias x, P(x) in Section 3.2 is the chance of going right after
averaging over the fair sign. -/
abbrev P (x : ℚ) := (1 + b*x)/2
/-- The product Ω of the two modulation factors M(x) and M(y) in Section 3.2 scales the effect
of the shared sign on a pair. -/
abbrev U (x y : ℚ) := (1-x^2/2)*(1-y^2/2)
/-- The sum Q of the two squared path biases measures how much the biases reduce the charge
bound in (18). -/
abbrev Q (x y : ℚ) := x^2+y^2
/-- The zero-hit constant M₀ of Section 4.2 also bounds the single-hit case here, while the
paper uses M(x) for modulation. -/
abbrev M : ℚ := d^2/2
/-- The two-hit constant M₂ of Section 4.2 bounds the contribution when the shared sample hits
both rectangles. -/
abbrev F : ℚ := 2*μ+a^2/2
/-- The coefficient h in (23) measures the saving from the squared biases after reserving a
fraction ρ = 19/100 of the charge estimate for unequal hit rates. -/
abbrev h : ℚ := μ*(81/100)*(1-θ)^2

end Internal.RationalTransfer

open Internal.RationalTransfer

/-- A ratio in the closed unit interval. -/
structure UnitFrac (r : ℚ) : Prop where
  lo : 0 ≤ r
  hi : r ≤ 1

variable {r s t u x y X : ℚ}

/-- Keeping both hit rates in the unit interval bounds the change in the transfer factor from
one by θ before squaring. -/
lemma UnitFrac.transfer (hr : UnitFrac r) (ht : UnitFrac t) :
    1-θ ≤ f r t ∧ f r t ≤ 1+θ := by
  unfold f θ
  constructor <;> linarith [hr.lo, hr.hi, ht.lo, ht.hi]

/-- The bounds on Rᵢⱼ in (16) give a lower estimate for the bias saving and an upper estimate
for the one-arc charge. -/
lemma UnitFrac.adjust (hr : UnitFrac r) (ht : UnitFrac t) :
    r*(1-θ)^2 ≤ R r t ∧ R r t ≤ r+2*θ*(1-r) := by
  have hf := (hr.transfer ht).1
  have h0 : 0 ≤ 1-θ := by unfold θ; norm_num
  constructor
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hf 2) hr.lo
  have hu : f r t ≤ 1+θ*(1-r) := by unfold f θ; linarith [ht.hi]
  have hm := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (h0.trans hf) hu 2) hr.lo
  unfold R θ at *
  linarith only [hm, mul_nonneg (sq_nonneg (1-r)) (show 0 ≤ 2-29/2000*r by linarith [hr.hi])]

/-- The quadratic form N of Section 5.1 measures the gap between the two weighted squares
together and their cross term at multipliers p and q, called ℓ₁ and ℓ₂ in the paper. -/
def Internal.RationalTransfer.N (r s X p q : ℚ) := r*p^2+s*q^2-2*X*p*q

/-- The bound on X² makes N nonnegative even for zero hit rates, so the perturbation argument
needs no division by either rate. -/
lemma psd (hr : UnitFrac r) (hs : UnitFrac s) (hx : X^2 ≤ r*s) (p q : ℚ) :
    0 ≤ N r s X p q := by
  have he := mul_le_mul_of_nonneg_right hx (sq_nonneg (p*q))
  unfold N
  have hl := le_of_sq_le_sq (a := 2*X*p*q) (b := r*p^2+s*q^2)
    (by linarith only [he, sq_nonneg (r*p^2-s*q^2)])
    (add_nonneg (mul_nonneg hr.lo (sq_nonneg _)) (mul_nonneg hs.lo (sq_nonneg _)))
  linarith only [hl]

/-- Moving the two multipliers away from one preserves part of the saving from unequal hit rates
at a cost quadratic in the two changes. -/
lemma perturb (hr : UnitFrac r) (hs : UnitFrac s) (hx : X^2 ≤ r*s) (p q : ℚ) :
    3/16*(r-s)^2-6*((p-1)^2+(q-1)^2) ≤ N r s X p q := by
  have pos := psd hr hs hx
  have h1 := pos 1 1
  have h2 := pos 1 (-1)
  have h3 := pos (p-1) (1-q)
  have h4 := pos (1/2+2*(p-1)) (1/2+2*(q-1))
  unfold N at *
  have hl : (r-s)^2 ≤ 4*(r+s-2*X) := by
    have H : r+s+2*X ≤ 4 := by linarith [hr.hi, hs.hi]
    linarith only [hx, mul_nonneg (show 0 ≤ r+s-2*X by linarith) (sub_nonneg.mpr H)]
  linarith only [hl, h3, h4, mul_nonneg (sub_nonneg.mpr hr.hi) (sq_nonneg (p-1)),
    mul_nonneg (sub_nonneg.mpr hs.hi) (sq_nonneg (q-1))]

/-- For two rectangles at one pivot, (17) relates X to their rates r and s and biases x and y,
while t and u are the reverse rates r′ and s′ of Section 5.1. -/
structure Pair (r s t u x y X : ℚ) : Prop where
  left : UnitFrac r
  right : UnitFrac s
  revL : UnitFrac t
  revR : UnitFrac u
  bx : x^2 ≤ 1
  byy : y^2 ≤ 1
  det : X^2 = r*s*((1-x^2)*(1-y^2))

/-- The charge Aᵢ in (17) combines both cross terms for the two nonneighbors when the
transferred path sum at i is squared. -/
abbrev Internal.RationalTransfer.charge (r s t u X : ℚ) := 2*μ*X*f r t*f s u

/-- Equation (18) bounds the charge by the adjusted rates with a saving for the two squared path
biases. -/
lemma Pair.bias (H : Pair r s t u x y X) :
    charge r s t u X ≤ μ*(R r t+R s u)*(1-Q x y/2) := by
  have h1 : 0 ≤ R r t := mul_nonneg H.left.lo (sq_nonneg _)
  have h2 : 0 ≤ R s u := mul_nonneg H.right.lo (sq_nonneg _)
  have h3 : 0 ≤ 1-Q x y/2 := by unfold Q; linarith [H.bx,H.byy]
  have h4 : (1-x^2)*(1-y^2) ≤ (1-Q x y/2)^2 := by
    unfold Q
    linarith only [sq_nonneg (x^2-y^2)]
  have h5 : 4*R r t*R s u ≤ (R r t+R s u)^2 := by
    linarith only [sq_nonneg (R r t-R s u)]
  have h6 := mul_le_mul h5 h4 (mul_nonneg (sub_nonneg.mpr H.bx) (sub_nonneg.mpr H.byy))
    (sq_nonneg _)
  apply le_of_sq_le_sq _ (mul_nonneg (mul_nonneg (by unfold μ; norm_num)
    (add_nonneg h1 h2)) h3)
  calc
    _ = μ^2*(4*R r t*R s u*((1-x^2)*(1-y^2))) := by
      unfold charge R
      simp only [mul_pow, H.det]
      ring
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left h6 (sq_nonneg μ)]

/-- This is the saving for unequal rates at one pivot in Section 5.1 after subtracting the cost
of perturbing each rate toward its reverse. -/
abbrev Internal.RationalTransfer.penalty (r s t u : ℚ) :=
  57/1600*(r-s)^2 - 6*(19/100)*θ^2*((r-t)^2+(s-u)^2)

/-- Combining the bias and perturbation bounds gives (23) with the saving for unequal rates
retained inside the transfer term Ψᵢ. -/
lemma Pair.reserve (H : Pair r s t u x y X) :
    charge r s t u X ≤ μ*(R r t+R s u-penalty r s t u)-h*(r+s)*Q x y/2 := by
  have hx : X^2 ≤ r*s := by
    rw [H.det]
    apply mul_le_of_le_one_right (mul_nonneg H.left.lo H.right.lo)
    exact (mul_le_of_le_one_left (sub_nonneg.mpr H.byy)
      (show 1-x^2 ≤ 1 by linarith [sq_nonneg x])).trans (by linarith [sq_nonneg y])
  have hp := perturb H.left H.right hx (f r t) (f s u)
  have hl := (H.left.adjust H.revL).1
  have hr := (H.right.adjust H.revR).1
  have hb := H.bias
  have hq : 0 ≤ Q x y := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hm := mul_le_mul_of_nonneg_right (add_le_add hl hr) hq
  unfold N at hp
  unfold charge R penalty h f μ θ at *
  linarith only [hp, hb, hm]

/-- With hit rates r and s and double-hit probability j = Jᵢ, the four hit and miss patterns of
Section 3.2 all have nonnegative probability. -/
structure Joint (r s j : ℚ) : Prop where
  both : 0 ≤ j
  onlyL : j ≤ r
  onlyR : j ≤ s
  neither : r+s ≤ 1+j

/-- The shared sign contributes Γᵢ in Section 3.2 by averaging the product of the two hit or
miss coefficients and multiplying by Ω. -/
abbrev Internal.RationalTransfer.corr (r s j x y : ℚ) :=
  (j*a^2-(r+s-2*j)*a*d+(1+j-r-s)*d^2)*U x y

variable {j : ℚ}

/-- The bounds on Ω in (13) let the hit calculation use opposite estimates when the two sign
coefficients agree or differ in sign. -/
lemma modulation (hx : x^2 ≤ 1) (hy : y^2 ≤ 1) :
    1-Q x y/2 ≤ U x y ∧ U x y ≤ 1-3*Q x y/8 ∧ 0 ≤ U x y ∧ U x y ≤ 1 := by
  unfold Q U
  have hp := mul_nonneg (sq_nonneg x) (sq_nonneg y)
  have hm := mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hy)
  have hn := mul_nonneg (sq_nonneg y) (sub_nonneg.mpr hx)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [sq_nonneg x, sq_nonneg y]

/-- Averaging the cases of two, one and zero hits in Section 4.2 gives the bound M₂ for a double
hit and M₀ for either remaining case. -/
lemma pattern (J : Joint r s j) (hx : x^2 ≤ 1) (hy : y^2 ≤ 1) :
    μ*(r+s)-h*(r+s)*Q x y/2 + corr r s j x y/2 + b^2*Q x y/8 ≤ j*F+(1-j)*M := by
  obtain ⟨hl,hu,_,h1⟩ := modulation hx hy
  have hq : 0 ≤ Q x y := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have e2 : 2*μ-h*Q x y+a^2*U x y/2+b^2*Q x y/8 ≤ F := by
    unfold F h μ θ a b
    linarith only [h1,hq]
  have e1 : μ-h*Q x y/2-a*d*U x y/2+b^2*Q x y/8 ≤ M := by
    unfold M h μ θ a d b
    linarith only [hl,hq]
  have e0 : d^2*U x y/2+b^2*Q x y/8 ≤ M := by
    unfold M d b
    linarith only [hu,hq]
  unfold corr
  linarith only [mul_le_mul_of_nonneg_left e2 J.both,
    mul_le_mul_of_nonneg_left e1 (show 0 ≤ r+s-2*j by linarith [J.onlyL,J.onlyR]),
    mul_le_mul_of_nonneg_left e0 (show 0 ≤ 1+j-r-s by linarith [J.neither])]

/-- One pivot contributes its charge less the chance of separating the opposite hole to the
three-hole sum in (20). -/
abbrev Internal.RationalTransfer.independent (r s t u X j x y : ℚ) :=
  charge r s t u X - (1-b^2*x*y-corr r s j x y)/2

/-- The term Ψᵢ in (23) collects the change in the two rates after squaring and the net saving
from their difference. -/
abbrev Internal.RationalTransfer.budget (r s t u : ℚ) := R r t+R s u-penalty r s t u-r-s

/-- The estimate at one pivot separates the transfer term and the hit contributions from the
bias terms that cancel or give a saving over the three pivots. -/
lemma Pair.localBound (H : Pair r s t u x y X) (J : Joint r s j) :
    independent r s t u X j x y ≤ μ*budget r s t u + j*F + (1-j)*M - 1/2 +
      b^2*(x*y/2-Q x y/8) := by
  unfold independent budget
  linarith only [H.reserve, pattern J H.bx H.byy]

/-- Keeping the double-hit contribution and allowing the worst mixed sign product on all other
draws bounds Γᵢ from below for the one-arc estimate. -/
lemma corr_lower (J : Joint r s j) (hx : x^2 ≤ 1) (hy : y^2 ≤ 1) :
    j*a^2*(1-Q x y/2)-(1-j)*a*d ≤ corr r s j x y := by
  obtain ⟨hl,_,h0,h1⟩ := modulation hx hy
  have hm : 0 ≤ r+s-2*j := by linarith [J.onlyL,J.onlyR]
  have hn : 0 ≤ 1+j-r-s := by linarith [J.neither]
  unfold corr a d
  linarith only [mul_le_mul_of_nonneg_left hl J.both, mul_le_mul_of_nonneg_left h1 hm,
    mul_nonneg hn h0, hn]

/-- Lemma 5 bounds the gap between the path biases x and y in terms of the probability 1 − j
that the sample fails to hit both rectangles. -/
def Spread (x y j : ℚ) := 4*|x-y| ≤ (1-j)*(2+3*|x-y|)

private lemma arc_poly {z δ : ℚ} (hd : 0 ≤ δ) (hz : 4*δ ≤ z*(2+3*δ)) :
    -(464/10000)*z + 858/10000*δ - 771/10000*δ^2 ≤ 0 := by
  have hs : 0 ≤ 4*(464/10000:ℚ) - (858/10000-771/10000*δ)*(2+3*δ) := by
    linarith only [sq_nonneg (4626*δ-1032)]
  apply nonpos_of_mul_nonpos_right _ (show 0 < 2+3*δ by linarith)
  linarith only [mul_nonneg hd hs,hz]

/-- Under the overlap bound of Lemma 5, the two hole credits cover the charge and the expected
backward arc cost in (19) for these rational parameters. -/
lemma Pair.oneArc (H : Pair r s t u x y X) (J : Joint r s j) (ho : Spread x y j) :
    charge r s t u X + lam*(P x*(1-P y)-corr r s j x y/4) ≤ P x+(1-P y) := by
  have e := corr_lower J H.bx H.byy
  have hu : R r t+R s u ≤ 2-(1-2*θ)*(1-j) := by
    have l := (H.left.adjust H.revL).2
    have m := (H.right.adjust H.revR).2
    unfold θ at *
    linarith only [l,m,J.neither]
  have hq : 0 ≤ 1-Q x y/2 := by unfold Q; linarith [H.bx,H.byy]
  have hc := H.bias.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hu (show 0 ≤ μ by unfold μ; norm_num)) hq)
  have hj : 0 ≤ 1-j := by linarith [J.onlyL,H.left.hi]
  have hδ := arc_poly (abs_nonneg (x-y)) ho
  rw [sq_abs] at hδ
  have hJ := mul_nonneg J.both (show 0 ≤ Q x y by unfold Q; positivity)
  unfold P lam b
  unfold μ θ at hc
  unfold a d at e
  unfold Q at hc e hJ
  linarith only [hc,e,hδ,hJ,hj,sq_nonneg (x+y),sq_nonneg (x-y),
    neg_le_abs (x-y),abs_nonneg (x-y)]

/-- This part of Ψᵢ comes from one ordered hole and combines the change in its rate after
squaring with its share of the perturbation cost. -/
abbrev Internal.RationalTransfer.damper (r t : ℚ) := R r t-r+6*(19/100)*θ^2*(r-t)^2

/-- Pairing both directions of a hole pays for both perturbations and saves at least 28/1000
times the squared difference of the two hit rates. -/
lemma reverse_cost (hr : UnitFrac r) (ht : UnitFrac t) :
    damper r t+damper t r ≤ -(28/1000)*(r-t)^2 := by
  unfold damper R f θ
  linarith only [mul_nonneg (show 0 ≤ 2-r-t by linarith [hr.hi,ht.hi])
    (sq_nonneg (r-t)), sq_nonneg (r-t)]

variable {v w i k : ℚ}

/-- Completing squares bounds the sum of the three transfer terms using Λ from Section 5.3,
which compares the rates at one pivot with those at the other two. -/
lemma budget_total (hr : UnitFrac r) (hs : UnitFrac s) (ht : UnitFrac t)
    (hu : UnitFrac u) (hv : UnitFrac v) (hw : UnitFrac w) :
    budget r s t u + budget v t w r + budget u w s v ≤
      117/10000*(1-(2*(r+s)-t-u-v-w)) := by
  have A := reverse_cost hr ht
  have B := reverse_cost hs hu
  have C := reverse_cost hv hw
  unfold budget penalty damper at *
  linarith only [A,B,C, sq_nonneg (r-s),sq_nonneg (v-w),
    sq_nonneg (560*(r-t)-234), sq_nonneg (560*(s-u)-234),
    sq_nonneg (7125*(t-v)-1170),sq_nonneg (7125*(u-w)-1170)]

/-- The sum and concentration bounds on the double-hit probabilities make the three-hole
residual (20) nonpositive for these rational parameters. -/
lemma independent_sum {z Y Z : ℚ}
    (A : Pair r s t u x (-z) X) (B : Pair v t w r y (-x) Y)
    (C : Pair u w s v z (-y) Z)
    (I : Joint r s i) (J : Joint v t j) (K : Joint u w k)
    (mass : i+j+k ≤ 1) (dominant : 1-i ≤ 11*(1-(i+j+k))) :
    independent r s t u X i x (-z) + independent v t w r Y j y (-x) +
      independent u w s v Z k z (-y) ≤ 0 := by
  have H := budget_total A.left A.right B.right C.left B.left C.right
  have HD : 5*i-3 ≤ 2*(r+s)-t-u-v-w := by
    linarith only [I.onlyL,I.onlyR,J.neither,K.neither,mass]
  have h1 := A.localBound I
  have h2 := B.localBound J
  have h3 := C.localBound K
  unfold F M a d μ b Q at h1 h2 h3
  linarith only [H,HD,h1,h2,h3,sq_nonneg (x+y+z),dominant,mass]

/-- With A the largest intersection mass, the lower bounds on sample masses give the two
estimates needed by independent_sum, including the factor 11 version of Lemma 7 used in Section
5.3. -/
lemma concentration {A B C G L O : ℚ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hAB : B ≤ A) (hAC : C ≤ A)
    (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k)
    (ei : i*G = A) (ej : j*L = B) (ek : k*O = C)
    (gi : A+B+C+(B+C) ≤ G) (gj : A+B+C ≤ L) (gk : A+B+C ≤ O)
    (zi : A = 0 → i = 0) (zj : B = 0 → j = 0) (zk : C = 0 → k = 0) :
    i+j+k ≤ 1 ∧ 1-i ≤ 11*(1-(i+j+k)) := by
  by_cases h : A = 0
  · rw [zi h,zj (by linarith),zk (by linarith)]
    norm_num
  have pos : 0 < A+B+C := by linarith [lt_of_le_of_ne hA (Ne.symm h)]
  have bc : (j+k)*(A+B+C) ≤ B+C := by
    linarith only [ej,ek,mul_le_mul_of_nonneg_left gj hj,mul_le_mul_of_nonneg_left gk hk]
  have rem : i*(B+C) ≤ (1-(i+j+k))*(A+B+C) := by
    linarith only [ei,bc,mul_le_mul_of_nonneg_left gi hi]
  have mass : i+j+k ≤ 1 := by
    apply le_of_mul_le_mul_right _ pos
    linarith only [rem,mul_nonneg hi (add_nonneg hB hC)]
  refine ⟨mass, ?_⟩
  apply le_of_mul_le_mul_right _ pos
  rcases le_total i (1/10) with h1 | h1
  · linarith only [bc,hAB,hAC,pos,mul_le_mul_of_nonneg_right h1 pos.le]
  · linarith only [bc,rem,mul_le_mul_of_nonneg_right h1 (add_nonneg hB hC)]

private lemma overlapAux {A B D g : ℚ} (hj : UnitFrac j) (hg : 0 < g)
    (_ha : 0 ≤ A) (hb : 0 ≤ B) (hd : 0 ≤ D) (hab : B ≤ A)
    (hm : j*g ≤ B) (hp : 4*A*B ≤ (1+j)^2*g^2) (hd2 : 4*A*B ≤ D^2) :
    (1+3*j)*2*(A-B) ≤ 2*(1-j)*(A+B+D) := by
  have k : (2*j)^2*A ≤ (1+j)^2*B := by
    rcases hb.eq_or_lt with e | e
    · have hj0 : j = 0 := by
        apply le_antisymm _ hj.lo
        apply le_of_mul_le_mul_right _ hg
        linarith
      rw [hj0,← e]
      norm_num
    apply le_of_mul_le_mul_right _ (mul_pos e (sq_pos_of_pos hg))
    have hsq := pow_le_pow_left₀ (mul_nonneg hj.lo hg.le) hm 2
    linarith only [mul_le_mul_of_nonneg_left hp (sq_nonneg (j*g)),
      mul_le_mul_of_nonneg_left hsq (mul_nonneg (sq_nonneg (1+j)) (sq_nonneg g))]
  have p : 2*(2*j*A-(1+j)*B) ≤ (1-j)*D := by
    apply le_of_sq_le_sq _ (mul_nonneg (sub_nonneg.mpr hj.hi) hd)
    linarith only [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr k),
      mul_le_mul_of_nonneg_left hd2 (sq_nonneg (1-j))]
  linarith only [p]

/-- For positive sample mass, the cross-product bounds of Lemma 5 imply Spread in either order
of the biases, with A, B and D standing for A×, B× and K. -/
lemma overlap {A B D g : ℚ} (hj : UnitFrac j) (hg : 0 < g)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hd : 0 ≤ D)
    (hm : j*g ≤ B) (hn : j*g ≤ A) (hp : 4*A*B ≤ (1+j)^2*g^2)
    (hd2 : 4*A*B ≤ D^2) (pos : 0 < A+B+D)
    (eq : (x-y)*(A+B+D) = 2*(A-B)) : Spread x y j := by
  unfold Spread
  have t : (1+3*j)*|x-y| ≤ 2*(1-j) := by
    apply le_of_mul_le_mul_right _ pos
    rw [mul_assoc, show |x-y| * (A+B+D) = |x-y| * |A+B+D| by rw [abs_of_pos pos]]
    rw [← abs_mul,eq]
    rcases le_total B A with h1 | h1
    · rw [abs_of_nonneg (by linarith : 0 ≤ 2*(A-B))]
      simpa only [mul_assoc] using overlapAux hj hg ha hb hd h1 hm hp hd2
    rw [abs_of_nonpos (by linarith : 2*(A-B) ≤ 0)]
    linarith only [overlapAux hj hg hb ha hd h1 hn (by linarith) (by linarith)]
  linarith only [t]

/-- Here and in Scalar, the bias xᵢⱼ in (9) is the normalized path imbalance (m−n)/(m+n), with n
denoting the reverse path mass ℓ and zero assigned when both masses vanish. Tuning.bias
denotes the coefficient b instead. -/
def bias (m n : ℚ) := (m-n)/(m+n)

/-- The harmonic mean wᵢⱼ in (9) gives the same path contribution at both ends of a hole and
vanishes if either direction has zero path mass. -/
def weight (m n : ℚ) := 2*m*n/(m+n)

/-- For nonnegative path masses, the bias bound and square identity of Section 3.1 accompany the
split of the endpoint cost in (15), including the case of two zero masses. -/
lemma path_id {m n : ℚ} (hm : 0 ≤ m) (hn : 0 ≤ n) :
    (bias m n)^2 ≤ 1 ∧
    (weight m n)^2 = m*n*(1-(bias m n)^2) ∧
    lam*((1-P (bias m n))*m+P (bias m n)*n) =
      (1-μ)*(m+n)/2 + 2*μ*weight m n := by
  rcases (add_nonneg hm hn).eq_or_lt with H | H
  · have em : m = 0 := by linarith
    have en : n = 0 := by linarith
    simp [em,en,bias,weight]
  unfold P bias weight lam μ b
  refine ⟨?_,?_,?_⟩
  · field_simp
    nlinarith
  · field_simp
    ring
  · field_simp
    ring

/-- Both choices of common sign give valid probabilities. -/
lemma legal {c : ℚ} (hx : x^2 ≤ 1) (hc : -a ≤ c) (hc' : c ≤ a) :
    UnitFrac (P x+c*(1-x^2/2)/2) := by
  have hp : 0 ≤ 1-x^2/2 := by linarith
  unfold P b
  unfold a at hc hc'
  constructor
  · linarith only [mul_le_mul_of_nonneg_right hc hp, sq_nonneg (441261*x+350000)]
  · linarith only [mul_le_mul_of_nonneg_right hc' hp, sq_nonneg (441261*x-350000)]
