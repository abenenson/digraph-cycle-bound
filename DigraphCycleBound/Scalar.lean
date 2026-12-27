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

/-! This file defines the three parameter rows of Appendix A.1 and proves the path, probability,
overlap and transfer inequalities used in Sections 3–5. Read ArcCertificate.lean next for the
one-arc estimate in Section 4.1. -/

namespace CycleBound.Internal

/-- The rows primary, comparison and plain select the slopes 173/246, 83/118 and 10000/14207 in
Appendix A.1, with transfer in the first two rows only. -/
inductive Scale | primary | comparison | plain

namespace Scale

variable (τ : Scale) (K : Type*) [Field K]

/-- The numerator p of the chosen slope t = p/q sets the scale of the hole term in Lemma 3. -/
def p : K := match τ with
  | .primary => 173
  | .comparison => 83
  | .plain => 10000

/-- The denominator q of the chosen slope t = p/q sets the scale of the backward-arc term in
Lemma 3. -/
def q : K := match τ with
  | .primary => 246
  | .comparison => 118
  | .plain => 14207

/-- The hit amplitude a in Section 3.2 sets how far the shared sign moves a vertex’s right
probability when the sample lies in its rectangle. -/
def a : K := match τ with
  | .primary => 74905/100000
  | .comparison => 74905/100000
  | .plain => 744/1000

/-- The miss amplitude d enters the choice in Section 3.2 as −d, so a miss moves the right
probability in the opposite direction to a hit. -/
def d : K := match τ with
  | .primary => 61757/100000
  | .comparison => 61757/100000
  | .plain => 6179/10000

/-- The transfer weight θ in Section 3.3 shifts path cost from the endpoint with the higher hit
rate to the other endpoint before squaring. -/
def theta : K := match τ with
  | .primary => 179/10000
  | .comparison => 179/10000
  | .plain => 0

/-- The reserve ρ in Section 5.1 gives the weight of the quadratic form estimate when it is
combined with the bias bound (18). -/
def rho : K := match τ with
  | .primary => 21/100
  | .comparison => 21/100
  | .plain => 0

/-- The margin parameter η in (22) scales the allowance Δᵢ for a pivot missing both other
vertices of a triple, whereas Placement.fee counts partners in Appendix C. -/
def fee : K := match τ with
  | .primary => 1/25000
  | .comparison => 1/5000
  | .plain => 0

/-- The reciprocal slope λ = q/p prices each backward arc relative to a crossing hole in the
outer cost Cᵢ of Section 2.2. -/
def lam := τ.q K / τ.p K
/-- The excess μ = λ − 1 determines the allowance μH for the weighted sum of outer costs in (5). -/
def mu := τ.lam K - 1
/-- The coefficient b = 2μ/λ, called bias in Tuning, converts the path bias x into the shift of
the center P(x) from one half in Section 3.2. -/
def biasSlope := 2 * τ.mu K / τ.lam K

variable {K} [LinearOrder K] [IsStrictOrderedRing K]

/-- Each row has 0 < μ < 1/2 and a nonnegative margin η, with λ positive so the definition of b
can be cleared of its denominator. -/
lemma positive : 0 < τ.mu K ∧ τ.mu K < 1/2 ∧ 0 < τ.lam K ∧ 0 ≤ τ.fee K := by
  cases τ <;> norm_num [mu,lam,q,p,fee]

/-- In every row the hit amplitude bounds the positive miss amplitude and leaves enough room for
both signs to give valid probabilities in Section 3.2. -/
lemma amplitudes : 0 < τ.d K ∧ τ.d K ≤ τ.a K ∧
    τ.biasSlope K ^ 2 < 2 * τ.a K * (1 - τ.a K) := by
  cases τ <;> norm_num [biasSlope,mu,lam,q,p,a,d]

/-- The identity λb = 2μ turns the bias term in the expected endpoint cost into the symmetric
path contribution in (15). -/
lemma slope : τ.lam K * τ.biasSlope K = 2 * τ.mu K := by
  unfold biasSlope
  exact mul_div_cancel₀ _ (τ.positive (K := K)).2.2.1.ne'

end Scale

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- A ratio in the closed unit interval. -/
structure UnitFrac (r : K) : Prop where
  lo : 0 ≤ r
  hi : r ≤ 1

variable {r s t u x y X : K}

variable (τ : Scale)

/-- The multiplier fᵢⱼ in Section 3.3 adjusts the path contribution at i using the forward and
reverse hit rates r and t, where t here denotes rⱼᵢ. -/
def factor (r t : K) := 1 - τ.theta K * (r-t)
/-- The adjusted rate Rᵢⱼ includes the square of the transfer multiplier and controls the
diagonal contribution of the hole ij in Section 3.3. -/
def R (r t : K) := r * factor τ r t ^ 2
/-- The center P(x) in Section 3.2 is the right probability of a nonneighbor with path bias x
after averaging over the fair sign. -/
def P (x : K) := (1 + τ.biasSlope K*x)/2
/-- The paper’s Ω = M(x)M(y) scales the mean product of the two hit or miss amplitudes to give
Γᵢ in Section 3.2. -/
def U (x y : K) := (1-x^2/2)*(1-y^2/2)
/-- The sum Q of the two squared path biases measures how much the modulation Ω can fall below
one in (13). -/
def Q (x y : K) := x^2+y^2

/-- The lower and upper estimates for Rᵢⱼ in (16) control the bias saving in Section 5.1 and the
diagonal cost in Section 3.3 respectively. -/
lemma UnitFrac.adjust (hr : UnitFrac r) (ht : UnitFrac t) :
    r*(1-τ.theta K)^2 ≤ R τ r t ∧ R τ r t ≤ r+2*τ.theta K*(1-r) := by
  have h0 : 0 ≤ 1-τ.theta K := by cases τ <;> norm_num [Scale.theta]
  have hf : 1-τ.theta K ≤ factor τ r t := by
    cases τ <;> simp only [factor,Scale.theta] <;> linarith [hr.hi,ht.lo]
  constructor
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hf 2) hr.lo
  have hu : factor τ r t ≤ 1+τ.theta K*(1-r) := by
    cases τ <;> simp only [factor,Scale.theta] <;> linarith [ht.hi]
  have hm := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (h0.trans hf) hu 2) hr.lo
  have hp := mul_nonneg (sq_nonneg (1-r))
    (show 0 ≤ 2-τ.theta K*r by cases τ <;> simp only [Scale.theta] <;> linarith [hr.hi])
  unfold R
  cases τ <;> simp only [Scale.theta] at hm hp ⊢ <;> linarith only [hm,hp]

/-- Evaluating the quadratic form N of Section 5.1 at the two transfer factors gives the gap
between the sum of adjusted rates and the scaled charge Aᵢ/μ, with p and q here denoting ℓ₁ and
ℓ₂. -/
def N (r s X p q : K) := r*p^2+s*q^2-2*X*p*q

/-- The bound X² ≤ rs makes N nonnegative for all arguments, including the degenerate cases
needed in the perturbation estimate. -/
lemma psd (hr : UnitFrac r) (hs : UnitFrac s) (hx : X^2 ≤ r*s) (p q : K) :
    0 ≤ N r s X p q := by
  have he := mul_le_mul_of_nonneg_right hx (sq_nonneg (p*q))
  unfold N
  have hl := le_of_sq_le_sq (a := 2*X*p*q) (b := r*p^2+s*q^2)
    (by linarith only [he, sq_nonneg (r*p^2-s*q^2)])
    (add_nonneg (mul_nonneg hr.lo (sq_nonneg _)) (mul_nonneg hs.lo (sq_nonneg _)))
  linarith only [hl]

/-- The estimate in Section 5.1 retains a saving from the difference between the two hit rates
at one pivot after accounting for how far the two transfer factors move from one. -/
lemma perturb (hr : UnitFrac r) (hs : UnitFrac s) (hx : X^2 ≤ r*s) (p q : K) :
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

/-- For two rectangles at one pivot, this records the identity for X² in (17) together with
bounds on the biases x and y, hit rates r and s and reverse rates t and u (r′ and s′ in Section
5.1). -/
structure Pair (r s t u x y X : K) : Prop where
  left : UnitFrac r
  right : UnitFrac s
  revL : UnitFrac t
  revR : UnitFrac u
  bx : x^2 ≤ 1
  byy : y^2 ≤ 1
  det : X^2 = r*s*((1-x^2)*(1-y^2))

/-- The marginal hit rates r and s and double-hit probability j (Jᵢ in Section 3.2) give
nonnegative probabilities for all four hit and miss outcomes. -/
structure Joint (r s j : K) : Prop where
  both : 0 ≤ j
  onlyL : j ≤ r
  onlyR : j ≤ s
  neither : r+s ≤ 1+j

variable {j : K}

/-- The bounds on Ω in (13) control the mean amplitude product for both matching and opposite
hit outcomes in Section 4. -/
lemma modulation (hx : x^2 ≤ 1) (hy : y^2 ≤ 1) :
    1-Q x y/2 ≤ U x y ∧ U x y ≤ 1-3*Q x y/8 ∧ 0 ≤ U x y ∧ U x y ≤ 1 := by
  unfold Q U
  have hp := mul_nonneg (sq_nonneg x) (sq_nonneg y)
  have hm := mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hy)
  have hn := mul_nonneg (sq_nonneg y) (sub_nonneg.mpr hx)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [sq_nonneg x, sq_nonneg y]

/-- Lemma 5 bounds the distance between the two path biases x and y in terms of the probability
1 − Jᵢ that the sample misses at least one rectangle, with j denoting Jᵢ. -/
def Spread (x y j : K) := 4*|x-y| ≤ (1-j)*(2+3*|x-y|)

private lemma overlapAux {A B D g : K} (hj : UnitFrac j) (hg : 0 < g)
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

/-- The algebraic step of Lemma 5 turns the bounds on the cross products A and B (A× and B× in
the paper) and D (the paper’s K) into the bias bound for the one-arc test. -/
lemma overlap {A B D g : K} (hj : UnitFrac j) (hg : 0 < g)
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

/-- As in Transfer, the path bias xᵢⱼ in (9) is (m−n)/(m+n) for forward and reverse middle
masses m and n (m and ℓ in the paper), with value zero when both vanish. Tuning.bias
denotes the coefficient b instead. -/
def bias (m n : K) := (m-n)/(m+n)

/-- The symmetric path weight wᵢⱼ in (9) is the harmonic mean of the two middle masses m and n
(m and ℓ in the paper), taken as zero when both vanish. -/
def weight (m n : K) := 2*m*n/(m+n)

/-- Equations (9), (10) and (15) bound the path bias, relate the squared path weight to both
middle masses and split the endpoint cost into the part counted at middle vertices and the part
subject to transfer. -/
lemma path_id {m n : K} (hm : 0 ≤ m) (hn : 0 ≤ n) :
    (bias m n)^2 ≤ 1 ∧
    (weight m n)^2 = m*n*(1-(bias m n)^2) ∧
    τ.lam K*((1-P τ (bias m n))*m+P τ (bias m n)*n) =
      (1-τ.mu K)*(m+n)/2 + 2*τ.mu K*weight m n := by
  rcases (add_nonneg hm hn).eq_or_lt with H | H
  · have em : m = 0 := by linarith
    have en : n = 0 := by linarith
    simp [em,en,bias,weight]
  unfold P bias weight
  refine ⟨?_,?_,?_⟩
  · field_simp
    nlinarith
  · field_simp
    ring
  · field_simp
    have e := τ.slope (K := K)
    unfold Scale.mu at *
    linarith only [congrArg (fun u : K ↦ u*(m-n)^2) e]

/-- Neither sign saturates a free probability. -/
lemma legal {c : K} (hx : x^2 ≤ 1) (hc : -τ.a K ≤ c) (hc' : c ≤ τ.a K) :
    0 < P τ x+c*(1-x^2/2)/2 ∧ P τ x+c*(1-x^2/2)/2 < 1 := by
  have hp : 0 ≤ 1-x^2/2 := by linarith
  obtain ⟨hd,ha,hs⟩ := τ.amplitudes (K := K)
  have h := hd.trans_le ha
  unfold P
  constructor
  · apply pos_of_mul_pos_right _ h.le
    linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc hp) h.le,
      sq_nonneg (τ.a K*x+τ.biasSlope K),hs]
  apply lt_of_mul_lt_mul_left _ h.le
  linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc' hp) h.le,
    sq_nonneg (τ.a K*x-τ.biasSlope K),hs]
