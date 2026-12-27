module

public import DigraphCycleBound.ArcCertificate

@[expose] public section

/-! Sections 4.2 and 5 bound the cost of a triple with no arcs. Here independent_sum proves the
strict margin (22) for that case by combining the three pivots’ double-hit probabilities and the
savings from transfer. Read Proof/PivotResiduals.lean next for the graph cases. -/

namespace CycleBound.Internal

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable (τ : Scale) {r s t u x y X j : K}

/-- Section 5.1 subtracts this term from the sum of the adjusted rates to reward a difference
between r and s while allowing for their differences from the reverse rates t and u, written r′
and s′. -/
def penalty (r s t u : K) :=
  3*τ.rho K/16*(r-s)^2 - 6*τ.rho K*τ.theta K^2*((r-t)^2+(s-u)^2)

/-- The coefficient h in (23) measures how much of the charge bound is saved through the squared
path biases Q. -/
def reserveRate (K : Type*) [Field K] := τ.mu K*(1-τ.rho K)*(1-τ.theta K)^2

/-- The charge estimate (23) sets aside the saving from Q and leaves the transfer term μΨᵢ to be
summed over the three pivots. -/
lemma Pair.reserve (H : Pair r s t u x y X) :
    charge τ r s t u X ≤ τ.mu K*(R τ r t+R τ s u-penalty τ r s t u)-
      reserveRate τ K*(r+s)*Q x y/2 := by
  have hb := H.bias τ
  by_cases plain : τ = .plain
  · subst τ
    simp only [reserveRate,penalty,R,factor,Scale.rho,Scale.theta] at hb ⊢
    linarith only [hb]
  have hx : X^2 ≤ r*s := by
    rw [H.det]
    apply mul_le_of_le_one_right (mul_nonneg H.left.lo H.right.lo)
    exact (mul_le_of_le_one_left (sub_nonneg.mpr H.byy)
      (show 1-x^2 ≤ 1 by linarith [sq_nonneg x])).trans (by linarith [sq_nonneg y])
  have hp := perturb H.left H.right hx (factor τ r t) (factor τ s u)
  have hl := (H.left.adjust τ H.revL).1
  have hr := (H.right.adjust τ H.revR).1
  have hq : 0 ≤ Q x y := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hm := mul_le_mul_of_nonneg_right (add_le_add hl hr) hq
  unfold N at hp
  unfold charge R penalty reserveRate factor at *
  cases τ <;> try contradiction
  all_goals
    simp only [Scale.rho,Scale.theta,Scale.mu,Scale.lam,Scale.q,Scale.p] at hb hp hm ⊢
    linarith only [hp,hb,hm]

/-- The constant M₂ in the table of Section 4.2 bounds the contribution from two hits in the
calculation of (24). -/
def full (K : Type*) [Field K] := 2*τ.mu K+τ.a K^2/2
/-- The double-miss constant M₀ of Section 4.2 also bounds the contribution from exactly one
hit. -/
def miss (K : Type*) [Field K] := τ.d K^2/2

/-- Averaging the three cases in the table of Section 4.2 gives weight j to M₂ and the remaining
weight to M₀, where j is the double-hit probability Jᵢ. -/
lemma pattern (J : Joint r s j) (hx : x^2 ≤ 1) (hy : y^2 ≤ 1) :
    τ.mu K*(r+s)-reserveRate τ K*(r+s)*Q x y/2 +
      corr τ r s j x y/2 + τ.biasSlope K^2*Q x y/8 ≤
        j*full τ K+(1-j)*miss τ K := by
  obtain ⟨hl,hu,_,h1⟩ := modulation hx hy
  have hq : 0 ≤ Q x y := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have e2 : 2*τ.mu K-reserveRate τ K*Q x y+τ.a K^2*U x y/2+
      τ.biasSlope K^2*Q x y/8 ≤ full τ K := by
    cases τ <;> simp only [full,reserveRate,Scale.mu,Scale.lam,Scale.p,Scale.q,
      Scale.a,Scale.biasSlope,Scale.theta,Scale.rho] <;> linarith only [h1,hq]
  have e1 : τ.mu K-reserveRate τ K*Q x y/2-τ.a K*τ.d K*U x y/2+
      τ.biasSlope K^2*Q x y/8 ≤ miss τ K := by
    cases τ <;> simp only [miss,reserveRate,Scale.mu,Scale.lam,Scale.p,Scale.q,
      Scale.a,Scale.d,Scale.biasSlope,Scale.theta,Scale.rho] <;> linarith only [hl,hq]
  have e0 : τ.d K^2*U x y/2+τ.biasSlope K^2*Q x y/8 ≤ miss τ K := by
    cases τ <;> simp only [miss,Scale.mu,Scale.lam,Scale.p,Scale.q,
      Scale.d,Scale.biasSlope] <;> linarith only [hu,hq]
  unfold corr
  linarith only [mul_le_mul_of_nonneg_left e2 J.both,
    mul_le_mul_of_nonneg_left e1 (show 0 ≤ r+s-2*j by linarith [J.onlyL,J.onlyR]),
    mul_le_mul_of_nonneg_left e0 (show 0 ≤ 1+j-r-s by linarith [J.neither])]

/-- One pivot contributes its charge Aᵢ less the probability of separating the opposite hole to
the cyclic sum (20) for a triple with no arcs. -/
def independent (r s t u X j x y : K) :=
  charge τ r s t u X - (1-τ.biasSlope K^2*x*y-corr τ r s j x y)/2

/-- The transfer term Ψᵢ of Section 5.1 measures the change from the original hit rates r and s
after adjusting the rates and subtracting the penalty. -/
def budget (r s t u : K) := R τ r t+R τ s u-penalty τ r s t u-r-s

/-- Combining (23) with the hit cases bounds one summand of (20) while retaining the bias terms
whose sum is nonpositive over the three pivots. -/
lemma Pair.localBound (H : Pair r s t u x y X) (J : Joint r s j) :
    independent τ r s t u X j x y ≤
      τ.mu K*budget τ r s t u + j*full τ K + (1-j)*miss τ K - 1/2 +
        τ.biasSlope K^2*(x*y/2-Q x y/8) := by
  unfold independent budget
  linarith only [H.reserve τ, pattern τ J H.bx H.byy]

/-- The part of Ψᵢ assigned to one ordered hole combines the change from r to Rᵢⱼ with the
allowance for the squared difference between r and its reverse rate t. -/
def damper (r t : K) := R τ r t-r+6*τ.rho K*τ.theta K^2*(r-t)^2

/-- Pairing the two directions of one hole leaves a saving of at least α = 0.03435 times the
squared difference of their hit rates in (25) for either row with transfer. -/
lemma reverse_cost (used : τ ≠ .plain) (hr : UnitFrac r) (ht : UnitFrac t) :
    damper τ r t+damper τ t r ≤ -(3435/100000)*(r-t)^2 := by
  unfold damper R factor
  cases τ <;> try contradiction
  all_goals
    simp only [Scale.theta,Scale.rho]
    linarith only [mul_nonneg (show 0 ≤ 2-r-t by linarith [hr.hi,ht.hi])
      (sq_nonneg (r-t)), sq_nonneg (r-t)]

variable {v w i k : K}

/-- Completing squares in (25) bounds the sum of the three Ψᵢ by 0.014 times (1 − Λ), using the
comparison coefficient from Appendix A.3. -/
lemma budget_total (used : τ ≠ .plain) (hr : UnitFrac r) (hs : UnitFrac s)
    (ht : UnitFrac t) (hu : UnitFrac u) (hv : UnitFrac v) (hw : UnitFrac w) :
    budget τ r s t u + budget τ v t w r + budget τ u w s v ≤
      14/1000*(1-(2*(r+s)-t-u-v-w)) := by
  have A := reverse_cost τ used hr ht
  have B := reverse_cost τ used hs hu
  have C := reverse_cost τ used hv hw
  unfold budget penalty damper at *
  cases τ <;> try contradiction
  all_goals
    simp only [Scale.rho] at A B C ⊢
    linarith only [A,B,C, sq_nonneg (r-s),sq_nonneg (v-w),
      sq_nonneg (687*(r-t)-280), sq_nonneg (687*(s-u)-280),
      sq_nonneg (45*(t-v)-8),sq_nonneg (45*(u-w)-8)]

/-- Recenter the four squares together to obtain the primary coefficient 1409/100000. -/
lemma budget_primary (used : τ ≠ .plain) (hr : UnitFrac r) (hs : UnitFrac s)
    (ht : UnitFrac t) (hu : UnitFrac u) (hv : UnitFrac v) (hw : UnitFrac w) :
    budget τ r s t u + budget τ v t w r + budget τ u w s v ≤
      1409/100000*(1-(2*(r+s)-t-u-v-w)) := by
  have A := reverse_cost τ used hr ht
  have B := reverse_cost τ used hs hu
  have C := reverse_cost τ used hv hw
  unfold budget penalty damper at *
  cases τ <;> try contradiction
  all_goals
    simp only [Scale.rho] at A B C ⊢
    linarith only [A,B,C, sq_nonneg (r-s),sq_nonneg (v-w),
      sq_nonneg (3435*(r-t)-1409), sq_nonneg (3435*(s-u)-1409),
      sq_nonneg (7875*(t-v)-1409),sq_nonneg (7875*(u-w)-1409)]

/-- For a triple with no arcs, (22) holds using just the sum bound on double hits in the plain
row and the additional estimate 1 − Jᵢ ≤ 11ε in the two rows with transfer. -/
lemma independent_sum {z Y Z : K}
    (A : Pair r s t u x (-z) X) (B : Pair v t w r y (-x) Y)
    (C : Pair u w s v z (-y) Z)
    (I : Joint r s i) (J : Joint v t j) (L : Joint u w k)
    (mass : i+j+k ≤ 1) (dominant : τ ≠ .plain → 1-i ≤ 11*(1-(i+j+k))) :
    independent τ r s t u X i x (-z) + independent τ v t w r Y j y (-x) +
      independent τ u w s v Z k z (-y) +
      request τ r s + request τ v t + request τ u w < 0 := by
  have h1 := A.localBound τ I
  have h2 := B.localBound τ J
  have h3 := C.localBound τ L
  have h4 := request_le τ I
  have h5 := request_le τ J
  have h6 := request_le τ L
  by_cases plain : τ = .plain
  · subst τ
    simp only [full,miss,Scale.a,Scale.d,Scale.biasSlope,Scale.mu,Scale.lam,
      Scale.q,Scale.p,Scale.fee,Q,budget,R,factor,penalty,Scale.rho,Scale.theta]
      at h1 h2 h3 h4 h5 h6
    linarith only [h1,h2,h3,h4,h5,h6,mass,sq_nonneg (x+y+z)]
  have HD : 5*i-3 ≤ 2*(r+s)-t-u-v-w := by
    linarith only [I.onlyL,I.onlyR,J.neither,L.neither,mass]
  have H := budget_total τ plain A.left A.right B.right C.left B.left C.right
  have H₁ := budget_primary τ plain A.left A.right B.right C.left B.left C.right
  specialize dominant plain
  cases τ <;> try contradiction
  all_goals
    simp only [full,miss,Scale.a,Scale.d,Scale.biasSlope,Scale.mu,Scale.lam,
      Scale.q,Scale.p,Scale.fee,Q] at h1 h2 h3 h4 h5 h6
  · linarith only [H₁,HD,h1,h2,h3,h4,h5,h6,sq_nonneg (x+y+z),dominant,mass]
  · linarith only [H,HD,h1,h2,h3,h4,h5,h6,sq_nonneg (x+y+z),dominant,mass]
