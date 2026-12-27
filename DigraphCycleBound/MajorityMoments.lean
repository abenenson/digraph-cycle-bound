module

public import DigraphCycleBound.MajorityCertificate
public import DigraphCycleBound.Proof.FlankRounding

@[expose] public section

/-! For the unit cuts of Proposition 12 in Appendix C, this file rounds the outer cost and the
gain from placing the pivot opposite the majority together. Read MajorityCut.lean next for the
cuts with numerators 109 and 53. -/

open Finset
open scoped Classical
noncomputable section
namespace CycleBound.Internal.Majority

variable (π : Plan) {V : Type*} (A : Finset V) (p : V → ℚ)

/-- For right-placement probability t, this is the conditional mean yⱼ of the side sign Yⱼ in
Appendix C, with right encoded by +1 and left by −1. -/
def sign (t : ℚ) := 2*t-1
/-- The conditional variance vⱼ of the side sign Yⱼ vanishes once the vertex has a definite
side. -/
def spread (t : ℚ) := 1-sign t^2
/-- For the pivot’s nonneighbors A = Zᵢ, this is the conditional mean m₀ of the right count
minus the left count, equal to the imbalance Y after rounding. -/
def total := ∑ j ∈ A, sign (p j)
/-- The sum vΣ of the individual variances is the conditional variance of the imbalance Y
because the side choices are independent given the sample and sign. -/
def noise := ∑ j ∈ A, spread (p j)

/-- Appendix C expresses the conditional fourth moment of Y using its mean u = m₀, its variance
v = vΣ and the two sums t = ∑ yⱼvⱼ and q = ∑ vⱼ². -/
def fourth (u v t q : ℚ) := 3*(v+u^2)^2-2*u^4-8*u*t+4*v-6*q

/-- The sum ∑ yⱼvⱼ enters the fourth moment of Y because each side sign has third centered
moment −2yⱼvⱼ. -/
def mixed := ∑ j ∈ A, sign (p j)*spread (p j)
/-- The sum ∑ vⱼ² accounts for the correction to the fourth moment of Y when the individual
fourth moments are combined with the products of variances. -/
def squares := ∑ j ∈ A, spread (p j)^2

/-- For s = s₀ nonneighbors, the lower bound on the expected majority gain combines the
shared-sign term with the polynomial estimate for 0.177 times the expected absolute imbalance,
omitting the polynomial when l = 0. -/
def reward (s σ l u v t q : ℚ) :=
  majorSlope π s*σ*u + 177/1000*((3*l^2*(v+u^2)-fourth u v t q)/(2*l^3))

/-- This evaluates the majority reward at the current right-placement probabilities p while
keeping the shared sign σ and the initial scale l = L_* fixed during rounding. -/
def potential (σ l : ℚ) :=
  reward π A.card σ l (total A p) (noise A p) (mixed A p) (squares A p)

/-- Separating vertex j from each moment sum lets us vary its placement probability while
holding all other contributions fixed. -/
lemma peel_sum (f : ℚ → ℚ) (j : V) (hj : j ∈ A) (b : ℚ) :
    (∑ k ∈ A, f (Function.update p j b k)) = (∑ k ∈ A.erase j, f (p k)) + f b := by
  rw [← sum_erase_add _ _ hj, Function.update_self]
  exact congrArg (· + f b) (sum_congr rfl fun k hk ↦ by
    rw [Function.update_of_ne (mem_erase.mp hk).1])

/-- After adding one vertex with right-placement probability b, the reward interpolates linearly
between the rewards for placing it left and right. -/
lemma linear_step (s σ l u v t q b : ℚ) :
    reward π s σ l (u+sign b) (v+spread b) (t+sign b*spread b) (q+spread b^2) =
      (1-b)*reward π s σ l (u+sign 0) (v+spread 0) (t+sign 0*spread 0) (q+spread 0^2) +
      b*reward π s σ l (u+sign 1) (v+spread 1) (t+sign 1*spread 1) (q+spread 1^2) := by
  unfold reward fourth spread sign
  ring

/-- The majority potential is affine in each free probability, so it can be subtracted from the
outer cost before rounding. -/
lemma potential_affine (σ l : ℚ) (j : V) (hj : j ∈ A) :
    potential π A p σ l = (1-p j)*potential π A (Function.update p j 0) σ l +
      p j*potential π A (Function.update p j 1) σ l := by
  have h (b : ℚ) : potential π A (Function.update p j b) σ l =
      reward π A.card σ l (total (A.erase j) p + sign b) (noise (A.erase j) p + spread b)
        (mixed (A.erase j) p + sign b*spread b) (squares (A.erase j) p + spread b^2) := by
    unfold potential total noise mixed squares
    rw [peel_sum A p sign j hj, peel_sum A p spread j hj,
      peel_sum A p (fun x ↦ sign x*spread x) j hj, peel_sum A p (fun x ↦ spread x^2) j hj]
  have e := h (p j)
  rw [Function.update_eq_self] at e
  rw [e,h,h,linear_step]

/-- Choosing L_* from the initial second moment and variance, or zero when ψvΣ vanishes, ensures
the potential covers both the shared-sign term and the variance credit ψvΣ. -/
lemma initial (hp : ∀ j, UnitFrac (p j)) (σ : ℚ) :
    ∃ l : ℚ, 0 ≤ l ∧ majorSlope π A.card*σ*total A p + majorWeight π A.card*noise A p ≤
      potential π A p σ l := by
  have bound (j : V) : |sign (p j)| ≤ 1 := by
    rw [abs_le]
    unfold sign
    constructor <;> linarith [(hp j).lo,(hp j).hi]
  have nn (j : V) : 0 ≤ spread (p j) := by
    unfold spread
    linarith only [sq_abs (sign (p j)),pow_le_pow_left₀ (abs_nonneg _) (bound j) 2]
  have hv : 0 ≤ noise A p := sum_nonneg fun j _ ↦ nn j
  have hv' : noise A p ≤ (A.card : ℚ) := by
    simp only [noise,spread,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one]
    exact sub_le_self _ (sum_nonneg fun _ _ ↦ sq_nonneg _)
  have ht : |mixed A p| ≤ noise A p := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul,abs_of_nonneg (nn j)]
    exact mul_le_of_le_one_left (nn j) (bound j)
  have hq : 0 ≤ squares A p := sum_nonneg fun _ _ ↦ sq_nonneg _
  by_cases hz : 0 < majorWeight π A.card * noise A p
  · have vp := pos_of_mul_pos_right hz (show 0 ≤ majorWeight π A.card from le_max_left _ _)
    have wp := pos_of_mul_pos_left hz hv
    have hw : 0 < noise A p + total A p^2 := by positivity
    have ht₀ : 0 < π.time := by cases π <;> norm_num [Plan.time]
    refine ⟨π.time*(noise A p + total A p^2)/noise A p, by positivity, ?_⟩
    unfold potential reward
    exact add_le_add le_rfl (poly_credit π (by positivity) vp hw (fourth_bound hv hv' ht hq) wp)
  exact ⟨0,le_rfl,by simp [potential,reward,le_of_not_gt hz]⟩

/-- Once every side is fixed, the potential is at most |Y|/2, the gain in separated incident
holes over the average for fair pivot placement. -/
lemma terminal (hb : ∀ j ∈ A, p j = 0 ∨ p j = 1) (σ l : ℚ)
    (hs : σ = 1 ∨ σ = -1) (hl : 0 ≤ l) :
    potential π A p σ l ≤ |total A p|/2 := by
  have zz (j) (hj : j ∈ A) : spread (p j) = 0 := by
    rcases hb j hj with h | h <;> norm_num [spread,sign,h]
  have nv : noise A p = 0 := sum_eq_zero zz
  have mt : mixed A p = 0 := sum_eq_zero fun j hj ↦ by rw [zz j hj,mul_zero]
  have sq : squares A p = 0 := sum_eq_zero fun j hj ↦ by simp [zz j hj]
  have f : fourth (total A p) 0 0 0 = total A p^4 := by unfold fourth; ring
  rw [potential,nv,mt,sq,reward,f,zero_add]
  have e : (3*l^2*total A p^2-total A p^4)/(2*l^3) ≤ |total A p| := by
    rcases hl.eq_or_lt with rfl | h
    · simp
    rw [div_le_iff₀ (by positivity),mul_comm |total A p|]
    exact endpoint (total A p) l hl
  by_cases ha : A = ∅
  · simp [ha,total]
  obtain ⟨_,_,_,_,hn,hu⟩ := weights π (s := A.card) (by
    exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr ha))
  have b : σ*total A p ≤ |total A p| := by
    rcases hs with rfl | rfl
    · simpa using le_abs_self (total A p)
    simpa using neg_le_abs (total A p)
  linarith only [e,mul_le_mul_of_nonneg_right hu (abs_nonneg (total A p)),
    mul_le_mul_of_nonneg_left b hn]

/-- In Proposition 12, rounding the outer cost minus the potential fixes one placement of A that
preserves both the shared-sign and variance credits through the gain |Y|/2 and leaves
probabilities outside A unchanged. -/
theorem realize (F : (V → ℚ) → ℚ)
    (aff : ∀ j ∈ A, ∀ q, F q = (1-q j)*F (Function.update q j 0) +
      q j*F (Function.update q j 1))
    (hp : ∀ j, UnitFrac (p j)) (σ : ℚ) (hs : σ = 1 ∨ σ = -1) :
    ∃ q, (∀ j ∈ A, q j = 0 ∨ q j = 1) ∧ (∀ j ∉ A, q j = p j) ∧
      F q - |total A q|/2 ≤
        F p - (majorSlope π A.card*σ*total A p + majorWeight π A.card*noise A p) := by
  obtain ⟨l,hl,h⟩ := initial π A p hp σ
  let G := fun q ↦ F q - potential π A q σ l
  have a (j) (hj : j ∈ A) (q : V → ℚ) :
      G q = (1-q j)*G (Function.update q j 0) + q j*G (Function.update q j 1) := by
    unfold G
    rw [aff j hj q,potential_affine π A q σ l j hj]
    ring
  obtain ⟨q,le,hb,hf,_⟩ := Graph.round_affine A G a p hp
  exact ⟨q,hb,hf,(sub_le_sub_left (terminal π A q hb σ l hs hl) _).trans
    (le.trans (sub_le_sub_left h _))⟩
