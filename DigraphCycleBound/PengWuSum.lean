module

public import DigraphCycleBound.PengWu
public import DigraphCycleBound.Proof.VariableCost
import Mathlib.Data.Rat.BigOperators

@[expose] public section

/-! The pivot sum (31) of Appendix F.1 is due to Peng and Wu. This file proves it independently,
by rounding one pair of outer blocks at each pivot.
Appendix F.2 keeps the sample, sign and amplitudes of Proposition 4 but sets the arc
price to λ₀ and the bias coefficient to b = 2μ₀/λ₀. Read PengWu.lean next for the cut and
feedback deductions. -/

open Finset CycleBound.Internal
open scoped Classical
noncomputable section
namespace CycleBound.Graph.PengWu
namespace Plain

/-- The coefficient b of Section 3.2 scales the path bias x in the rightward probability, here
at the slope c₀ of Appendix F. -/
def b := 2*mu/lam
/-- For a nonneighbor with path bias x, P(x) is its probability of going right after averaging
over the shared sign. -/
def prob (x : ℝ) := (1+b*x)/2

/-- Bracketing √22 puts μ₀ between 0.345 and 0.346 for the numerical bounds in Appendix F.2. -/
lemma range_mu : 345/1000 < mu ∧ mu < 346/1000 := by
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 22)
  have l : 469/100 < Real.sqrt 22 := by
    rw [← sq_lt_sq₀ (by norm_num) (Real.sqrt_nonneg _),sq]
    norm_num
  have u : Real.sqrt 22 < 4692/1000 := by
    rw [← sq_lt_sq₀ (Real.sqrt_nonneg _) (by norm_num),sq]
    norm_num
  unfold mu
  constructor <;> linarith only [l,u]

/-- The positive parameters μ₀ and λ₀ give a positive coefficient b below 0.515, as needed to
bound the sign shifts and the one-arc cost. -/
lemma signs : 0 < mu ∧ 0 < lam ∧ 0 < b ∧ b < 515/1000 := by
  have m : 0 < mu := by linarith only [range_mu.1]
  have l : 0 < lam := by unfold lam; positivity
  refine ⟨m,l,div_pos (by positivity) l,(div_lt_iff₀ l).mpr ?_⟩
  unfold lam
  linarith only [range_mu.2]

/-- The relation λ₀b = 2μ₀ keeps the endpoint charge in (15) affine in μ₀ when the arc price
changes. -/
lemma slope_id : lam*b = 2*mu := mul_div_cancel₀ _ signs.2.1.ne'

/-- The bound on b² controls the quadratic terms in the probability and triple estimates of
Appendix F.2. -/
lemma small : b^2 ≤ (515/1000:ℝ)^2 :=
  pow_le_pow_left₀ signs.2.2.1.le signs.2.2.2.le 2

variable {x y r s t u X j : ℝ}

/-- For any path bias in [−1,1], even a signed amplitude as large as 0.744 in absolute value
keeps the conditional rightward probability in [0,1]. -/
lemma legal (hx : x^2 ≤ 1) (c : ℝ) (lo : -744/1000 ≤ c) (hi : c ≤ 744/1000) :
    Internal.UnitFrac (prob x+c*(1-x^2/2)/2) := by
  have h : 0 ≤ 1-x^2/2 := by linarith only [hx]
  unfold prob
  constructor
  · linarith only [mul_le_mul_of_nonneg_right lo h,sq_nonneg (744/1000*x+b),small]
  linarith only [mul_le_mul_of_nonneg_right hi h,sq_nonneg (744/1000*x-b),small]

/-- The curvature is affine in the joint hit rate. Both endpoints
leave room to absorb the linear bias term without a spread hypothesis. -/
lemma curvature (hj : 0 ≤ j) (hu : j ≤ 1) :
    127/1000 ≤ mu*(1+j)/2-lam*(j*(744/1000)^2+b^2)/8 := by
  have w := mul_le_mul_of_nonneg_left small signs.2.1.le
  unfold lam at *
  have l : 127/1000 ≤ mu/2-(1+mu)*b^2/8 := by linarith only [w,range_mu.1]
  have h : 127/1000 ≤ mu-(1+mu)*((744/1000)^2+b^2)/8 := by
    linarith only [w,range_mu.1]
  linarith only [mul_le_mul_of_nonneg_left l (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_left h hj]

/-- For every double-hit probability j = Jᵢ, the quadratic term absorbs the linear bias
difference and leaves the one-arc upper bound strictly negative. -/
lemma arc_slack (hj : 0 ≤ j) (hu : j ≤ 1) (x y : ℝ) :
    mu*(1+j)*(1-Q x y/2) +
      lam*(prob x*(1-prob y) -
        (j*(744/1000)^2*(1-Q x y/2)-(1-j)*(744/1000)*(6179/10000))/4) <
      prob x+(1-prob y) := by
  have k₀ : (9*mu-3-lam*(744/1000)^2)/4 < -157/1000 := by
    unfold lam
    linarith only [range_mu.2]
  have k₁ : 0 ≤ mu-lam*((744/1000)^2+(744/1000)*(6179/10000))/4 := by
    unfold lam
    linarith only [range_mu.1]
  have k₂ : 0 ≤ (2-lam)*b/4 ∧ (2-lam)*b/4 ≤ 85/1000 := by
    have h : 0 ≤ 2-lam := by unfold lam; linarith only [range_mu.2]
    refine ⟨div_nonneg (mul_nonneg h signs.2.2.1.le) (by norm_num),?_⟩
    have e := mul_le_mul_of_nonneg_left signs.2.2.2.le h
    unfold lam at *
    linarith only [e,range_mu.1]
  have d : (2-lam)*b/4*(y-x) ≤ 85/1000*|x-y| :=
    (mul_le_mul_of_nonneg_left (show y-x ≤ |x-y| by linarith only [neg_le_abs (x-y)])
      k₂.1).trans (mul_le_mul_of_nonneg_right k₂.2 (abs_nonneg _))
  have gain : 85/1000*|x-y| - 127/1000*Q x y < 29/1000 := by
    have sq := sq_nonneg (127*|x-y|-85)
    rw [sub_sq,mul_pow,sq_abs] at sq
    unfold Q
    linarith only [sq,sq_nonneg (x+y)]
  unfold prob
  linarith only [show lam = 1+mu from rfl,k₀,mul_nonneg k₁ (sub_nonneg.mpr hu),d,gain,
    mul_le_mul_of_nonneg_right (curvature hj hu) (show 0 ≤ Q x y by unfold Q; positivity),
    mul_nonneg (mul_nonneg signs.2.1.le (sq_nonneg b)) (sq_nonneg (x+y)),
    show Q x y = x^2+y^2 from rfl,
    congrArg (fun z ↦ lam*b^2*z) (show Q x y = x^2+y^2 from rfl)]

/-- With transfer off, (18) bounds the cross term Aᵢ by the two hit rates and the squared biases
for both triple estimates. -/
lemma charge_le (H : Internal.Pair r s t u x y X) :
    2*mu*X ≤ mu*(r+s)*(1-Q x y/2) := by
  have h := H.bias .plain
  simp only [Internal.charge,Internal.R,Internal.factor,Scale.theta,Scale.mu,Scale.lam,Scale.q,Scale.p] at h
  linarith only [mul_le_mul_of_nonneg_left h signs.1.le]

/-- The charge bound and the lower bound on Γᵢ make the one-arc residual (19) strictly negative
at c₀. -/
lemma one_arc (H : Internal.Pair r s t u x y X) (J : Internal.Joint r s j) :
    2*mu*X + lam*(prob x*(1-prob y)-corr .plain r s j x y/4) <
      prob x+(1-prob y) := by
  have h := Internal.corr_lower .plain J H.bx H.byy
  simp only [Scale.a,Scale.d] at h
  have q : 0 ≤ 1-Q x y/2 := by unfold Q; linarith only [H.bx,H.byy]
  have e := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left J.neither signs.1.le) q
  linarith only [arc_slack J.both (J.onlyL.trans H.left.hi) x y,charge_le H,e,
    mul_le_mul_of_nonneg_left h signs.2.1.le]

/-- The mixed hit pattern has enough constant slack to pay for the whole
bias product here. This allows the three rows to be added directly. -/
lemma no_arc (H : Internal.Pair r s t u x y X) (J : Internal.Joint r s j) :
    2*mu*X - (1-b^2*x*y-corr .plain r s j x y)/2 ≤
      j*(2*mu+(744/1000)^2/2)+(1-j)*(6179/10000)^2/2-1/2 := by
  obtain ⟨hl,hu,_,h1⟩ := Internal.modulation H.bx H.byy
  have q : 0 ≤ Q x y := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have q' : Q x y ≤ 2 := by unfold Q; linarith only [H.bx,H.byy]
  have a := mul_le_mul_of_nonneg_right range_mu.1.le q
  have v := mul_le_mul_of_nonneg_right small q
  have e₂ : 2*mu*(1-Q x y/2)+(744/1000)^2*U x y/2+b^2*Q x y/4 ≤
      2*mu+(744/1000)^2/2 := by linarith only [h1,a,v,q]
  have e₁ : mu*(1-Q x y/2)-(744/1000)*(6179/10000)*U x y/2+b^2*Q x y/4 ≤
      (6179/10000)^2/2 := by linarith only [hl,a,v,q',range_mu.2]
  have e₀ : (6179/10000)^2*U x y/2+b^2*Q x y/4 ≤ (6179/10000)^2/2 := by
    linarith only [hu,v,q]
  have w : 2*x*y ≤ Q x y := by unfold Q; linarith only [sq_nonneg (x-y)]
  simp only [corr,Scale.a,Scale.d]
  linarith only [charge_le H,mul_le_mul_of_nonneg_left w (sq_nonneg b),
    mul_le_mul_of_nonneg_left e₂ J.both,
    mul_le_mul_of_nonneg_left e₁ (show 0 ≤ r+s-2*j by linarith only [J.onlyL,J.onlyR]),
    mul_le_mul_of_nonneg_left e₀ (show 0 ≤ 1+j-r-s by linarith only [J.neither])]

/-- If the sum m of the three double-hit probabilities is at most one, the three pivot bounds
together fall below the 3/2 subtracted in (20). -/
lemma triple_budget {m : ℝ} (hm : m ≤ 1) :
    m*(2*mu+(744/1000)^2/2)+(3-m)*(6179/10000)^2/2 < 3/2 := by
  have h : 0 ≤ 2*mu+(744/1000)^2/2-(6179/10000)^2/2 := by linarith only [range_mu.1]
  linarith only [mul_nonneg (sub_nonneg.mpr hm) h,range_mu.2]

variable {V : Type*} (D : Graph V) (S : Finset V) (z : V → ℝ) (i j k : V)

/-- Before the sign shift, j goes right with probability P(xᵢⱼ) for a nonneighbor, zero for an
in-neighbor, one for an out-neighbor and 1/2 for the pivot itself. -/
def center := if D.gap i j then prob (D.pathBias S z i j)
  else if D.edge i j then 1 else if D.edge j i then 0 else 1/2

/-- In (14), placing j right and k left costs λ₀ for an arc j → k, earns one for a hole and
contributes zero otherwise, before multiplying by the pair price. -/
def coeff := (if D.edge j k then lam else 0) - (if D.gap j k then (1:ℝ) else 0)

/-- This is the expected cost of placing j right and k left before weighting by zⱼzₖ, using (11)
for two distinct nonneighbors of i. -/
def expected := coeff D j k *
  (center D S z i j*(1-center D S z i k) -
   D.pivotCov S z .plain (D.flankJoint S z) i j k/4)

/-- For a hole ij, this is the part of the endpoint charge (15) at i due to paths through k in
either direction, before weighting by the vertex masses. -/
def bill := if D.gap i j then
    (if D.edge i k ∧ D.edge k j then lam*(1-prob (D.pathBias S z i j)) else 0) +
    (if D.edge j k ∧ D.edge k i then lam*prob (D.pathBias S z i j) else 0)
  else 0

/-- The factor μ₀/0.4207 converts the square terms of Proposition 4 to the multiplier used in
Appendix F.2. -/
def ratio := mu / Scale.plain.mu ℝ

/-- This ordered contribution to the residual in (21) removes the path and pivot terms from the
expected cost and adds the rescaled off-diagonal term of the square. -/
def entry :=
  expected D S z i j k + D.middleEntry i j k ℝ - bill D S z i j k +
    ratio*Internal.offDiag (D.squareEntry S z .plain) i j k + D.incidentEntry i j k ℝ

/-- The nonnegative rescaling factor preserves the upper bound on the diagonal of the square. -/
lemma ratio_pos : 0 ≤ ratio :=
  div_nonneg signs.1.le (Scale.plain.positive (K := ℝ)).1.le

/-- Rescaling replaces the multiplier of Proposition 4 by μ₀ in the diagonal, square loss and
cross terms. -/
lemma ratio_id : ratio*Scale.plain.mu ℝ = mu :=
  div_mul_cancel₀ _ (Scale.plain.positive (K := ℝ)).1.ne'

/-- The endpoint charge is affine in μ since λ b = 2μ.
At zero it counts half a path in each direction. -/
lemma bill_affine :
    bill D S z i j k = ratio*D.endpointBill S z .plain i j k +
      ((1-ratio)/2)*(D.middleEntry k i j ℝ + D.middleEntry k j i ℝ) := by
  have h := congrArg (fun v ↦ v*D.pathBias S z i j) slope_id
  unfold lam at h
  have rev : D.gap j i ↔ D.gap i j := ⟨D.flip,D.flip⟩
  by_cases g : D.gap i j
  · simp only [bill,endpointBill,middleEntry,rev,g,true_and,ite_true,prob,ratio,
      Internal.P,Scale.biasSlope,Scale.mu,Scale.lam,Scale.q,Scale.p,lam]
    split_ifs <;> norm_num <;> linarith only [h]
  simp [bill,endpointBill,middleEntry,rev,g]

/-- A common multiplier can be taken outside the weighted sum over ordered triples when
rescaling the endpoint and square terms. -/
lemma scale_cube (a : ℝ) (f : V → V → V → ℝ) :
    cube S z (fun i j k ↦ a*f i j k) = a*cube S z f := by
  simp only [cube,mul_sum]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

/-- Summing the affine endpoint charges over triples turns the two half-path counts into one sum
over middle vertices, as in Section 3.3. -/
lemma bills :
    cube S z (bill D S z) = ratio*cube S z (D.endpointBill S z .plain) +
      (1-ratio)*cube S z (fun i j k ↦ D.middleEntry i j k ℝ) := by
  let f := fun i j k ↦ D.middleEntry i j k ℝ
  have h : cube S z (fun i j k ↦ f k i j) = cube S z f :=
    (cube_rot S z (fun i j k ↦ f k i j)).symm
  have g : cube S z (fun i j k ↦ f k j i) = cube S z f := by
    rw [← cube_rot S z (fun i j k ↦ f k j i),cube_swap]
  rw [show bill D S z = _ from funext fun i ↦ funext fun j ↦ funext fun k ↦ bill_affine D S z i j k]
  simp only [cube_add,scale_cube]
  unfold f at h g
  rw [h,g]
  ring

/-- Equation (21) at μ₀ splits the weighted expected outer cost into the diagonal contribution,
the loss from completing the square and the triple residuals, including pivots with gᵢ = 0. -/
lemma identity_at_mu (hz : ∀ i ∈ S, 0 ≤ z i) :
    (∑ i ∈ S, z i*D.outerMean S z i (expected D S z)) =
      ratio*D.diagonalTotal S z .plain - mu*D.squareLoss S z .plain +
        cube S z (six (entry D S z))/6 := by
  rw [D.mean_total,cube_six]
  unfold entry
  simp only [cube_add,cube_sub,scale_cube,cube_off,bills,D.paths_total,
    D.bill_total S z .plain hz,D.square_total S z .plain hz,diagonalTotal]
  rw [← ratio_id]
  ring

/-- When neither j nor k forms a hole with i, the two orders of the pair together contribute
zero to the residual at i. -/
lemma fixed (hj : ¬D.gap i j) (hk : ¬D.gap i k) :
    bothOrders (entry D S z) i j k = 0 := by
  have h₁ : ¬D.gap j i := fun e ↦ hj (D.flip e)
  have h₂ : ¬D.gap k i := fun e ↦ hk (D.flip e)
  have h₃ : D.gap j k ↔ D.gap k j := ⟨D.flip,D.flip⟩
  have dirs (x : V) (hx : ¬D.gap i x) : i = x ∨ D.edge i x ∨ D.edge x i := by
    unfold gap at hx
    tauto
  unfold bothOrders entry Internal.offDiag expected
  rcases dirs j hj with rfl | h | h
  · rcases dirs k hk with rfl | g | g
    · simp [coeff,middleEntry,bill,incidentEntry]
    all_goals simp [coeff,center,middleEntry,bill,squareEntry,
      weightedPart,incidentEntry, *,D.asymm g,pivotCov]
  all_goals
    have rh := D.asymm h
    rcases dirs k hk with rfl | g | g
    · simp [coeff,center,middleEntry,bill,squareEntry,
        weightedPart,incidentEntry, *,pivotCov]
    all_goals
      have rg := D.asymm g
      try have ban := D.triangle g h
      try have ban := D.triangle h g
      simp [coeff,center,middleEntry,bill,squareEntry,
        weightedPart,incidentEntry, *,pivotCov]

/-- When ij is the only hole and k is adjacent to both ends, the two orders cancel at i after
accounting for any path through k. -/
lemma mixed (hj : D.gap i j) (hk : ¬D.gap i k) (he : ¬D.gap j k) :
    bothOrders (entry D S z) i j k = 0 := by
  have hk' : ¬D.gap k j := fun u ↦ he (D.flip u)
  have ne : i ≠ k := by rintro rfl; exact he (D.flip hj)
  have hc : D.edge i k ∨ D.edge k i := by unfold gap at hk; tauto
  rcases hc with e | e <;>
    simp [bothOrders,entry,Internal.offDiag,expected,coeff,center,pivotCov,bill,middleEntry,
      weightedPart,squareEntry,incidentEntry, *,D.asymm e,hj.1,hj.2.1,hj.2.2]

/-- For distinct nonneighbors j and k of i, combining both orders leaves their expected pair
cost and the cross term Aᵢ of (17). -/
lemma free (g : D.gap i j) (h : D.gap i k) (ne : j ≠ k) :
    bothOrders (entry D S z) i j k =
      expected D S z i j k + expected D S z i k j + 2*mu*D.harmonicCross S z i j k := by
  have a := congrArg (ratio * ·) (D.square_pair S z .plain i j k g h)
  simp only [Internal.charge,Internal.factor,Scale.theta] at a
  simp only [bothOrders,entry,Internal.offDiag,middleEntry,bill,incidentEntry,g,h,g.1,h.1,
    g.2.1,g.2.2,h.2.1,h.2.2,ne,ne.symm,ite_true,ite_false,false_and,and_false]
  rw [← ratio_id]
  linarith only [a]

variable (hz : ∀ x ∈ S, 0 ≤ z x)
include hz

/-- When j → k is the only arc, the two endpoint pivots supply the hole credits that make the
total residual in (19) nonpositive. -/
lemma arc (g : D.gap i j) (h : D.gap i k) (e : D.edge j k) :
    six (entry D S z) i j k ≤ 0 := by
  have ne : j ≠ k := by rintro rfl; exact D.loop j e
  have h₁ : bothOrders (entry D S z) j k i = -prob (D.pathBias S z i j) := by
    simp [bothOrders,entry,Internal.offDiag,expected,coeff,center,pivotCov,middleEntry,bill,
      incidentEntry,squareEntry,weightedPart,h,D.flip g,D.flip h,g.1.symm,ne,e,
      D.asymm e,D.ng e,g.2.1,g.2.2,h.2.1,h.2.2,D.pathBias_rev S z i j,prob]
    ring
  have h₂ : bothOrders (entry D S z) k i j = -(1-prob (D.pathBias S z i k)) := by
    simp [bothOrders,entry,Internal.offDiag,expected,coeff,center,pivotCov,middleEntry,bill,
      incidentEntry,squareEntry,weightedPart,g,D.flip g,D.flip h,h.1.symm,ne.symm,e,
      D.asymm e,D.gn' e,g.2.1,g.2.2,h.2.1,h.2.2,D.pathBias_rev S z i k,prob]
    ring
  rw [six,h₁,h₂,free D S z i j k g h ne]
  simp only [expected,coeff,center,e,D.asymm e,D.ng e,D.gn' e,ite_true,ite_false,
    pivotCov,g,h,and_self,sub_zero,zero_mul]
  linarith only [one_arc (D.pivotPair S z i j k hz) (D.flankJoint_law S z i j k hz)]

/-- On a triple with no arcs, the contribution at i to (20) is bounded using just its double-hit
probability Jᵢ. -/
lemma independent_row (g : D.gap i j) (h : D.gap i k) (l : D.gap j k) :
    bothOrders (entry D S z) i j k ≤
      D.flankJoint S z i j k*(2*mu+(744/1000)^2/2) +
        (1-D.flankJoint S z i j k)*(6179/10000)^2/2-1/2 := by
  rw [free D S z i j k g h l.1]
  simp only [expected,coeff,l,D.flip l,l.2.1,l.2.2,center,g,h,ite_true,ite_false,
    D.pivotCov_rev S z .plain _ i j k (D.flankJoint_swap S z i j k)]
  simp only [pivotCov,g,h,and_self,ite_true,prob]
  linarith only [no_arc (D.pivotPair S z i j k hz) (D.flankJoint_law S z i j k hz)]

/-- When i misses both j and k, the residual is nonpositive whether j and k coincide, span one
arc or form a hole. -/
lemma two (g : D.gap i j) (h : D.gap i k) :
    six (entry D S z) i j k ≤ 0 := by
  by_cases ne : j = k
  · subst k
    simp [six,bothOrders,entry,Internal.offDiag,expected,coeff,center,pivotCov,bill,middleEntry,
      incidentEntry,squareEntry,weightedPart,g,D.flip g,g.1,g.1.symm,g.2.1,g.2.2]
    linarith
  by_cases e : D.edge j k
  · exact arc D S z i j k hz g h e
  by_cases f : D.edge k j
  · rw [← six_swap]
    exact arc D S z i k j hz h g f
  have l : D.gap j k := ⟨ne,e,f⟩
  have m := (D.flank_concentration S z i j k hz).1
  unfold six
  linarith only [triple_budget m,independent_row D S z i j k hz g h l,
    independent_row D S z j k i hz l (D.flip g) (D.flip h),
    independent_row D S z k i j hz (D.flip h) (D.flip l) g]

/-- Given a hole ij, a second hole lets us pivot at their common end, while a single hole gives
zero residual at all three pivots. -/
lemma gap_row (g : D.gap i j) : six (entry D S z) i j k ≤ 0 := by
  by_cases h : D.gap i k
  · exact two D S z i j k hz g h
  by_cases e : D.gap j k
  · rw [← six_rot]
    exact two D S z j k i hz e (D.flip g)
  have flip : bothOrders (entry D S z) j k i = bothOrders (entry D S z) j i k := add_comm _ _
  rw [six,mixed D S z i j k g h e,flip,mixed D S z j i k (D.flip g) e h,
    fixed D S z k i j (fun u ↦ h (D.flip u)) (fun u ↦ e (D.flip u))]
  norm_num

/-- After summing over all six orders, every triple has nonpositive residual in (21), including
triples with repeated vertices. -/
lemma local_bound : six (entry D S z) i j k ≤ 0 := by
  by_cases g : D.gap i j
  · exact gap_row D S z i j k hz g
  by_cases h : D.gap i k
  · rw [← six_swap]
    exact gap_row D S z i k j hz h
  by_cases e : D.gap j k
  · rw [← six_rot]
    exact gap_row D S z j k i hz e
  rw [six,fixed D S z i j k g h,fixed D S z j k i e (fun u ↦ g (D.flip u)),
    fixed D S z k i j (fun u ↦ h (D.flip u)) (fun u ↦ e (D.flip u))]
  norm_num

/-- The diagonal bound and the nonpositive triple residuals give (5) in expectation at c₀, with
weighted outer cost at most μ₀H. -/
lemma mean_le :
    (∑ i ∈ S, z i*D.outerMean S z i (expected D S z)) ≤ mu*D.holeMoment S z := by
  have a := cube_nonpos S z (six (entry D S z)) hz
    (fun i _ j _ k _ ↦ local_bound D S z i j k hz)
  have d := mul_le_mul_of_nonneg_left (D.diagonal_total_le S z .plain hz) ratio_pos
  rw [← mul_assoc,ratio_id] at d
  rw [identity_at_mu D S z hz]
  linarith only [a,d,mul_nonneg signs.1.le (D.squareLoss_nonneg S z .plain hz)]

omit hz

/-- Given the sampled pair e and sign σ, this is the conditional probability π of placing vertex
x on the right, with the center from Appendix F.2 and the hit and miss amplitudes of Proposition
4. -/
def draw (e : V × V) (σ : ℝ) (x : V) :=
  center D S z i x + σ*D.flankDelta S z .plain i x e/2

/-- For either sign and every sampled pair, each rightward probability lies in [0,1], so the
rounding step applies. -/
lemma draw_ok (hz : ∀ x ∈ S, 0 ≤ z x) (e : V × V) (σ : ℝ) (hs : σ = 1 ∨ σ = -1) :
    Internal.UnitFrac (draw D S z i e σ j) := by
  unfold draw center flankDelta
  by_cases g : D.gap i j
  · simp only [ite_eq_left g,← mul_assoc]
    have hx := (Internal.path_id .plain (D.middle_nn S z i j hz) (D.middle_nn S z j i hz)).1
    apply legal hx
    all_goals
      unfold flankAmp flankHit
      rcases hs with rfl | rfl <;> split <;> norm_num [Scale.a,Scale.d]
  simp only [ite_eq_right g,mul_zero,zero_div,add_zero]
  split_ifs <;> constructor <;> norm_num

/-- Averaging the cost on all of S over both signs and then over the sampled pair gives the sum
of the expected ordered-pair costs weighted by their prices. -/
lemma sample_mean :
    D.flankMean S z i (fun e ↦
      (Interpolation.cost D S z lam (draw D S z i e 1) +
       Interpolation.cost D S z lam (draw D S z i e (-1)))/2) =
      plane S z (expected D S z i) := by
  have h (e : V × V) :
      (Interpolation.cost D S z lam (draw D S z i e 1) +
       Interpolation.cost D S z lam (draw D S z i e (-1)))/2 =
      plane S z (fun x y ↦ coeff D x y *
        (center D S z i x*(1-center D S z i y) -
         (1/4)*(D.flankDelta S z .plain i x e*D.flankDelta S z .plain i y e))) := by
    simp only [Interpolation.cost,plane,← sum_add_distrib,sum_div]
    refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
    unfold draw coeff
    ring
  simp only [h,plane,flankMean_sum,flankMean_scale,flankMean_sub,flankMean_const,flankMean_delta]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
  unfold expected
  ring

/-- With neighbors forced to their prescribed sides, removing a fair pivot from the cost adds
back half its incident hole price Iᵢ. -/
lemma erase (hi : i ∈ S) (p : V → ℝ) (hp : p i = 1/2)
    (hl : ∀ x, D.edge x i → p x = 0) (hr : ∀ x, D.edge i x → p x = 1) :
    Interpolation.cost D S z lam p =
      Interpolation.cost D (S.erase i) z lam p - D.incidentMass S z i/2 := by
  unfold Interpolation.cost plane
  rw [peel_field S i hi (fun x y ↦ z x*z y*
    (((if D.edge x y then lam else 0) - (if D.gap x y then 1 else 0))*
      (p x*(1-p y)))) (by simp)]
  conv_rhs => rw [D.incident_eq,sub_eq_add_neg,sum_div,← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun x _ ↦ ?_
  by_cases g : D.gap i x
  · simp only [hp,ite_eq_left g,ite_eq_left (D.flip g),ite_eq_right g.2.1,ite_eq_right g.2.2]
    ring
  have g' : ¬D.gap x i := fun e ↦ g (D.flip e)
  by_cases e : D.edge i x
  · simp [g,g',e,D.asymm e,hr x e]
  by_cases a : D.edge x i
  · simp [g,g',e,a,hl x a]
  simp [g,g',e,a]

/-- At each pivot i, rounding gives outer blocks Lᵢ and Tᵢ that respect the forced sides and
cost at most the expected outer cost. -/
lemma rounded (hz : ∀ x ∈ S, 0 ≤ z x) (hi : i ∈ S) :
    ∃ L T, D.Flanks S i L T ∧ lam*D.prodEdges z T L-D.prodHoles z T L ≤
      D.outerMean S z i (expected D S z) := by
  by_contra! bad
  let c := plane S z (expected D S z i)
  have gt (e : V × V) (σ : ℝ) (hs : σ = 1 ∨ σ = -1) :
      c < Interpolation.cost D S z lam (draw D S z i e σ) := by
    have hl (x : V) (a : D.edge x i) : draw D S z i e σ x = 0 := by
      simp [draw,center,flankDelta,D.gn' a,a,D.asymm a]
    have hr (x : V) (a : D.edge i x) : draw D S z i e σ x = 1 := by
      simp [draw,center,flankDelta,D.ng a,a]
    obtain ⟨L,T,hd,hu,l,r,le⟩ := Interpolation.rounded D (S.erase i) z lam (draw D S z i e σ)
      (fun x ↦ draw_ok D S z i x hz e σ hs)
    have hf : D.Flanks S i L T :=
      ⟨hd,hu,fun x hx a ↦ l x hx (hr x a),fun x hx a ↦ r x hx (hl x a)⟩
    rw [erase D S z i hi _ (by simp [draw,center,flankDelta]) hl hr]
    exact lt_sub_iff_add_lt.mpr ((bad L T hf).trans_le le)
  have h := D.flankMean_gt S z i hz (fun e ↦
    (Interpolation.cost D S z lam (draw D S z i e 1) +
     Interpolation.cost D S z lam (draw D S z i e (-1)))/2) (c := c)
    (fun e ↦ by linarith only [gt e 1 (Or.inl rfl),gt e (-1) (Or.inr rfl)])
  rw [sample_mean] at h
  exact lt_irrefl c h

/-- With unit masses the hole moment H is the sum of the nonneighbor counts sᵢ in Appendix F.1,
counting each hole twice. -/
lemma incident_total :
    D.holeMoment S (fun _ ↦ (1:ℝ)) = ∑ i ∈ S, (D.count S i : ℝ) := by
  rw [D.holeMoment_unit,D.weightedGamma_unit,incidents]

/-- Choosing one rounded pair of outer blocks per pivot and subtracting each incident count sᵢ
from its outer cost gives the deterministic form of (31). -/
theorem family :
    ∃ L T : V → Finset V, (∀ i ∈ S, D.Flanks S i (L i) (T i)) ∧
      (∑ i ∈ S, score D S i (L i) (T i)) ≤ -(1-mu)*(∑ i ∈ S, (D.count S i : ℝ)) := by
  let w := fun _ : V ↦ (1:ℝ)
  have hw : ∀ i ∈ S, 0 ≤ w i := by simp [w]
  have each (i : V) : ∃ L T, i ∈ S → D.Flanks S i L T ∧
      lam*D.prodEdges w T L-D.prodHoles w T L ≤ D.outerMean S w i (expected D S w) := by
    by_cases hi : i ∈ S
    · obtain ⟨L,T,h⟩ := rounded D S w i hw hi
      exact ⟨L,T,fun _ ↦ h⟩
    exact ⟨∅,∅,fun h ↦ (hi h).elim⟩
  choose L T h using each
  refine ⟨L,T,fun i hi ↦ (h i hi).1,?_⟩
  have a := mean_le D S w hw
  have q : (∑ i ∈ S, (lam*D.prodEdges w (T i) (L i)-D.prodHoles w (T i) (L i))) ≤
      ∑ i ∈ S, D.outerMean S w i (expected D S w) := sum_le_sum fun i hi ↦ (h i hi).2
  simp only [w,one_mul,incident_total] at a
  have m := q.trans a
  simp only [w,prodEdges,prodHoles,mul_one] at m
  simp only [score,edges,missing,Rat.cast_sum,apply_ite (Rat.cast : ℚ → ℝ),
    Rat.cast_zero,Rat.cast_one,← sub_sub]
  rw [sum_sub_distrib]
  linarith only [m]

end Plain

variable {V : Type*} (D : Graph V) (S : Finset V)

/-- Equation (31) holds on every finite set, including the empty set and singletons, by giving
probability one to each pivot’s rounded pair and counting all holes across the three blocks in
Uᵢ. -/
theorem summed : Summed D S := by
  obtain ⟨L,T,hf,h⟩ := Plain.family D S
  let P : Law D S := {
    outcomes := fun i ↦ {(L i,T i)}
    weight := fun _ _ ↦ 1
    valid := by
      intro i hi o ho
      obtain rfl := mem_singleton.mp ho
      exact hf i hi
    nn := by intros; norm_num
    total := by intros; simp }
  refine ⟨P,?_⟩
  simpa only [P,sum_singleton,one_mul] using h

end CycleBound.Graph.PengWu
