module

public import DigraphCycleBound.MajorityCut

@[expose] public section

/-! This file proves the sign-biased column of Proposition 12 in Appendix C. The pivot responds
to the shared sign, and pairing the two directions of each hole gives the unit cut saving at all
three slopes. Read MajorityCut.lean next for placement opposite the realized majority. -/

open Finset
open scoped Classical
noncomputable section
namespace CycleBound.Graph
open CycleBound.Internal CycleBound.Internal.Majority

variable {V : Type*} (D : Graph V) (S : Finset V)

local notation "𝟙" => (fun _ ↦ (1:ℚ))

namespace Placement

variable (τ : Scale) (i j : V)

/-- Given the shared sign σ, the pivot goes right with probability 1/2 − μσ/(a + d) in Appendix
C, where the argument τ selects the slope and the paper’s τᵢ is the pivot sign. -/
def opposite (σ : ℚ) := 1/2-τ.mu ℚ/(τ.a ℚ+τ.d ℚ)*σ

/-- Both signs give a valid right-side probability at every listed slope, so the pivot can be
rounded with the other vertices. -/
lemma legal (σ : ℚ) (hs : σ = 1 ∨ σ = -1) : Internal.UnitFrac (opposite τ σ) := by
  cases τ <;> rcases hs with rfl | rfl <;> constructor <;>
    norm_num [opposite,Scale.mu,Scale.lam,Scale.p,
      Scale.q,Scale.a,Scale.d]

/-- For an ordered hole ij, μ(rᵢⱼ − h₀)M(xᵢⱼ) is the signed change from the fair separation
probability of one half, with h₀ = d/(a + d) in Appendix C. -/
def savingAt := if D.gap i j then
    τ.mu ℚ*(D.hitRate S 𝟙 i j-Majority.center τ)*Majority.modulation (D.pathBias S 𝟙 i j)
  else 0

/-- For a fixed sample e and sign σ, the conditional mean yⱼ of the side of j gives the change
in separation probability for hole ij when the pivot switches from fair to sign-biased
placement. -/
def changeAt (e : V × V) (σ : ℚ) := if D.gap i j then
    (1/2-opposite τ σ)*Majority.sign (D.flankProb S 𝟙 τ i e σ j)
  else 0

/-- The increment over the fair separation probability for each ordered hole. -/
lemma sign_average :
    D.flankMean S 𝟙 i (fun e ↦ (changeAt D S τ i j e 1 + changeAt D S τ i j e (-1))/2) =
      savingAt D S τ i j := by
  by_cases g : D.gap i j
  · have a (e : V × V) :
        (changeAt D S τ i j e 1 + changeAt D S τ i j e (-1))/2 =
        (τ.mu ℚ*Majority.modulation (D.pathBias S 𝟙 i j)) *
          (D.flankHit S i j ℚ e-Majority.center τ) := by
      cases τ <;>
        simp only [changeAt,ite_eq_left g,Majority.sign,flankProb,flankDelta,flankAmp,opposite,
        Majority.modulation,Majority.center,Scale.a,Scale.d] <;>
        ring
    simp only [a,flankMean_scale,flankMean_sub,flankMean_hit,flankMean_const,savingAt,ite_eq_left g]
    ring
  simp [changeAt,g,savingAt,flankMean_const]

/-- At pivot i this is the expected unit cost λe − u after subtracting the extra separation of
incident holes from the cost with a fair pivot. -/
def signRow := plane S 𝟙 (D.pivotScore S 𝟙 τ (D.flankJoint S 𝟙) i) -
    ∑ j ∈ S, savingAt D S τ i j

/-- If every proper cut costs more than a negative threshold, rounding shows that the
conditional cost with the sign-biased pivot exceeds it for each sample and sign. -/
lemma sign_draw (hi : i ∈ S) {c : ℚ} (hc : c < 0)
    (bad : ∀ L T, Proper S L T → c < τ.lam ℚ*D.edges T L-D.missing T L)
    (e : V × V) (σ : ℚ) (hs : σ = 1 ∨ σ = -1) :
    c < cost D S τ (D.flankProb S 𝟙 τ i e σ) - ∑ j ∈ S, changeAt D S τ i j e σ := by
  let p := D.flankProb S 𝟙 τ i e σ
  let q := Function.update p i (opposite τ σ)
  have ok (x) : Internal.UnitFrac (q x) := by
    by_cases h : x = i
    · rw [h,show q i = opposite τ σ from Function.update_self _ _ _]
      exact ⟨(legal τ σ hs).lo,(legal τ σ hs).hi⟩
    rw [show q x = p x from Function.update_of_ne h _ _]
    have a := D.flankProb_ok S 𝟙 τ i x (by intros; norm_num) e σ hs
    exact ⟨a.lo,a.hi⟩
  have l (x) (a : D.edge x i) : p x = 0 := by
    simp [p,flankProb,pivotCenter,flankDelta,show ¬D.gap i x from fun g ↦ g.2.2 a,D.asymm a,a]
  have r (x) (a : D.edge i x) : p x = 1 := by
    simp [p,flankProb,pivotCenter,flankDelta,show ¬D.gap i x from fun g ↦ g.2.1 a,a]
  have h : c < cost D S τ q := by
    obtain ⟨r,le,bits,_⟩ := round_affine S (cost D S τ)
      (fun x _ ↦ D.product_affine S 𝟙 τ x) q ok
    exact (binary_gt D S τ hc bad r bits).trans_le le
  have eq : (∑ j ∈ S, changeAt D S τ i j e σ) =
      (1/2-opposite τ σ)*Majority.total (free D S i) p := by
    simp only [changeAt,Majority.total,free,sum_filter,mul_sum,mul_ite,mul_zero,p]
  unfold q at h
  rw [move D S τ i hi p (by simp [p,flankProb,pivotCenter,flankDelta]) l r] at h
  rw [eq]
  change c < cost D S τ p - _
  linarith only [h]

/-- Averaging over both signs and the sample carries the strict lower bound to each pivot’s
expected cost, using the weighted average flankMean at unit masses in place of the unit average
avg. -/
lemma sign_gt (hi : i ∈ S) {c : ℚ} (hc : c < 0)
    (bad : ∀ L T, Proper S L T → c < τ.lam ℚ*D.edges T L-D.missing T L) :
    c < signRow D S τ i := by
  have h := D.flankMean_gt S 𝟙 i (by intros; norm_num)
    (fun e ↦ (cost D S τ (D.flankProb S 𝟙 τ i e 1) +
      cost D S τ (D.flankProb S 𝟙 τ i e (-1)))/2 -
      ∑ j ∈ S, (changeAt D S τ i j e 1 + changeAt D S τ i j e (-1))/2) (c := c)
    (fun e ↦ by
      rw [← sum_div,sum_add_distrib]
      linarith only [sign_draw D S τ i hi hc bad e 1 (Or.inl rfl),
        sign_draw D S τ i hi hc bad e (-1) (Or.inr rfl)])
  simpa only [signRow,cost,flankMean_sub,flankMean_cost,flankMean_sum,sign_average] using h

/-- For the pairing in Appendix C, each ordered hole contributes its diagonal cost μRᵢⱼ(1 −
xᵢⱼ²) less its full probability of separation by the sign rule. -/
def net := D.squareEntry S 𝟙 τ i j j -
  (if D.gap i j then (1:ℚ) else 0)/2 - savingAt D S τ i j

/-- Pairing ij with ji guarantees a saving of at least 1 − 2μh₀ per hole after the two diagonal
costs, even if one direction loses credit. -/
lemma sign_pair :
    net D S τ i j + net D S τ j i ≤ if D.gap i j then -(1-2*τ.mu ℚ*Majority.center τ) else 0 := by
  by_cases g : D.gap i j
  · have hz : ∀ x ∈ S, 0 ≤ (1:ℚ) := by intros; norm_num
    have hx := (Internal.path_id τ (D.middle_nn S 𝟙 i j hz) (D.middle_nn S 𝟙 j i hz)).1
    change D.pathBias S 𝟙 i j ^ 2 ≤ 1 at hx
    have h := pairedAt τ (D.hitRate_bounds S 𝟙 i j hz) (D.hitRate_bounds S 𝟙 j i hz) hx
    rw [net,net,D.diagonal_exact S 𝟙 τ i j hz g,
      D.diagonal_exact S 𝟙 τ j i hz (D.flip g)]
    simp only [savingAt,ite_eq_left g,ite_eq_left (D.flip g),D.pathBias_rev S 𝟙 i j,
      neg_sq,Majority.modulation] at h ⊢
    linarith only [h,sq_nonneg (D.pathBias S 𝟙 i j)]
  simp [net,savingAt,squareEntry,weightedPart,g,show ¬D.gap j i from fun h ↦ g (D.flip h)]

/-- Summing the paired savings and discarding the nonnegative margin bounds the total expected
cost over all pivots by −(1 − 2μh₀)γ. -/
lemma sign_sum : (∑ i ∈ S, signRow D S τ i) ≤ -(1-2*τ.mu ℚ*Majority.center τ)*D.gamma S := by
  have hz : ∀ x ∈ S, 0 ≤ (1:ℚ) := by intros; norm_num
  have a := D.sampled_inputs S 𝟙 τ hz
  have h := D.mean_le_diagonal S 𝟙 τ (D.pivotScore S 𝟙 τ (D.flankJoint S 𝟙))
    hz (fun i hi j hj k hk ↦ D.pivot_nonpos S 𝟙 τ (D.flankJoint S 𝟙) i j k hz a hi hj hk)
  have b := sum_le_sum (s := S) fun i _ ↦ sum_le_sum (s := S) fun j _ ↦ sign_pair D S τ i j
  have swap : (∑ i ∈ S, ∑ j ∈ S, net D S τ j i) = ∑ i ∈ S, ∑ j ∈ S, net D S τ i j := sum_comm
  have eq : (∑ i ∈ S, ∑ j ∈ S, if D.gap i j then -(1-2*τ.mu ℚ*Majority.center τ) else 0) =
      -(1-2*τ.mu ℚ*Majority.center τ)*D.missing S S := by
    simp only [missing,mul_sum,mul_ite,mul_one,mul_zero]
  rw [eq] at b
  simp only [sum_add_distrib,swap] at b
  simp only [net,signRow,outerMean,incident_eq,diagonalTotal,one_mul,one_pow,
    sum_sub_distrib,sum_add_distrib,← sum_div,gamma] at h b ⊢
  linarith only [h,b,D.fee_nonneg S 𝟙 τ hz]

/-- Averaging over pivots gives the proper unit cut in the sign-biased column of Proposition 12
with numerator p − 2(q − p)h₀ at each listed slope p/q. -/
theorem signed_cut (hn : 2 ≤ S.card) :
    ∃ L T, Proper S L T ∧
      τ.lam ℚ*(S.card : ℚ)*D.edges T L + (1-2*τ.mu ℚ*Majority.center τ)*D.gamma S ≤
        (S.card : ℚ)*D.missing T L :=
  extract D S τ hn (1-2*τ.mu ℚ*Majority.center τ) (by
    cases τ <;> norm_num [Majority.center,Scale.mu,Scale.lam,Scale.p,Scale.q,Scale.a,Scale.d])
    (signRow D S τ) (sign_sum D S τ) (fun i hi ↦ sign_gt D S τ i hi)

/-- At slope 83/118 this is the change in separation probability for an ordered hole in Appendix
C, with base equal to μ and offset equal to h₀. -/
def saving := if D.gap i j then
    base*(D.hitRate S 𝟙 i j-offset)*Majority.modulation (D.pathBias S 𝟙 i j)
  else 0

/-- The comparison formula for the change in separation probability is the specialization of
savingAt to slope 83/118. -/
lemma saving_eq : saving D S i j = savingAt D S .comparison i j := rfl

/-- The sign-biased cut numerator at 83/118 in Proposition 12 exceeds 51 after substituting the
comparison value of h₀. -/
lemma sign_constant : 51 < 83-70*offset := by
  norm_num [offset,Majority.hit,Majority.miss,Scale.a,Scale.d]

end Placement

/-- At slope 83/118 the sign rule in Proposition 12 gives a proper unit cut with numerator 83 −
70h₀, where offset denotes h₀ = 61757/136662. -/
theorem opposite_cut (hn : 2 ≤ S.card) :
    ∃ L T, Proper S L T ∧
      118*(S.card : ℚ)*D.edges T L + (83-70*offset)*D.gamma S ≤
        83*(S.card : ℚ)*D.missing T L := by
  obtain ⟨L,T,hp,h⟩ := Placement.signed_cut D S .comparison hn
  change (118/83:ℚ)*(S.card : ℚ)*D.edges T L + (1-2*(118/83-1)*offset)*D.gamma S ≤ _ at h
  exact ⟨L,T,hp,by linarith only [h]⟩

/-- At slope 173/246 the sign rule in Proposition 12 gives a proper unit cut with numerator 107
using only the shared sign to bias the pivot. -/
theorem primary_opposite_cut (hn : 2 ≤ S.card) :
    ∃ L T, Proper S L T ∧
      246*(S.card : ℚ)*D.edges T L + 107*D.gamma S ≤ 173*(S.card : ℚ)*D.missing T L := by
  obtain ⟨L,T,hp,h⟩ := Placement.signed_cut D S .primary hn
  norm_num [Majority.center,Scale.mu,Scale.lam,Scale.p,Scale.q,Scale.a,Scale.d] at h
  have hg : 0 ≤ D.gamma S := div_nonneg (D.missing_nn S S) (by norm_num)
  exact ⟨L,T,hp,by linarith only [h,hg]⟩

/-- At slope 10000/14207 the sign rule in Proposition 12 gives a proper unit cut with numerator
6182 without transferring path costs. -/
theorem plain_opposite_cut (hn : 2 ≤ S.card) :
    ∃ L T, Proper S L T ∧
      14207*(S.card : ℚ)*D.edges T L + 6182*D.gamma S ≤ 10000*(S.card : ℚ)*D.missing T L := by
  obtain ⟨L,T,hp,h⟩ := Placement.signed_cut D S .plain hn
  norm_num [Majority.center,Scale.mu,Scale.lam,Scale.p,Scale.q,Scale.a,Scale.d] at h
  have hg : 0 ≤ D.gamma S := div_nonneg (D.missing_nn S S) (by norm_num)
  exact ⟨L,T,hp,by linarith only [h,hg]⟩
