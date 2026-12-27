module

public import DigraphCycleBound.Proof.FlankRounding
public import DigraphCycleBound.Proof.FlankSample
public import DigraphCycleBound.Proof.PivotResiduals

@[expose] public section

/-! This file averages the weighted cost over the shared sample and sign in Section 3.2, rounds
the outer blocks and reduces (5) to the overlap and double-hit bounds of Sections 4 and 5. Read
FlankEstimate.lean next to see how the bounds give the estimate for all three rows. -/

open Finset
open scoped Classical
noncomputable section
namespace CycleBound.Graph
open CycleBound.Internal

variable {V K : Type*} [Field K]
variable (D : Graph V) (S : Finset V) (z : V → K) (τ : Scale) (i j k : V)

/-- The amplitude cⱼ(ω) in Section 3.2 is a when the shared sample e hits the rectangle for j
and −d when it misses. -/
def flankAmp (e : V × V) : K := (τ.a K+τ.d K)*D.flankHit S i j K e-τ.d K

/-- A nonneighbor j responds to the sign with amplitude cⱼ(ω)M(xᵢⱼ) in Section 3.2, while the
pivot and its neighbors receive no shift. -/
def flankDelta (e : V × V) :=
  if D.gap i j then D.flankAmp (K := K) S τ i j e * (1-D.pathBias S z i j^2/2) else 0

/-- For the shared sample e and sign σ, the conditional right probability πⱼ of Section 3.2
shifts the center of each free vertex and keeps in-neighbors left and out-neighbors right. -/
def flankProb (e : V × V) (σ : K) (x : V) :=
  D.pivotCenter S z τ i x + σ*D.flankDelta S z τ i x e/2

/-- The product-mass average flankMean, corresponding to avg for unit counts, computes the mean
of cⱼcₖ by separating two hits, one hit and no hits as in Section 3.2. -/
lemma flankMean_amp :
    D.flankMean S z i (fun e ↦ D.flankAmp S τ i j e * D.flankAmp S τ i k e) =
      D.flankJoint S z i j k*τ.a K^2 -
        (D.hitRate S z i j+D.hitRate S z i k-2*D.flankJoint S z i j k)*τ.a K*τ.d K +
        (1+D.flankJoint S z i j k-D.hitRate S z i j-D.hitRate S z i k)*τ.d K^2 := by
  have h (e : V × V) : D.flankAmp S τ i j e * D.flankAmp S τ i k e =
      (τ.a K+τ.d K)^2*(D.flankHit S i j K e*D.flankHit S i k K e) -
      ((τ.a K+τ.d K)*τ.d K)*(D.flankHit S i j K e+D.flankHit S i k K e)+(τ.d K)^2 := by
    unfold flankAmp
    ring
  simp only [h,flankMean_add,flankMean_sub,flankMean_scale,flankMean_const,
    flankMean_hit,flankMean_joint]
  ring

/-- Averaging the product of the two modulated amplitudes gives Γᵢ in (11) for two free vertices
and zero if either coordinate is forced. -/
lemma flankMean_delta :
    D.flankMean S z i (fun e ↦ D.flankDelta S z τ i j e * D.flankDelta S z τ i k e) =
      D.pivotCov S z τ (D.flankJoint S z) i j k := by
  by_cases hj : D.gap i j
  · by_cases hk : D.gap i k
    · have h (e : V × V) : D.flankDelta S z τ i j e * D.flankDelta S z τ i k e =
          Internal.U (D.pathBias S z i j) (D.pathBias S z i k) *
          (D.flankAmp S τ i j e*D.flankAmp S τ i k e) := by
        simp only [flankDelta,ite_eq_left hj,ite_eq_left hk,Internal.U]
        ring
      simp only [h,flankMean_scale,flankMean_amp,pivotCov,ite_eq_left (And.intro hj hk),
        Internal.corr]
      ring
    simp [flankDelta,pivotCov,hk,flankMean_const]
  simp [flankDelta,pivotCov,hj,flankMean_const]

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- Averaging the product cost over both signs and then over the sample gives the weighted sum
of pair scores, with the correction −Γᵢ/4 in the right-left probability from (11). -/
lemma flankMean_cost :
    D.flankMean S z i (fun e ↦
      (D.productCost S z τ (D.flankProb S z τ i e 1) +
       D.productCost S z τ (D.flankProb S z τ i e (-1)))/2) =
      plane S z (D.pivotScore S z τ (D.flankJoint S z) i) := by
  have h (e : V × V) :
      (D.productCost S z τ (D.flankProb S z τ i e 1) +
       D.productCost S z τ (D.flankProb S z τ i e (-1)))/2 =
      plane S z (fun x y ↦ D.pivotCoeff τ x y *
        (D.pivotCenter S z τ i x*(1-D.pivotCenter S z τ i y) -
         (1/4)*(D.flankDelta S z τ i x e*D.flankDelta S z τ i y e))) := by
    simp only [productCost,plane,← sum_add_distrib,sum_div]
    refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
    unfold flankProb
    ring
  simp only [h,plane,flankMean_sum,flankMean_scale,flankMean_sub,flankMean_const,flankMean_delta]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
  unfold pivotScore
  ring

variable (hz : ∀ x ∈ S, 0 ≤ z x)
include hz

/-- Either sign gives valid right probabilities for every sample, so the conditional choices can
be rounded while keeping the forced vertices in place. -/
lemma flankProb_ok (e : V × V) (σ : K) (hs : σ = 1 ∨ σ = -1) :
    Internal.UnitFrac (D.flankProb S z τ i e σ j) := by
  unfold flankProb pivotCenter flankDelta
  by_cases g : D.gap i j
  · simp only [ite_eq_left g,← mul_assoc]
    have hx : D.pathBias S z i j ^ 2 ≤ 1 :=
      (Internal.path_id τ (D.middle_nn S z i j hz) (D.middle_nn S z j i hz)).1
    have hm : -τ.a K ≤ σ * D.flankAmp S τ i j e ∧ σ * D.flankAmp S τ i j e ≤ τ.a K := by
      obtain ⟨hd,ha,_⟩ := τ.amplitudes (K := K)
      unfold flankAmp flankHit
      rcases hs with rfl | rfl <;> split <;> constructor <;> linarith only [hd,ha]
    have h := Internal.legal τ hx hm.1 hm.2
    exact ⟨h.1.le,h.2.le⟩
  simp only [ite_eq_right g,mul_zero,zero_div,add_zero]
  split_ifs <;> constructor <;> norm_num

/-- For each pivot i, the rounding step after (14) gives actual outer blocks Lᵢ and Tᵢ with the
pivot still separate and cost at most the mean over the sample and sign. -/
theorem rounded_flanks (hi : i ∈ S) :
    ∃ L T, D.Flanks S i L T ∧ D.outerCost z τ L T ≤
      D.outerMean S z i (D.pivotScore S z τ (D.flankJoint S z)) := by
  by_contra! bad
  let c := plane S z (D.pivotScore S z τ (D.flankJoint S z) i)
  have gt (e : V × V) (σ : K) (hs : σ = 1 ∨ σ = -1) :
      c < D.productCost S z τ (D.flankProb S z τ i e σ) := by
    have hl (x : V) (a : D.edge x i) : D.flankProb S z τ i e σ x = 0 := by
      have h : ¬D.gap i x := fun u ↦ u.2.2 a
      simp [flankProb,pivotCenter,flankDelta,h,a,D.asymm a]
    have hr (x : V) (a : D.edge i x) : D.flankProb S z τ i e σ x = 1 := by
      have h : ¬D.gap i x := fun u ↦ u.2.1 a
      simp [flankProb,pivotCenter,flankDelta,h,a]
    obtain ⟨L,T,hf,le⟩ := D.round_product_flanks S z τ i hi (D.flankProb S z τ i e σ)
      (fun x ↦ D.flankProb_ok S z τ i x hz e σ hs)
      (by simp [flankProb,pivotCenter,flankDelta]) hl hr
    exact lt_of_add_lt_add_right ((bad L T hf).trans_le le)
  have h := D.flankMean_gt S z i hz (fun e ↦
    (D.productCost S z τ (D.flankProb S z τ i e 1) +
     D.productCost S z τ (D.flankProb S z τ i e (-1)))/2) (c := c)
    (fun e ↦ by linarith only [gt e 1 (Or.inl rfl),gt e (-1) (Or.inr rfl)])
  rw [D.flankMean_cost] at h
  exact lt_irrefl c h

/-- The rounded blocks at each pivot turn the estimate for the expected scores under the stated
hit probability conditions into the weighted outer cost bound (5). -/
theorem outer_of_flank_inputs (a : D.PivotInputs S z τ (D.flankJoint S z)) :
    D.OuterEstimate S z τ :=
  D.outer_of_rates S z τ (D.flankJoint S z) hz a (fun i hi ↦ D.rounded_flanks S z τ i hz hi)

/-- The one-arc case needs the overlap bound of Lemma 5, while an independent triple needs the
sum of double-hit probabilities to be at most one and, for transfer only, some pivot with 1 − Jᵢ
≤ 11ε as in Section 5.3. -/
structure FlankBounds : Prop where
  spread : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, D.gap i j → D.gap i k → D.edge j k →
    Internal.Spread (D.pathBias S z i j) (D.pathBias S z i k) (D.flankJoint S z i j k)
  triple : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, D.gap i j → D.gap i k → D.gap j k →
    let m := D.flankJoint S z i j k + D.flankJoint S z j k i + D.flankJoint S z k i j
    m ≤ 1 ∧ (τ ≠ .plain →
      1-D.flankJoint S z i j k ≤ 11*(1-m) ∨
      1-D.flankJoint S z j k i ≤ 11*(1-m) ∨
      1-D.flankJoint S z k i j ≤ 11*(1-m))

/-- Symmetry and the joint hit probabilities of the shared sample supply the remaining pivot
hypotheses once the overlap and independent-triple bounds hold. -/
theorem flank_inputs (b : D.FlankBounds S z τ) :
    D.PivotInputs S z τ (D.flankJoint S z) where
  symm i _ j _ k _ _ _ _ := D.flankJoint_swap S z i j k
  joint i _ j _ k _ _ _ _ := D.flankJoint_law S z i j k hz
  spread := b.spread
  triple := b.triple

/-- The geometric bounds in FlankBounds suffice to choose outer blocks whose costs satisfy the
weighted pivot inequality (5). -/
theorem outer_of_flank_bounds (b : D.FlankBounds S z τ) : D.OuterEstimate S z τ :=
  D.outer_of_flank_inputs S z τ hz (D.flank_inputs S z τ hz b)
