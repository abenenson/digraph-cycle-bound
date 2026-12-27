module

public import DigraphCycleBound.MajorityCut

@[expose] public section

/-! For the slope-one endpoint of Proposition 13 in Appendix C.1, this file bounds the minority
among the s free vertices by counting separated pairs. Here halfUp is K = ⌈s/2⌉ and jointCross
gives X for j right and k left, with X′ for the reverse order. Read Proof/MajorityPairs.lean
next to see how these bounds add up at a pivot. -/

open Finset CycleBound.Internal CycleBound.Internal.Majority
open scoped Classical
noncomputable section
namespace CycleBound.Graph.Placement

/-- The least possible majority size, counting a tie as a majority. -/
def halfUp (s : ℕ) : ℚ := ((s+1)/2 : ℕ)

/-- Dividing the number of separated pairs by K gives an upper bound on the minority and thus a
guaranteed saving from placing the pivot opposite the majority, with zero saving for the empty
set. -/
lemma minority_le (r l : ℕ) :
    ((r : ℚ)+l)/2 - (r : ℚ)*l / halfUp (r+l) ≤ |(r : ℚ)-l|/2 := by
  by_cases h : r+l = 0
  · obtain ⟨rfl,rfl⟩ : r = 0 ∧ l = 0 := by omega
    norm_num
  have hp : 0 < halfUp (r+l) := by
    unfold halfUp
    exact_mod_cast (show 0 < (r+l+1)/2 by omega)
  rcases le_total r l with hrl | hlr
  · have hh : halfUp (r+l) ≤ l := by
      unfold halfUp
      exact_mod_cast (show (r+l+1)/2 ≤ l by omega)
    have a := (le_div_iff₀ hp).mpr (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℚ) r))
    linarith only [a,neg_le_abs ((r : ℚ)-l)]
  have hh : halfUp (r+l) ≤ r := by
    unfold halfUp
    exact_mod_cast (show (r+l+1)/2 ≤ r by omega)
  have a : (l : ℚ) ≤ (r : ℚ)*l / halfUp (r+l) := by
    rw [le_div_iff₀ hp,mul_comm (l : ℚ)]
    exact mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _)
  linarith only [a,le_abs_self ((r : ℚ)-l)]

/-- For an arc between free vertices, the bounds on x = X and y = X′ together leave at most
2/(5(s − 1)) of its share of the minority bound unpaid by 1 − X′. -/
lemma arc_budget (s : ℕ) (hs : 2 ≤ s) (x y : ℚ) (both : x+y ≤ 147/200)
    (back : y ≤ 133/200) :
    (x+y)/halfUp s - (1-y) ≤ 2/(5*((s : ℚ)-1)) := by
  by_cases h : s ≤ 4
  · have cases : s = 2 ∨ s = 3 ∨ s = 4 := by omega
    rcases cases with rfl | rfl | rfl <;> norm_num [halfUp] <;> linarith only [both,back]
  have hs' : (5:ℚ) ≤ s := by exact_mod_cast (show 5 ≤ s by omega)
  have hh : 3 ≤ halfUp s := by
    unfold halfUp
    exact_mod_cast (show 3 ≤ (s+1)/2 by omega)
  have a : (x+y)/halfUp s ≤ 49/200 :=
    (div_le_iff₀ (by linarith only [hh] : 0 < halfUp s)).mpr (by linarith only [both,hh])
  exact le_trans (by linarith only [a,back] : (x+y)/halfUp s - (1-y) ≤ 0)
    (div_nonneg (by norm_num) (mul_nonneg (by norm_num) (by linarith only [hs'])))

variable (π : Plan)

/-- Keeping the dependence on the squared path biases in the bound for the single-hit loss gives
the lower bound on Γᵢ used to control both crossing probabilities. -/
lemma corr_floor {r s j x y : ℚ} (J : Internal.Joint r s j) (hx : x^2 ≤ 1) (hy : y^2 ≤ 1) :
    -(463/1000)*(1-3*Q x y/8) ≤ corr π.scale r s j x y := by
  obtain ⟨_,hu,hp,_⟩ := Internal.modulation hx hy
  have a := mul_nonneg J.both hp
  have b := mul_nonneg (show 0 ≤ 1+j-r-s by linarith only [J.neither]) hp
  cases π <;> simp only [Plan.scale,corr,Scale.a,Scale.d] <;> linarith only [a,b,hu,hp]

/-- For either majority plan, the bound on Γᵢ limits the separation probability to 147/200 and
the reverse crossing probability to 133/200. -/
lemma cross_limits {r s j x y : ℚ} (J : Internal.Joint r s j) (hx : x^2 ≤ 1) (hy : y^2 ≤ 1) :
    let c := corr π.scale r s j x y / 4
    let a := P π.scale x*(1-P π.scale y)-c
    let b := P π.scale y*(1-P π.scale x)-c
    a+b ≤ 147/200 ∧ b ≤ 133/200 := by
  have h := corr_floor π J hx hy
  have l := (abs_le.mp ((sq_le_one_iff_abs_le_one x).mp hx)).1
  have u := (abs_le.mp ((sq_le_one_iff_abs_le_one y).mp hy)).2
  dsimp only
  cases π <;>
    simp only [Plan.scale,P,Scale.biasSlope,Scale.mu,Scale.lam,Scale.p,Scale.q,Q] at h ⊢ <;>
    constructor <;> linarith only [h,hx,hy,l,u,sq_nonneg (x+y)]

variable {V : Type*} (D : Graph V) (S : Finset V)
local notation "𝟙" => (fun _ ↦ (1:ℚ))

/-- Ordered right-left probability for distinct vertices in the fixed experiment. -/
def jointCross (i j k : V) :=
  D.pivotCenter S 𝟙 π.scale i j * (1-D.pivotCenter S 𝟙 π.scale i k) -
    D.pivotCov S 𝟙 π.scale (D.flankJoint S 𝟙) i j k/4

/-- The shared covariance cancels in X − X′, leaving the difference of the two right-side
probabilities used to compute the one-arc payment in Appendix C.1. -/
lemma jointCross_sub (i j k : V) :
    jointCross π D S i j k - jointCross π D S i k j =
      D.pivotCenter S 𝟙 π.scale i j - D.pivotCenter S 𝟙 π.scale i k := by
  unfold jointCross
  rw [D.pivotCov_rev S 𝟙 π.scale _ i j k (D.flankJoint_swap S 𝟙 i j k)]
  ring

/-- Averaging the conditional right-left product over the common sign and the unit-mass sample
gives jointCross, as needed to average the cut cost in unit_mean. -/
lemma jointCross_mean (i j k : V) :
    let f := fun e σ ↦ D.flankProb S 𝟙 π.scale i e σ j *
      (1-D.flankProb S 𝟙 π.scale i e σ k)
    D.flankMean S 𝟙 i (fun e ↦ (f e 1 + f e (-1))/2) = jointCross π D S i j k := by
  intro f
  have eq (e : V × V) : (f e 1 + f e (-1))/2 =
      D.pivotCenter S 𝟙 π.scale i j * (1-D.pivotCenter S 𝟙 π.scale i k) -
        (1/4)*(D.flankDelta S 𝟙 π.scale i j e*D.flankDelta S 𝟙 π.scale i k e) := by
    unfold f flankProb
    ring
  simp only [eq,flankMean_sub,flankMean_const,flankMean_scale,flankMean_delta,jointCross]
  ring

/-- The joint hit law and the path bias bounds give the two estimates required by arc_budget for
a pair of nonneighbors of the pivot. -/
lemma free_limits (i j k : V) (gj : D.gap i j) (gk : D.gap i k) :
    jointCross π D S i j k + jointCross π D S i k j ≤ 147/200 ∧
      jointCross π D S i k j ≤ 133/200 := by
  have hz : ∀ x ∈ S, 0 ≤ (1:ℚ) := by simp
  have bound (v : V) : D.pathBias S 𝟙 i v ^ 2 ≤ 1 :=
    (Internal.path_id π.scale (D.middle_nn S 𝟙 i v hz) (D.middle_nn S 𝟙 v i hz)).1
  unfold jointCross
  rw [D.pivotCov_rev S 𝟙 π.scale _ i j k (D.flankJoint_swap S 𝟙 i j k)]
  simp only [pivotCenter,pivotCov,gj,gk,and_self,ite_true]
  exact cross_limits π (D.flankJoint_law S 𝟙 i j k hz) (bound j) (bound k)

end CycleBound.Graph.Placement
