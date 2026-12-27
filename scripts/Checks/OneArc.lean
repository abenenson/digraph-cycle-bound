module

import DigraphCycleBound.OneArcSharpness
import DigraphCycleBound.Proof.MajorityPairs

/-! # Product endpoint clients, orientation tests and coefficient obstructions -/

open Finset CycleBound CycleBound.Graph CycleBound.Internal.Majority
open scoped Classical
noncomputable section
namespace OneArcChecks

variable {V : Type*} (D : Graph V) (S : Finset V) (z : V → ℝ)
variable (hz : ∀ x ∈ S, 0 ≤ z x)

include hz in
theorem cut (n : 2 ≤ S.card) :
    ∃ L T, Proper S L T ∧
      vertexMass S z*D.prodEdges z T L + D.holeMoment S z + D.oneArcMass S z ≤
        vertexMass S z*D.prodHoles z T L :=
  D.slope_one_cut S z hz n

include hz in
theorem feedback :
    vertexMass S z*D.weightedBeta S z + D.holeMoment S z + D.oneArcMass S z ≤
      vertexMass S z*D.weightedGamma S z :=
  D.slope_one_feedback S z hz

include hz in
theorem interval (t : ℝ) (lo : 173/246 ≤ t) (hi : t ≤ 1) :
    vertexMass S z*D.weightedBeta S z + (2*t-1)*D.holeMoment S z +
      (246*t-173)/73*D.oneArcMass S z ≤ t*vertexMass S z*D.weightedGamma S z :=
  D.weighted_feedback_at_oneArc S z hz t lo hi

theorem unit_endpoint (n : 2 ≤ S.card) :
    ∃ L T, Proper S L T ∧ (D.edges T L : ℝ) ≤
      (D.missing T L : ℝ) - (8/5)*(D.gamma S : ℝ)/S.card :=
  D.slope_one_unit_cut_of_le S n _ (by norm_num)

theorem zero (n : 2 ≤ S.card) :
    ∃ L T, Proper S L T ∧ D.prodEdges (fun _ ↦ (0:ℝ)) T L = 0 := by
  obtain ⟨L,T,pr,_⟩ := D.slope_one_cut S (fun _ ↦ 0) (by simp) n
  exact ⟨L,T,pr,by simp [prodEdges]⟩

theorem empty :
    vertexMass ∅ z*D.weightedBeta ∅ z + D.holeMoment ∅ z + D.oneArcMass ∅ z ≤
      vertexMass ∅ z*D.weightedGamma ∅ z :=
  D.slope_one_feedback ∅ z (by simp)

def single : Graph ℕ where
  edge i j := i = 1 ∧ j = 2
  asymm := by rintro _ _ ⟨rfl,rfl⟩; simp
  triangle := by rintro _ _ _ ⟨rfl,rfl⟩; simp

def mass (i : ℕ) : ℝ := if i = 0 then 2 else if i = 1 then 3 else 5
def three : Finset ℕ := {0,1,2}

theorem one_copy :
    single.oneArcMass three mass = 30 ∧ single.holeMoment three mass = 100 ∧
    single.prodEdges mass {0,1} {2} = 15 ∧ single.prodEdges mass {2} {0,1} = 0 ∧
    single.prodHoles mass {0,1} {2} = 10 := by
  norm_num [oneArcMass,Internal.cube,holeMoment,incident_eq,prodEdges,prodHoles,three,
    single,mass,gap,sum_insert,-sum_boole]

theorem mixed :
    single.oneArcMass three (fun i ↦ if i = 0 then 0 else mass i) = 0 := by
  norm_num [oneArcMass,Internal.cube,three,single,mass,gap,sum_insert,-sum_boole]

theorem strict_cut_limits (a : ℝ) (ha : 1 < a) :
    ¬OneArc.Bound a 0 ∧ ¬OneArc.Bound 1 a :=
  ⟨fun h ↦ ha.not_ge (slope_one_moment_le a 0 h),fun h ↦ ha.not_ge (slope_one_cut_sharp.2 h)⟩

theorem both_plans (π : Plan) (i j k : V) (hj : D.gap i j) (hk : D.gap i k)
    (s : ℕ) (hs : 2 ≤ s) :
    (Placement.jointCross π D S i j k + Placement.jointCross π D S i k j) /
      Placement.halfUp s - (1-Placement.jointCross π D S i k j) ≤ 2/(5*((s : ℚ)-1)) := by
  obtain ⟨a,b⟩ := Placement.free_limits π D S i j k hj hk
  exact Placement.arc_budget s hs _ _ a b

end OneArcChecks
