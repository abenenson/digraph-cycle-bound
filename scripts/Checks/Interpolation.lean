module

import DigraphCycleBound

/-! # Root-only interval clients and boundary controls -/

open Finset CycleBound CycleBound.Graph
open scoped Classical
noncomputable section
namespace IntervalChecks

variable {V : Type*} (D : Graph V) (S : Finset V) (z : V → ℝ)
variable (hz : ∀ i ∈ S, 0 ≤ z i) (t : ℝ) (lo : 173/246 ≤ t) (hi : t ≤ 1)

include hz lo hi in
theorem product :
    D.weightedBeta S z ≤ t*D.weightedGamma S z ∧
    vertexMass S z*D.weightedBeta S z + (2*t-1)*D.holeMoment S z ≤
      t*vertexMass S z*D.weightedGamma S z :=
  D.weighted_feedback_at S z hz t lo hi

include hz lo hi in
theorem cut (n : 2 ≤ S.card) :
    ∃ L T, Proper S L T ∧
      2*vertexMass S z*D.prodEdges z T L + (3*t-2)*D.holeMoment S z ≤
        2*t*vertexMass S z*D.prodHoles z T L :=
  D.weighted_cut_at S z hz n t lo hi

include lo hi in
theorem counts (n : 2 ≤ S.card) :
    (D.beta S : ℝ) ≤ (t-(4*t-2)/(S.card : ℝ))*(D.gamma S : ℝ) ∧
    ∃ L T, Proper S L T ∧ (D.edges T L : ℝ) ≤
      t*(D.missing T L : ℝ)-(3*t-2)*(D.gamma S : ℝ)/S.card :=
  ⟨D.feedback_rate_at S n t lo hi,D.unit_cut_at S n t lo hi⟩

include hz in
theorem endpoint :
    vertexMass S z*D.weightedBeta S z + D.holeMoment S z ≤
      vertexMass S z*D.weightedGamma S z :=
  D.fair_weighted_feedback S z hz

theorem comparison :
    118*(S.card : ℝ)*(D.beta S : ℝ)+96*(D.gamma S : ℝ) ≤
      83*(S.card : ℝ)*(D.gamma S : ℝ) := by
  linarith only [(D.unit_feedback_at S (83/118) (by norm_num) (by norm_num)).2]

include lo hi in
theorem zero_cut (n : 2 ≤ S.card) :
    ∃ L T, Proper S L T ∧ D.prodEdges (fun _ ↦ (0:ℝ)) T L = 0 := by
  obtain ⟨L,T,h,_⟩ := D.weighted_cut_at S (fun _ ↦ 0) (by simp) n t lo hi
  exact ⟨L,T,h,by simp [prodEdges]⟩

include lo hi in
theorem zero_feedback :
    D.weightedBeta S (fun _ ↦ 0) ≤ 0 := by
  have e := (D.weighted_feedback_at S (fun _ ↦ 0) (by simp) t lo hi).1
  simpa [weightedGamma,pairWeight] using e

open FourCycle

/-- Nonnegativity is local. One vertex is free and the unused masses are negative. -/
def prices (i : ℕ) : ℝ := if i ∈ vertices then (if i = 0 then 0 else 1) else -1

theorem mixed :
    vertexMass vertices prices*four.weightedBeta vertices prices +
      (1/2)*four.holeMoment vertices prices ≤
        (3/4)*vertexMass vertices prices*four.weightedGamma vertices prices := by
  have pos : ∀ i ∈ vertices, 0 ≤ prices i := by
    intro i h
    simp only [prices,ite_eq_left h]
    split <;> norm_num
  linarith only [(four.weighted_feedback_at vertices prices pos
    (3/4) (by norm_num) (by norm_num)).2]

/-- Even a strictly positive increment depending on the slope fails on four vertices. -/
theorem larger_fails (ε : ℝ) (hε : 0 < ε) :
    ¬(vertexMass vertices (fun _ ↦ (1:ℝ))*four.weightedBeta vertices (fun _ ↦ 1) +
      (2*t-1+ε)*four.holeMoment vertices (fun _ ↦ 1) ≤
        t*vertexMass vertices (fun _ ↦ (1:ℝ))*four.weightedGamma vertices (fun _ ↦ 1)) := by
  have h : four.holeMoment vertices (fun _ ↦ (1:ℝ)) = 4 := by
    rw [four.holeMoment_unit,four.weightedGamma_unit,FourCycle.holes]
    norm_num
  linarith only [weighted_feedback_eq t,mul_pos hε (show 0 < four.holeMoment vertices
    (fun _ ↦ (1:ℝ)) by rw [h]; norm_num)]

/-- The upper endpoint cannot be extended, even on one missing pair. -/
theorem above_one (ht : 1 < t) :
    ¬(vertexMass {0,2} (fun _ ↦ (1:ℝ))*four.weightedBeta {0,2} (fun _ ↦ 1) +
      (2*t-1)*four.holeMoment {0,2} (fun _ ↦ 1) ≤
        t*vertexMass {0,2} (fun _ ↦ (1:ℝ))*four.weightedGamma {0,2} (fun _ ↦ 1)) := by
  have h : four.gamma {0,2} = 1 := by
    norm_num [gamma,missing,four,gap,E,sum_insert,-sum_boole]
  rw [four.holeMoment_unit,four.weightedBeta_unit,four.weightedGamma_unit,h]
  norm_num [vertexMass]
  linarith only [ht,Nat.cast_nonneg (α := ℝ) (four.beta {0,2})]

theorem singleton (x : V) : ¬∃ L T, Proper {x} L T := by
  rintro ⟨L,T,⟨i,hi⟩,⟨j,hj⟩,hd,hu⟩
  have a := mem_union_left T hi
  have b := mem_union_right L hj
  rw [hu,mem_singleton] at a b
  exact disjoint_left.mp hd hi (by rwa [a,← b])

/-- Abstract alternatives for the affine cut test with γ/n = 10.
They demonstrate the logical failure of selecting separately at the ends. -/
def eitherTest (s : ℝ) := 5 ≤ s*10-(3*s-2)*10 ∨ 29 ≤ s*40-(3*s-2)*10

theorem separate_choices :
    eitherTest (173/246) ∧ eitherTest 1 ∧ ¬eitherTest (4/5) := by
  norm_num [eitherTest]

end IntervalChecks
