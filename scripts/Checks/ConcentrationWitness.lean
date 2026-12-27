module

import DigraphCycleBound.ConcentrationWitness

/-! # Checking the nine-vertex example and the necessary concentration factor -/

open Finset
open CycleBound (Graph)
open CycleBound.Graph CycleBound.Graph.Nine CycleBound.Graph.Nine.Vertex
open scoped Classical
noncomputable section

namespace NineChecks

theorem concrete :
    let z := fun _ : Vertex ↦ (1:ℚ)
    let J := graph.flankJoint vertices z
    vertices.card = 9 ∧ pivot 0 ∈ vertices ∧ pivot 1 ∈ vertices ∧ pivot 2 ∈ vertices ∧
    graph.gap (pivot 0) (pivot 1) ∧ graph.gap (pivot 0) (pivot 2) ∧
    graph.gap (pivot 1) (pivot 2) ∧
    J (pivot 0) (pivot 1) (pivot 2) = 1/7 ∧
    J (pivot 1) (pivot 2) (pivot 0) = 1/7 ∧
    J (pivot 2) (pivot 0) (pivot 1) = 1/7 ∧
    1-(J (pivot 0) (pivot 1) (pivot 2) + J (pivot 1) (pivot 2) (pivot 0) +
      J (pivot 2) (pivot 0) (pivot 1)) = 4/7 := by
  have a : (0:Fin 3) ≠ 1 := by decide
  have b : (1:Fin 3) ≠ 2 := by decide
  have d : (2:Fin 3) ≠ 0 := by decide
  exact ⟨Nine.size,covers _,covers _,covers _,independent a,independent d.symm,independent b,
    rate ℚ a b d,rate ℚ b d a,rate ℚ d a b,deficit a b d⟩

theorem holes_and_hits (i j k : Fin 3) (a : i ≠ j) (b : j ≠ k) (d : k ≠ i) :
    let z := fun _ : Vertex ↦ (1:ℚ)
    let R := graph.hitRate vertices z (pivot i)
    let J := graph.flankJoint vertices z (pivot i) (pivot j) (pivot k)
    graph.sampleMass vertices z (pivot i) ≠ 9 ∧
    R (pivot j) = 4/7 ∧ R (pivot k) = 4/7 ∧ J ≠ 1/9 ∧ J ≠ R (pivot j)*R (pivot k) := by
  dsimp only
  rw [rate ℚ a b d]
  norm_num [hitRate,middleMass,middle a,middle a.symm,middle d,middle d.symm,mass ℚ a b d]

theorem tight (i j k : Fin 3) (a : i ≠ j) (b : j ≠ k) (d : k ≠ i) :
    let z := fun _ : Vertex ↦ (1:ℝ)
    let J := graph.flankJoint vertices z
    let ε := 1-(J (pivot i) (pivot j) (pivot k) + J (pivot j) (pivot k) (pivot i) +
      J (pivot k) (pivot i) (pivot j))
    0 < ε ∧ 1-J (pivot i) (pivot j) (pivot k) = (3/2)*ε ∧
      ¬graph.ConcentratesAtOne vertices z (pivot i) (pivot j) (pivot k) (149/100) := by
  refine ⟨?_,saturated a b d,?_⟩
  · change 0 < graph.jointDeficit vertices (fun _ ↦ (1:ℝ)) (pivot i) (pivot j) (pivot k)
    rw [deficit a b d]
    norm_num
  rw [sharp_iff a b d]
  norm_num

theorem uniform (c : ℝ)
    (h : ∀ (V : Type) [Fintype V] (D : Graph V) (S : Finset V) (z : V → ℝ),
      (∀ x ∈ S, 0 ≤ z x) → ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S,
      D.gap i j → D.gap i k → D.gap j k →
      let J := D.flankJoint S z
      let ε := 1-(J i j k + J j k i + J k i j)
      1-J i j k ≤ c*ε ∨ 1-J j k i ≤ c*ε ∨ 1-J k i j ≤ c*ε) :
    3/2 ≤ c := by
  apply concentration_factor_ge
  intro V inst D S
  exact h V D S (fun _ ↦ 1) (by simp)

end NineChecks
