module

public import DigraphCycleBound.NinePivots

@[expose] public section

/-! This file proves the sharpness claim of Lemma 7 in Section 5.2. On the nine-vertex example
each pivot has double-hit probability 1/7, so even the best choice needs factor 3/2. Read
Proof/FlankConcentration.lean next for the bound at a pivot of largest intersection mass. -/

open Finset
open scoped Classical
noncomputable section
namespace CycleBound.Graph

variable {V K : Type*} [Field K]

/-- The deficit ε in Section 4.2 measures how far the three cyclic double-hit probabilities Jᵢ,
Jⱼ and Jₖ together fall short of one. -/
def jointDeficit (D : Graph V) (S : Finset V) (z : V → K) (i j k : V) :=
  1 - (D.flankJoint S z i j k + D.flankJoint S z j k i + D.flankJoint S z k i j)

/-- This tests whether at least one of the three pivots has double-hit probability within cε of
one, allowing any pivot in the sharpness test for Lemma 7. -/
def ConcentratesAtOne [LE K] (D : Graph V) (S : Finset V) (z : V → K) (i j k : V) (c : K) :=
  let ε := D.jointDeficit S z i j k
  1-D.flankJoint S z i j k ≤ c*ε ∨
  1-D.flankJoint S z j k i ≤ c*ε ∨
  1-D.flankJoint S z k i j ≤ c*ε

namespace Nine
open Vertex

variable {i j k : Fin 3}

/-- At each of the three independent pivots in the example of Lemma 7, seven open paths give the
unit sample mass gᵢ = 7. -/
theorem mass (K : Type*) [Field K] (a : i ≠ j) (b : j ≠ k) (d : k ≠ i) :
    graph.sampleMass vertices (fun _ ↦ (1:K)) (pivot i) = 7 := by
  simp only [sampleMass,mul_one,sum_const,nsmul_eq_mul,seven a b d]
  norm_num

/-- Only one of the seven samples hits both rectangles, giving Jᵢ = 1/7 at each pivot in Lemma
7. -/
theorem rate (K : Type*) [Field K] (a : i ≠ j) (b : j ≠ k) (d : k ≠ i) :
    graph.flankJoint vertices (fun _ ↦ (1:K)) (pivot i) (pivot j) (pivot k) = 1/7 := by
  rw [flankJoint,intersection a b d,mass K a b d,sum_singleton,mul_one]

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- The three double-hit rates on the nine-vertex example sum to 3/7, leaving a deficit ε of
4/7. -/
theorem deficit (a : i ≠ j) (b : j ≠ k) (d : k ≠ i) :
    graph.jointDeficit vertices (fun _ ↦ (1:K)) (pivot i) (pivot j) (pivot k) = 4/7 := by
  rw [jointDeficit,rate K a b d,rate K b d a,rate K d a b]
  norm_num

/-- Each pivot falls short of double-hit probability one by 6/7, exactly 3/2 times the deficit ε
in Lemma 7. -/
theorem saturated (a : i ≠ j) (b : j ≠ k) (d : k ≠ i) :
    let z := fun _ : Vertex ↦ (1:K)
    1-graph.flankJoint vertices z (pivot i) (pivot j) (pivot k) =
      (3/2)*graph.jointDeficit vertices z (pivot i) (pivot j) (pivot k) := by
  dsimp only
  rw [rate K a b d,deficit a b d]
  norm_num

/-- Since all three pivots have the same shortfall, choosing any one of them meets the
concentration test on this example exactly when c is at least 3/2. -/
theorem sharp_iff (a : i ≠ j) (b : j ≠ k) (d : k ≠ i) (c : K) :
    graph.ConcentratesAtOne vertices (fun _ ↦ 1) (pivot i) (pivot j) (pivot k) c ↔
      3/2 ≤ c := by
  simp only [ConcentratesAtOne,deficit a b d,rate K a b d,rate K b d a,rate K d a b,
    or_self]
  constructor <;> intro h <;> linarith only [h]

/-- The sharpness part of Lemma 7 follows by applying any universal concentration bound for
independent triples with unit masses to the three pivots of this graph. -/
theorem concentration_factor_ge (c : K)
    (h : ∀ (U : Type) [Fintype U] (D : Graph U) (S : Finset U), ∀ x ∈ S, ∀ y ∈ S, ∀ t ∈ S,
      D.gap x y → D.gap x t → D.gap y t →
      D.ConcentratesAtOne S (fun _ ↦ 1) x y t c) :
    3/2 ≤ c := by
  let : Fintype Vertex := ⟨vertices,covers⟩
  have a : (0:Fin 3) ≠ 1 := by decide
  have b : (1:Fin 3) ≠ 2 := by decide
  have d : (2:Fin 3) ≠ 0 := by decide
  exact (sharp_iff a b d c).mp
    (h Vertex graph vertices _ (covers _) _ (covers _) _ (covers _)
      (independent a) (independent d.symm) (independent b))
