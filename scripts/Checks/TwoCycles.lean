module

import DigraphCycleBound.TwoCycles

/-! # Consumers of the separation between singleton splits and optimal deletion -/

open Finset CycleBound CycleBound.Graph CycleBound.Graph.OrderedCycles
open CycleBound.Internal (Scale)
open scoped Classical
noncomputable section
namespace TwoCycleChecks

variable {i : Vertex} {L T : Finset Vertex}

theorem forced (hf : graph.Flanks (vertices 2) i L T) :
    (∀ x ∈ vertices 2, x.1 < i.1 → x ∈ L) ∧ (∀ x ∈ vertices 2, i.1 < x.1 → x ∈ T) :=
  TwoCycles.forced_layers hf

theorem choices (hi : i ∈ vertices 2) :
    ∃ b ∈ vertices 2, graph.gap i b ∧
      (∃ A B, graph.Flanks (vertices 2) i A B ∧ b ∈ A) ∧
      (∃ A B, graph.Flanks (vertices 2) i A B ∧ b ∈ B) :=
  TwoCycles.both_placements hi

theorem counts_at (hi : i ∈ vertices 2) (hf : graph.Flanks (vertices 2) i L T) :
    graph.edges T L = 1 ∧ graph.missing T L + graph.count (vertices 2) i = 2 := by
  obtain ⟨e,u,h⟩ := TwoCycles.split_counts hi hf
  exact ⟨e,by norm_num [u,h]⟩

theorem unit_split (hi : i ∈ vertices 2) (hf : graph.Flanks (vertices 2) i L T) :
    246*((vertices 2).card : ℚ)*graph.edges T L + 200*graph.gamma (vertices 2) =
      173*((vertices 2).card : ℚ)*(graph.missing T L+graph.count (vertices 2) i) := by
  simpa only [show (4:ℚ)*173-2*246 = 200 by norm_num] using
    TwoCycles.unit_split_eq 173 246 hi hf

theorem optimal :
    graph.beta (vertices 2) = 2 ∧ graph.gamma (vertices 2) = 4 ∧
    ∃ F, graph.Feedback (vertices 2) F ∧ F.card = 2 ∧
      ∀ E, graph.Feedback (vertices 2) E → F.card ≤ E.card := by
  obtain ⟨F,hf,hc⟩ := graph.minimum (vertices 2)
  refine ⟨TwoCycles.beta_eq,TwoCycles.gamma_eq,F,hf,hc.trans TwoCycles.beta_eq,?_⟩
  intro E he
  rw [hc]
  exact Nat.sInf_le ⟨_,he,rfl⟩

theorem unit_strict :
    246*((vertices 2).card : ℚ)*(graph.beta (vertices 2) : ℚ)+200*graph.gamma (vertices 2) <
      173*((vertices 2).card : ℚ)*graph.gamma (vertices 2) ∧
    246*(graph.beta (vertices 2) : ℚ) < 173*graph.gamma (vertices 2) :=
  TwoCycles.feedback_strict

/-- At any of the three scales the same graph separates the two conclusions. -/
theorem separation (τ : Scale) (hi : i ∈ vertices 2) (hf : graph.Flanks (vertices 2) i L T) :
    let z := fun _ : Vertex ↦ (1:ℝ)
    vertexMass (vertices 2) z = 8 ∧ graph.holeMoment (vertices 2) z = 8 ∧
    graph.weightedBeta (vertices 2) z = 2 ∧ graph.weightedGamma (vertices 2) z = 4 ∧
    τ.q ℝ*vertexMass (vertices 2) z*graph.prodEdges z T L +
        (2*τ.p ℝ-τ.q ℝ)*graph.holeMoment (vertices 2) z =
      τ.p ℝ*vertexMass (vertices 2) z*(graph.prodHoles z T L+graph.incidentMass (vertices 2) z i) ∧
    τ.q ℝ*vertexMass (vertices 2) z*graph.weightedBeta (vertices 2) z +
        (2*τ.p ℝ-τ.q ℝ)*graph.holeMoment (vertices 2) z <
      τ.p ℝ*vertexMass (vertices 2) z*graph.weightedGamma (vertices 2) z := by
  obtain ⟨w,h,b,g⟩ := TwoCycles.prices
  exact ⟨w,h,b,g,TwoCycles.split_eq (τ.p ℝ) (τ.q ℝ) hi hf,TwoCycles.strict_minimum τ⟩

end TwoCycleChecks
