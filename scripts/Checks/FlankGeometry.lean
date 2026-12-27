module

import DigraphCycleBound.Headline
import DigraphCycleBound.ConcentrationWitness

/-! # Direct clients of the four primary bounds

Exercise the two unit feedback projections separately. The geometric
controls also cover empty inputs, zero masses and a sharp tie.
-/

open Finset
open CycleBound (Graph)
open CycleBound.Graph CycleBound.Internal
open scoped Classical
noncomputable section

namespace GeometryChecks

variable {V : Type*} (D : Graph V) (S : Finset V) (z : V → ℝ) (τ : Scale)

theorem inputs (hz : ∀ x ∈ S, 0 ≤ z x) :
    D.FlankBounds S z τ ∧ D.PivotInputs S z τ (D.flankJoint S z) :=
  ⟨D.flank_bounds S z τ hz,D.sampled_inputs S z τ hz⟩

theorem aggregate (hz : ∀ x ∈ S, 0 ≤ z x) :
    ∃ L T : V → Finset V, (∀ i ∈ S, D.Flanks S i (L i) (T i)) ∧
      (∑ i ∈ S, z i*(τ.lam ℝ*D.prodEdges z (T i) (L i) - D.prodHoles z (T i) (L i))) ≤
        τ.mu ℝ * D.holeMoment S z :=
  D.outer_of_flank_bounds S z τ hz (D.flank_bounds S z τ hz)

theorem spread (hz : ∀ x ∈ S, 0 ≤ z x) (i j k : V) :
    let δ := |D.pathBias S z i j - D.pathBias S z i k|
    4*δ ≤ (1-D.flankJoint S z i j k)*(2+3*δ) :=
  D.flank_spread S z i j k hz

theorem triple (hz : ∀ x ∈ S, 0 ≤ z x) (i j k : V) :
    0 ≤ D.jointDeficit S z i j k ∧ D.ConcentratesAtOne S z i j k (3/2) := by
  obtain ⟨m,h⟩ := D.flank_concentration S z i j k hz
  refine ⟨sub_nonneg.mpr m,?_⟩
  simp only [ConcentratesAtOne,jointDeficit]
  rcases h with a | a | a
  · exact Or.inl (by linarith only [a])
  · exact Or.inr (Or.inl (by linarith only [a]))
  exact Or.inr (Or.inr (by linarith only [a]))

theorem cut (hz : ∀ x ∈ S, 0 ≤ z x) (n : 2 ≤ S.card) :
    ∃ L T, Proper S L T ∧
      492*vertexMass S z*D.prodEdges z T L + 27*D.holeMoment S z ≤
        346*vertexMass S z*D.prodHoles z T L :=
  D.primary_weighted_cut S z hz n

theorem feedback (hz : ∀ x ∈ S, 0 ≤ z x) :
    246*D.weightedBeta S z ≤ 173*D.weightedGamma S z ∧
    246*vertexMass S z*D.weightedBeta S z + 100*D.holeMoment S z ≤
      173*vertexMass S z*D.weightedGamma S z :=
  D.primary_weighted_feedback S z hz

theorem unit_cut (n : 2 ≤ S.card) :
    ∃ L T, Proper S L T ∧
      246*(S.card : ℚ)*D.edges T L + 27*D.gamma S ≤ 173*(S.card : ℚ)*D.missing T L :=
  D.primary_unit_cut S n

theorem unit_uniform : 246*(D.beta S : ℚ) ≤ 173*D.gamma S :=
  (D.primary_unit_feedback S).1

theorem unit :
    246*(S.card : ℚ)*(D.beta S : ℚ)+200*D.gamma S ≤ 173*(S.card : ℚ)*D.gamma S :=
  (D.primary_unit_feedback S).2

theorem empty : D.OuterEstimate ∅ z τ := D.outer_estimate ∅ z τ (by simp)

theorem null (i : V) :
    let w := fun _ : V ↦ (0:ℚ)
    D.OuterEstimate S w τ ∧ D.flankJoint S w i i i = 0 ∧ D.pathBias S w i i = 0 := by
  refine ⟨D.outer_estimate S _ τ (by simp),?_⟩
  simp [flankJoint,pathBias,middleMass,CycleBound.Internal.bias]

def chain : Graph ℕ where
  edge x y := x+1 = y
  asymm := by intros; omega
  triangle := by intros; omega

theorem spread_edge :
    let A : Finset ℕ := {0,1,2,3,4}
    let w := fun _ : ℕ ↦ (1:ℚ)
    let δ := |chain.pathBias A w 2 4-chain.pathBias A w 2 0|
    let J := chain.flankJoint A w 2 4 0
    J = 0 ∧ δ = 2 ∧ 4*δ = (1-J)*(2+3*δ) ∧ ¬5*δ ≤ (1-J)*(2+3*δ) := by
  intro A w δ J
  have law := chain.flankJoint_law A w 2 4 0 (by simp [w])
  have hr : chain.hitRate A w 2 4 = 0 := by
    norm_num [hitRate,middleMass,paths,sum_filter,A,w,chain,sum_insert,-sum_boole]
  have hj : J = 0 := le_antisymm (law.onlyL.trans_eq hr) law.both
  have hd : δ = 2 := by
    norm_num [δ,pathBias,CycleBound.Internal.bias,middleMass,paths,A,w,chain,
      filter_insert,filter_singleton]
  norm_num [hj,hd]

open Nine Nine.Vertex

theorem scaled_tie (i j k : Fin 3) (a : i ≠ j) (b : j ≠ k) (d : k ≠ i) :
    let w := fun _ : Vertex ↦ (2:ℚ)
    graph.sampleMass vertices w (pivot i) = 28 ∧
    graph.flankMass vertices w (pivot i) (pivot j) (pivot k) = 4 ∧
    graph.flankJoint vertices w (pivot i) (pivot j) (pivot k) = 1/7 ∧
    graph.flankJoint vertices w (pivot i) (pivot j) (pivot k) ≠ 4/7 := by
  norm_num [flankJoint,flankMass,sampleMass,intersection a b d,seven a b d,sum_const,nsmul_eq_mul]

theorem no_stricter_factor :
    let w := fun _ : Vertex ↦ (1:ℝ)
    graph.ConcentratesAtOne vertices w (pivot 0) (pivot 1) (pivot 2) (3/2) ∧
    ¬graph.ConcentratesAtOne vertices w (pivot 0) (pivot 1) (pivot 2) (149/100) := by
  intro w
  refine ⟨(triple graph vertices w (by simp [w]) _ _ _).2,?_⟩
  rw [sharp_iff (by decide : (0:Fin 3) ≠ 1) (by decide : (1:Fin 3) ≠ 2) (by decide)]
  norm_num

end GeometryChecks
