module

import DigraphCycleBound.IndependentCertificate
import DigraphCycleBound.Concentration
import DigraphCycleBound.MajorityCertificate
import DigraphCycleBound.Proof.WeightedRecursion

/-! # Checking all three scales under explicit outer estimates and testing the constants -/

open CycleBound.Internal Finset
open CycleBound (Graph)
open CycleBound.Graph (Proper vertexMass)
open scoped Classical

namespace ScalarChecks

variable {V : Type*} (D : Graph V) (S : Finset V) (w : V → ℝ)

/-- Properness and the two different normalizations of the hole moment. -/
theorem primary_cut (hw : ∀ x ∈ S, 0 ≤ w x) (n : 2 ≤ S.card)
    (h : D.OuterEstimate S w .primary) :
    ∃ L T, Proper S L T ∧
      492*(∑ i ∈ S, w i)*D.prodEdges w T L +
        27*(∑ e ∈ D.orderedGaps S, w e.1^2*w e.2) ≤
        346*(∑ i ∈ S, w i)*D.prodHoles w T L := by
  obtain ⟨L,T,hp,e⟩ := D.scaled_cut_of_outer S w .primary hw n h
  refine ⟨L,T,hp,?_⟩
  rw [← D.moment_weighted]
  simp only [Scale.p,Scale.q,vertexMass] at e
  linarith only [e]

theorem comparison_cut (hw : ∀ x ∈ S, 0 ≤ w x) (n : 2 ≤ S.card)
    (h : D.OuterEstimate S w .comparison) :
    ∃ L T, Proper S L T ∧ 236*vertexMass S w*D.prodEdges w T L + 13*D.holeMoment S w ≤
      166*vertexMass S w*D.prodHoles w T L := by
  obtain ⟨L,T,hp,e⟩ := D.scaled_cut_of_outer S w .comparison hw n h
  refine ⟨L,T,hp,?_⟩
  simp only [Scale.p,Scale.q] at e
  linarith only [e]

theorem primary_deletion (hw : ∀ x ∈ S, 0 ≤ w x)
    (h : ∀ A ⊆ S, D.OuterEstimate A w .primary) :
    ∃ F, D.Feedback S F ∧
      246*vertexMass S w*(∑ e ∈ F, w e.1*w e.2)+100*D.holeMoment S w ≤
        173*vertexMass S w*D.weightedGamma S w := by
  obtain ⟨F,hf,he⟩ := D.weighted_minimum S w
  have b := (D.feedback_of_outer S w .primary hw h).2
  rw [← he] at b
  simp only [Scale.p,Scale.q,CycleBound.Graph.pairWeight] at b
  exact ⟨F,hf,by linarith only [b]⟩

theorem comparison_deletion (hw : ∀ x ∈ S, 0 ≤ w x)
    (h : ∀ A ⊆ S, D.OuterEstimate A w .comparison) :
    118*vertexMass S w*D.weightedBeta S w+48*D.holeMoment S w ≤
      83*vertexMass S w*D.weightedGamma S w := by
  have b := (D.feedback_of_outer S w .comparison hw h).2
  simp only [Scale.p,Scale.q] at b
  linarith only [b]

theorem plain_deletion (hw : ∀ x ∈ S, 0 ≤ w x)
    (h : ∀ A ⊆ S, D.OuterEstimate A w .plain) :
    14207*D.weightedBeta S w ≤ 10000*D.weightedGamma S w :=
  (D.feedback_of_outer S w .plain hw h).1

theorem unit_deletion (h : ∀ A ⊆ S, D.OuterEstimate A (fun _ ↦ (1:ℝ)) .primary) :
    246*(S.card : ℚ)*(D.beta S : ℚ)+200*D.gamma S ≤ 173*(S.card : ℚ)*D.gamma S :=
  D.unit_feedback_of_outer S h

/-- The independent estimate for the identity transfer uses no concentration hypothesis. -/
theorem plain_local {r s t u v w i j k x y z X Y Z : ℚ}
    (A : Pair r s t u x (-z) X) (B : Pair v t w r y (-x) Y)
    (C : Pair u w s v z (-y) Z)
    (I : Joint r s i) (J : Joint v t j) (L : Joint u w k) (mass : i+j+k ≤ 1) :
    independent .plain r s t u X i x (-z) + independent .plain v t w r Y j y (-x) +
      independent .plain u w s v Z k z (-y) < 0 := by
  simpa [request,Scale.fee] using
    independent_sum .plain A B C I J L mass (fun h ↦ (h rfl).elim)

theorem zero_prices (hn : 2 ≤ S.card) :
    ∃ L T, Proper S L T ∧ D.outerCost (fun _ ↦ (0:ℝ)) .primary L T = 0 :=
  D.zero_cut S _ .primary (by simp) hn (by simp [CycleBound.Graph.holeMoment])

theorem sharp_test :
    let i := (1:ℚ)/7
    2*(1-i) = 3*(1-(i+i+i)) ∧ ¬(1-i ≤ 7/5*(1-(i+i+i))) := by norm_num

theorem zero_raw :
    crossFloor (0:ℝ) 0 = 0 ∧ (bias (1:ℝ) 0)^2 = 1 ∧ weight (1:ℝ) 0 = 0 := by
  norm_num [crossFloor,bias,weight]

theorem variance_mutation : 1-Majority.hit^2 < 44/100 := by
  norm_num [Majority.hit,Scale.a]

theorem fee_mutation :
    let τ := Scale.primary
    τ.mu ℚ * (14/1000) - (full τ ℚ + 2*miss τ ℚ - 3/2) < 2*Scale.comparison.fee ℚ := by
  norm_num [full,miss,Scale.mu,Scale.lam,Scale.p,Scale.q,Scale.a,Scale.d,Scale.fee]

theorem wrong_reversal :
    let m := Scale.primary.mu ℚ
    1 < m*1*2^2 ∧ m*(1*2^2 + 2*1^2) < (1^2*2 + 2^2*1)/2 := by
  norm_num [Scale.mu,Scale.lam,Scale.p,Scale.q]

theorem chord_ends : Spread (0:ℚ) 0 1 ∧ Spread (1:ℚ) (-1) 0 := by
  norm_num [Spread]

/-- Counting the unit saving against H without halving it would fail. Even
an increase of one fails in each row. -/
theorem excess_primary :
    ¬ ∀ (G : Graph ℕ) (A : Finset ℕ) (z : ℕ → ℝ), 2 ≤ A.card → (∀ i ∈ A, 0 ≤ z i) →
      246*vertexMass A z*G.weightedBeta A z + 101*G.holeMoment A z ≤
        173*vertexMass A z*G.weightedGamma A z := by
  intro h
  have bad := CycleBound.Graph.weighted_primary_correction_le 101 h
  norm_num at bad

theorem excess_comparison :
    ¬ ∀ (G : Graph ℕ) (A : Finset ℕ) (z : ℕ → ℝ), 2 ≤ A.card → (∀ i ∈ A, 0 ≤ z i) →
      118*vertexMass A z*G.weightedBeta A z + 49*G.holeMoment A z ≤
        83*vertexMass A z*G.weightedGamma A z := by
  intro h
  have bad := CycleBound.Graph.weighted_comparison_correction_le 49 h
  norm_num at bad

theorem moment_limit (t c : ℝ)
    (h : ∀ (G : Graph ℕ) (A : Finset ℕ) (z : ℕ → ℝ), 2 ≤ A.card → (∀ i ∈ A, 0 ≤ z i) →
      (∑ i ∈ A, z i)*G.weightedBeta A z + c*(∑ e ∈ G.orderedGaps A, z e.1^2*z e.2) ≤
        t*(∑ i ∈ A, z i)*G.weightedGamma A z) :
    c ≤ 2*t-1 := by
  apply CycleBound.Graph.weighted_correction_le
  intro G A z hn hz
  rw [G.moment_weighted]
  exact h G A z hn hz

end ScalarChecks
