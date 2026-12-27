module

public import DigraphCycleBound.FlankEstimate

@[expose] public section

/-! This file proves the product bounds of Theorem 2, their unit versions including the feedback
bounds of Theorem 1, and Proposition 4 without transfer. Cuts require at least two vertices and
feedback holds at every order, including zero total mass. Read OppositeSign.lean next for the
first improvement on the fair unit cut in Appendix C. -/

open Finset
open scoped Classical
noncomputable section
namespace CycleBound.Graph

variable {V : Type*} (D : Graph V) (S : Finset V) (z : V → ℝ)

/-- Theorem 2, equation (3), gives a proper cut on at least two vertices with a saving of 27H
from the price allowed for backward arcs after scaling by 492W. -/
theorem primary_weighted_cut (hz : ∀ x ∈ S, 0 ≤ z x) (n : 2 ≤ S.card) :
    ∃ L T, Proper S L T ∧
      492*vertexMass S z*D.prodEdges z T L + 27*D.holeMoment S z ≤
        346*vertexMass S z*D.prodHoles z T L := by
  obtain ⟨L,T,hp,h⟩ := D.scaled_cut_of_outer S z .primary hz n (D.outer_estimate S z .primary hz)
  simp only [Internal.Scale.p,Internal.Scale.q] at h
  exact ⟨L,T,hp,by linarith only [h]⟩

/-- Theorem 2, equation (4), bounds the minimum feedback price by 173/246 of the hole price and
saves a further 100H after scaling by 246W. -/
theorem primary_weighted_feedback (hz : ∀ x ∈ S, 0 ≤ z x) :
    246*D.weightedBeta S z ≤ 173*D.weightedGamma S z ∧
    246*vertexMass S z*D.weightedBeta S z + 100*D.holeMoment S z ≤
      173*vertexMass S z*D.weightedGamma S z := by
  obtain ⟨h,b⟩ := D.feedback_of_outer S z .primary hz
    (fun A hs ↦ D.outer_estimate A z .primary (fun x hx ↦ hz x (hs hx)))
  simp only [Internal.Scale.p,Internal.Scale.q] at h b
  exact ⟨h,by linarith only [b]⟩

/-- With unit masses H is twice the hole count, so the fair cut of Theorem 2 gives numerator 27
in Proposition 12, before majority placement gives 109 in Theorem 1. -/
theorem primary_unit_cut (n : 2 ≤ S.card) :
    ∃ L T, Proper S L T ∧
      246*(S.card : ℚ)*D.edges T L + 27*D.gamma S ≤ 173*(S.card : ℚ)*D.missing T L := by
  obtain ⟨L,T,hp,h⟩ := D.scaled_cut_of_outer S (fun _ ↦ (1:ℚ)) .primary (by simp) n
    (D.outer_estimate S _ .primary (by simp))
  refine ⟨L,T,hp,?_⟩
  rw [D.moment_unit] at h
  simp only [Internal.Scale.p,Internal.Scale.q,vertexMass,sum_const,nsmul_eq_mul,
    prodEdges,prodHoles,mul_one] at h
  unfold edges missing
  linarith only [h]

/-- Theorem 1, equation (2), bounds the minimum number of arc deletions by 173/246 of the hole
count and gives the finite correction with numerator 200 at every order. -/
theorem primary_unit_feedback :
    246*(D.beta S : ℚ) ≤ 173*D.gamma S ∧
    246*(S.card : ℚ)*(D.beta S : ℚ) + 200*D.gamma S ≤ 173*(S.card : ℚ)*D.gamma S := by
  refine ⟨?_,D.unit_feedback_of_outer S (fun A _ ↦ D.outer_estimate A _ .primary (by simp))⟩
  have h := (D.primary_weighted_feedback S (fun _ ↦ 1) (by simp)).1
  rw [D.weightedBeta_unit,D.weightedGamma_unit] at h
  exact_mod_cast h

/-- Proposition 4 gives a proper product cut at slope 10000/14207 without transfer, with
numerator 1586 on the hole moment H of the whole set. -/
theorem plain_weighted_cut (hz : ∀ i ∈ S, 0 ≤ z i) (hn : 2 ≤ S.card) :
    ∃ L T, Proper S L T ∧ 28414*vertexMass S z*D.prodEdges z T L + 1586*D.holeMoment S z ≤
      20000*vertexMass S z*D.prodHoles z T L := by
  obtain ⟨L,T,f,h⟩ := D.scaled_cut_of_outer S z .plain hz hn (D.outer_estimate S z .plain hz)
  simp only [Internal.Scale.p,Internal.Scale.q] at h
  exact ⟨L,T,f,by linarith only [h]⟩

/-- Proposition 4 bounds the minimum feedback price at slope 10000/14207 without transfer and
gives the finite correction with numerator 5793 on H. -/
theorem plain_weighted_feedback (hz : ∀ i ∈ S, 0 ≤ z i) :
    14207*D.weightedBeta S z ≤ 10000*D.weightedGamma S z ∧
    14207*vertexMass S z*D.weightedBeta S z + 5793*D.holeMoment S z ≤
      10000*vertexMass S z*D.weightedGamma S z := by
  obtain ⟨a,b⟩ := D.feedback_of_outer S z .plain hz
    (fun A h ↦ D.outer_estimate A z .plain (fun x hx ↦ hz x (h hx)))
  simp only [Internal.Scale.p,Internal.Scale.q] at a b
  exact ⟨a,by linarith only [b]⟩

end CycleBound.Graph
