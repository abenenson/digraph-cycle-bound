module

import DigraphCycleBound.PengWuSum

/-! # The unabridged law, degenerate domains and a sharpness check -/

open Finset CycleBound CycleBound.Graph CycleBound.Graph.PengWu
open scoped Classical
noncomputable section
namespace PivotSumChecks

variable {V : Type*} (D : Graph V) (S : Finset V)

theorem original : Summed D S := summed D S

/-- The displayed sum of Peng and Wu, §4, p. 7, including the incident term. -/
theorem expanded :
    ∃ P : Law D S, (∑ i ∈ S, ∑ o ∈ P.outcomes i, P.weight i o *
      ((1+(Real.sqrt 22-4)/2)*(D.edges o.2 o.1 : ℝ)-
        ((D.missing o.2 o.1 : ℝ)+(D.count S i : ℝ)))) ≤
      -(1-(Real.sqrt 22-4)/2)*(∑ i ∈ S, (D.count S i : ℝ)) :=
  summed D S

theorem deterministic :
    ∃ L T : V → Finset V, (∀ i ∈ S, D.Flanks S i (L i) (T i)) ∧
      (∑ i ∈ S, (lam*(D.edges (T i) (L i) : ℝ) -
        ((D.missing (T i) (L i) : ℝ)+(D.count S i : ℝ)))) ≤
        -(1-mu)*(∑ i ∈ S, (D.count S i : ℝ)) :=
  Plain.family D S

theorem consequences (n : 2 ≤ S.card) :
    (D.beta S : ℝ) ≤ (slope-(4*slope-2)/(S.card : ℝ))*(D.gamma S : ℝ) ∧
    ∃ L T, Proper S L T ∧ (D.edges T L : ℝ) ≤
      slope*(D.missing T L : ℝ)-(3*slope-2)*(D.gamma S : ℝ)/S.card :=
  ⟨feedback D S n (summed D S) (uniform D S),binary D S n (summed D S)⟩

theorem empty_type (G : Graph Empty) : Summed G ∅ := summed G ∅

theorem singleton (i : V) :
    Summed D {i} ∧ ∀ P : Law D {i}, ∀ o ∈ P.outcomes i, o = (∅,∅) := by
  refine ⟨summed D _,?_⟩
  intro P o ho
  have e := (P.valid i (mem_singleton_self i) o ho).2.1
  simp only [erase_singleton,union_eq_empty] at e
  exact Prod.ext e.1 e.2

theorem support (P : Law D S) (i : V) (hi : i ∈ S) :
    ∃ o ∈ P.outcomes i, 0 < P.weight i o := by
  apply (sum_pos_iff_of_nonneg (P.nn i hi)).mp
  rw [P.total i hi]
  norm_num

theorem dummy (i : V) (z : V → ℝ) (h : D.sampleMass S z i = 0) (f : V × V → ℝ) :
    D.flankMean S z i f = f (i,i) ∧ ∀ j, D.hitRate S z i j = 0 := by
  simp [flankMean,hitRate,h]

theorem zero_prices (i : V) (hi : i ∈ S) :
    ∃ L T, D.Flanks S i L T ∧
      lam*D.prodEdges (fun _ ↦ 0) T L-D.prodHoles (fun _ ↦ 0) T L ≤
        D.outerMean S (fun _ ↦ 0) i (Plain.expected D S (fun _ ↦ 0)) :=
  Plain.rounded D S (fun _ ↦ 0) i (by simp) hi

theorem no_holes (h : D.gamma S = 0) :
    ∃ P : Law D S, (∑ i ∈ S, ∑ o ∈ P.outcomes i, P.weight i o *
      PengWu.score D S i o.1 o.2) ≤ 0 := by
  obtain ⟨P,hp⟩ := summed D S
  exact ⟨P,by simpa [incidents,h] using hp⟩

open FourCycle

/-- Every law costs at least the claimed right side on the four-cycle.
Thus neither strict inequality nor an additional positive saving is possible. -/
theorem four_lower (P : Law four vertices) :
    -(1-mu)*(∑ i ∈ vertices, (four.count vertices i : ℝ)) ≤
      ∑ i ∈ vertices, ∑ o ∈ P.outcomes i, P.weight i o *
        PengWu.score four vertices i o.1 o.2 := by
  have low (i : ℕ) (hi : i ∈ vertices) (o) (ho : o ∈ P.outcomes i) :
      mu-1 ≤ PengWu.score four vertices i o.1 o.2 := by
    have e := child_cost four vertices hi (P.valid i hi o ho) (uniform four vertices)
    rw [beta_eq,FourCycle.holes] at e
    push_cast at e
    have a := mul_le_mul_of_nonneg_left e Plain.signs.2.1.le
    rw [mul_add,← mul_assoc,mul_comm lam slope,PengWu.inverse] at a
    unfold PengWu.score
    linarith only [a,show lam = 1+mu from rfl]
  have row (i : ℕ) (hi : i ∈ vertices) : mu-1 ≤
      ∑ o ∈ P.outcomes i, P.weight i o*PengWu.score four vertices i o.1 o.2 := by
    have u := sum_le_sum fun o ho ↦ mul_le_mul_of_nonneg_left (low i hi o ho) (P.nn i hi o ho)
    rwa [← sum_mul,P.total i hi,one_mul] at u
  have u := sum_le_sum row
  rw [incidents,FourCycle.holes]
  rw [sum_const,nsmul_eq_mul,size] at u
  push_cast at *
  linarith only [u]

theorem sharp :
    ∃ P : Law four vertices, (∑ i ∈ vertices, ∑ o ∈ P.outcomes i, P.weight i o *
      PengWu.score four vertices i o.1 o.2) =
        -(1-mu)*(∑ i ∈ vertices, (four.count vertices i : ℝ)) := by
  obtain ⟨P,h⟩ := summed four vertices
  exact ⟨P,le_antisymm h (four_lower P)⟩

end PivotSumChecks
