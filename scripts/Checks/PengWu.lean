module

import DigraphCycleBound.PengWu

/-! # Both conditional implications and a law on an edgeless graph -/

open Finset CycleBound CycleBound.Graph CycleBound.Graph.PengWu
open scoped Classical

namespace PengWuChecks

variable {V : Type*} (D : Graph V) (S : Finset V)

/-- The binary conclusion needs only the external pivot sum. -/
theorem cut (n : 2 ≤ S.card) (P : Law D S)
    (hs : (∑ i ∈ S, ∑ o ∈ P.outcomes i, P.weight i o *
      ((1+(Real.sqrt 22-4)/2)*(D.edges o.2 o.1 : ℝ)-
        ((D.missing o.2 o.1 : ℝ)+(D.count S i : ℝ)))) ≤
      -(1-(Real.sqrt 22-4)/2)*(∑ i ∈ S, (D.count S i : ℝ))) :
    ∃ L T, Proper S L T ∧ (D.edges T L : ℝ) ≤
      (2+Real.sqrt 22)/9*(D.missing T L : ℝ)-
        (3*((2+Real.sqrt 22)/9)-2)*(D.gamma S : ℝ)/S.card :=
  binary D S n ⟨P,hs⟩

theorem deletion (n : 2 ≤ S.card) (hs : Summed D S)
    (hu : ∀ A ⊂ S, (D.beta A : ℝ) ≤ (2+Real.sqrt 22)/9*(D.gamma A : ℝ)) :
    (D.beta S : ℝ) ≤
      ((2+Real.sqrt 22)/9-(4*((2+Real.sqrt 22)/9)-2)/(S.card : ℝ))*(D.gamma S : ℝ) :=
  feedback D S n hs hu

def emptyGraph : Graph ℕ where
  edge := fun _ _ ↦ False
  asymm := by simp
  triangle := by simp

/-- The only outcome puts everyone except the pivot on the left.
The binary extraction must still find a proper cut. -/
theorem example_inputs (A : Finset ℕ) : Summed emptyGraph A ∧ Uniform emptyGraph A := by
  let P : Law emptyGraph A := {
    outcomes := fun i ↦ {(A.erase i,∅)}
    weight := fun _ _ ↦ 1
    valid := by
      intro i _ o ho
      obtain rfl := mem_singleton.mp ho
      refine ⟨by simp,?_,by simp [emptyGraph],by simp⟩
      ext x
      simp
    nn := by intros; norm_num
    total := by intros; simp }
  constructor
  · refine ⟨P,?_⟩
    have h : 0 ≤ mu := by
      have e := slope_gt
      unfold slope at e
      unfold mu
      linarith only [e]
    have s : 0 ≤ ∑ i ∈ A, (emptyGraph.count A i : ℝ) := by
      apply sum_nonneg
      intro i _
      have e : 0 ≤ emptyGraph.count A i := by
        unfold CycleBound.Graph.count
        exact sum_nonneg fun _ _ ↦ by split <;> norm_num
      exact_mod_cast e
    simp only [P,sum_singleton,one_mul,PengWu.score,edges,missing,sum_empty,
      Rat.cast_zero,mul_zero,zero_add,zero_sub,sum_neg_distrib]
    linarith only [mul_nonneg h s]
  intro B _
  have hb : emptyGraph.beta B = 0 := by
    obtain ⟨F,hf,he⟩ := emptyGraph.minimum B
    have e : F = ∅ := eq_empty_of_forall_notMem fun _ hx ↦ (mem_filter.mp (hf.1 hx)).2
    rw [← he,e,card_empty]
  have hg : 0 ≤ emptyGraph.gamma B := div_nonneg (emptyGraph.missing_nn B B) (by norm_num)
  rw [hb,Nat.cast_zero]
  exact mul_nonneg PengWu.positive.le (by exact_mod_cast hg)

theorem pair :
    ∃ L T, Proper ({0,1} : Finset ℕ) L T ∧ (emptyGraph.edges T L : ℝ) ≤
      slope*(emptyGraph.missing T L : ℝ)-
        (3*slope-2)*(emptyGraph.gamma {0,1} : ℝ)/2 := by
  have h : ({0,1} : Finset ℕ).card = 2 := by norm_num
  have e := binary emptyGraph {0,1} h.ge (example_inputs _).1
  rw [h] at e
  push_cast at e
  exact e

theorem all_children : ∀ A ⊂ S, (D.beta A : ℝ) ≤
    (2+Real.sqrt 22)/9*(D.gamma A : ℝ) :=
  PengWu.uniform D S

theorem summed_only (n : 2 ≤ S.card) (hs : Summed D S) :
    (D.beta S : ℝ) ≤
      ((2+Real.sqrt 22)/9-(4*((2+Real.sqrt 22)/9)-2)/(S.card : ℝ))*(D.gamma S : ℝ) :=
  feedback_of_summed D S n hs

theorem direct (n : 2 ≤ S.card) :
    (D.beta S : ℝ) ≤
      ((2+Real.sqrt 22)/9-(4*((2+Real.sqrt 22)/9)-2)/(S.card : ℝ))*(D.gamma S : ℝ) ∧
    ∃ L T, Proper S L T ∧ (D.edges T L : ℝ) ≤
      (2+Real.sqrt 22)/9*(D.missing T L : ℝ)-
        (3*((2+Real.sqrt 22)/9)-2)*(D.gamma S : ℝ)/S.card :=
  ⟨feedback_unconditional D S n,binary_unconditional D S n⟩

end PengWuChecks
