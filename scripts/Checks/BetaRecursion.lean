module

import DigraphCycleBound.BetaRecursion

/-! # Feedback recursion on an arbitrary induced set and a directed pair -/

open Finset CycleBound CycleBound.Graph
open scoped Classical
noncomputable section
namespace BetaChecks

variable {V : Type*} (D : Graph V) (S : Finset V)

theorem upper {L T : Finset V} (hp : Proper S L T) :
    (D.beta S : ℚ) ≤ D.edges T L + (D.beta L : ℚ) + (D.beta T : ℚ) :=
  D.beta_le_cut S hp

theorem lower (hn : 2 ≤ S.card) :
    ∃ L T, Proper S L T ∧ D.edges T L + (D.beta L : ℚ) + (D.beta T : ℚ) ≤ (D.beta S : ℚ) := by
  obtain ⟨x,_,hp,h⟩ := D.exists_cut_le_beta S hn
  exact ⟨{x},S.erase x,hp,h⟩

theorem attained (hn : 2 ≤ S.card) :
    ∃ L T, Proper S L T ∧ (D.beta S : ℚ) = D.edges T L + (D.beta L : ℚ) + (D.beta T : ℚ) :=
  D.beta_cut_attained S hn

theorem recursion (hn : 2 ≤ S.card) :
    IsLeast {c : ℚ | ∃ L T, Proper S L T ∧
      c = D.edges T L + (D.beta L : ℚ) + (D.beta T : ℚ)} (D.beta S : ℚ) :=
  D.beta_cut_minimum S hn

/-- At the smallest admissible order, reversing a correct cut can cost one. -/
theorem orientation :
    Proper ({0,1} : Finset ℕ) {1} {0} ∧
    FourCycle.four.edges {0} {1} = 1 ∧ FourCycle.four.edges {1} {0} = 0 ∧
    (FourCycle.four.beta {0,1} : ℚ) <
      FourCycle.four.edges {0} {1} + FourCycle.four.beta {1} + FourCycle.four.beta {0} := by
  have hp : Proper ({0,1} : Finset ℕ) {0} {1} := by
    refine ⟨singleton_nonempty _,singleton_nonempty _,by simp,?_⟩
    ext x
    simp
  have a : FourCycle.four.edges {0} {1} = 1 := by norm_num [edges,FourCycle.four,FourCycle.E]
  have b : FourCycle.four.edges {1} {0} = 0 := by norm_num [edges,FourCycle.four,FourCycle.E]
  have le := FourCycle.four.beta_le_cut {0,1} hp
  obtain ⟨hl,ht,hd,_⟩ := hp
  refine ⟨⟨ht,hl,hd.symm,?_⟩,a,b,?_⟩
  · ext x
    simp [or_comm]
  rw [b] at le
  rw [a]
  linarith only [le]

end BetaChecks
