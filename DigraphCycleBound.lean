module

public import DigraphCycleBound.Headline
public import DigraphCycleBound.Interpolation
public import DigraphCycleBound.CutInterval
public import DigraphCycleBound.OppositeSign
public import Mathlib.Combinatorics.Digraph.Basic

/-! This import gives the cut and feedback bounds of Theorems 1 and 2 and the interval bounds of
Theorem 10. For a Mathlib Digraph, primary_majority_cut_of_digraph gives the proper cut with
saving 109 and primary_feedback_of_digraph gives a single deletion set meeting both bounds. Use
ofDigraph for the other results. Read DigraphCycleBound/MajorityCut.lean next for
primary_majority_cut or DigraphCycleBound/Headline.lean for the product bounds and their unit
versions. At slopes from 173/246 to 1, weighted_feedback_at bounds the same minimum throughout
and weighted_cut_at selects a cut for the chosen slope. See Appendix H.2 for the statement
guide. -/

@[expose] public section

open Finset
open scoped Classical
namespace CycleBound.Graph

variable {V : Type*} (G : Digraph V)

/-- Asymmetry and the exclusion of directed triangles turn a Mathlib Digraph into the 3-free
graph of Section 1.2 with its arcs unchanged. -/
def ofDigraph (asym : ∀ {x y}, G.Adj x y → ¬ G.Adj y x)
    (noTri : ∀ {x y z}, G.Adj x y → G.Adj y z → ¬ G.Adj z x) : Graph V where
  edge := G.Adj
  asymm := asym
  triangle := noTri

variable (asym : ∀ {x y}, G.Adj x y → ¬ G.Adj y x)
  (noTri : ∀ {x y z}, G.Adj x y → G.Adj y z → ¬ G.Adj z x)

/-- The conversion preserves each arc in its original direction. -/
@[simp] theorem ofDigraph_edge (x y : V) :
    (ofDigraph G asym noTri).edge x y ↔ G.Adj x y :=
  Iff.rfl

include asym noTri in
/-- For a Mathlib Digraph on an induced set of at least two vertices, Theorem 1 gives a proper
cut with saving 109 in (1), counting arcs from T to L and halving the ordered hole count on S ×
S. -/
theorem primary_majority_cut_of_digraph (S : Finset V) (hn : 2 ≤ S.card) :
    let holes (A B : Finset V) : ℚ :=
      ∑ x ∈ A, ∑ y ∈ B, if x ≠ y ∧ ¬ G.Adj x y ∧ ¬ G.Adj y x then 1 else 0
    ∃ L T, Proper S L T ∧
      246 * (S.card : ℚ) * (∑ x ∈ T, ∑ y ∈ L, if G.Adj x y then (1 : ℚ) else 0) +
        109 * (holes S S / 2) ≤ 173 * (S.card : ℚ) * holes T L := by
  intro holes
  let D := ofDigraph G asym noTri
  have count (A B : Finset V) : D.missing A B = holes A B := by
    unfold missing holes
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    exact if_congr Iff.rfl rfl rfl
  obtain ⟨L, T, proper, bound⟩ := D.primary_majority_cut S hn
  rw [gamma, count, count] at bound
  exact ⟨L, T, proper, bound⟩

include asym noTri in
/-- At every order, one set of induced arcs in a Mathlib Digraph meets both bounds in (2) of
Theorem 1 and its deletion leaves no positive-length closed walk. -/
theorem primary_feedback_of_digraph (S : Finset V) :
    let E := (S ×ˢ S).filter (fun e ↦ G.Adj e.1 e.2)
    let γ : ℚ := (∑ x ∈ S, ∑ y ∈ S,
      if x ≠ y ∧ ¬ G.Adj x y ∧ ¬ G.Adj y x then (1 : ℚ) else 0) / 2
    ∃ F : Finset (V × V), F ⊆ E ∧
      (∀ x, ¬ Relation.TransGen (fun u v ↦ (u,v) ∈ E ∧ (u,v) ∉ F) x x) ∧
      246 * (F.card : ℚ) ≤ 173 * γ ∧
      246 * (S.card : ℚ) * (F.card : ℚ) + 200 * γ ≤ 173 * (S.card : ℚ) * γ := by
  intro E γ
  let D := ofDigraph G asym noTri
  have count : D.gamma S = γ := by
    unfold gamma missing γ
    refine congrArg (fun n : ℚ ↦ n / 2) ?_
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    exact if_congr Iff.rfl rfl rfl
  obtain ⟨F,⟨sub,acyclic⟩,size⟩ := D.minimum S
  have bounds := D.primary_unit_feedback S
  rw [← size,count] at bounds
  exact ⟨F,sub,acyclic,bounds⟩

end CycleBound.Graph
