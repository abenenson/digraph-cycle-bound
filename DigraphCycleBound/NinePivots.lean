module

public import DigraphCycleBound.Proof.FlankSample

@[expose] public section

/-! This file constructs the nine-vertex example in the sharpness proof of Lemma 7, Section 5.2.
At each of three independent pivots exactly one of seven samples hits both other pivots. Read
ConcentrationWitness.lean next to see why the factor 3/2 is necessary. -/

open Finset
open scoped Classical
noncomputable section
namespace CycleBound.Graph.Nine

/-- The three indices 0, 1 and 2 label the paper’s three pivots and their respective entry
vertices vᵢ and exit vertices wᵢ. -/
inductive Vertex
  | pivot (i : Fin 3)
  | entryV (i : Fin 3)
  | exitV (i : Fin 3)

open Vertex

/-- Each entry vᵢ leads through pivot i to exit wᵢ, while for j ≠ i the arcs run from j to vᵢ
and from wᵢ to both j and vⱼ. -/
def arc : Vertex → Vertex → Prop
  | entryV i, pivot j => i = j
  | pivot i, exitV j => i = j
  | pivot i, entryV j => i ≠ j
  | exitV i, pivot j => i ≠ j
  | exitV i, entryV j => i ≠ j
  | _, _ => False

/-- The arcs of the Lemma 7 example form an oriented graph with no directed triangle. -/
def graph : Graph Vertex where
  edge := arc
  asymm := by
    intro x y
    cases x <;> cases y <;> simp [arc] <;> grind
  triangle := by
    intro x y z
    cases x <;> cases y <;> cases z <;> simp [arc] <;> grind

/-- The set S for the sample counts contains the three pivots, all three entries and all three
exits. -/
def vertices : Finset Vertex :=
  {pivot 0,pivot 1,pivot 2,entryV 0,entryV 1,entryV 2,exitV 0,exitV 1,exitV 2}

/-- The three groups give nine distinct vertices in S. -/
theorem size : vertices.card = 9 := by
  norm_num [vertices]

/-- Every vertex belongs to S, so restricting paths and samples to S loses no candidates. -/
theorem covers (x : Vertex) : x ∈ vertices := by
  have three (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  cases x with
  | pivot i | entryV i | exitV i => rcases three i with rfl | rfl | rfl <;> simp [vertices]

variable {i j k : Fin 3}

/-- Each pair of distinct pivots is a hole, so both other pivots are nonneighbors at every
pivot. -/
theorem independent (h : i ≠ j) : graph.gap (pivot i) (pivot j) := by
  simp [gap,graph,arc,h]

/-- The only middles of two-step paths from pivot i to a different pivot j are the entry vⱼ and
the exit wᵢ. -/
theorem middle (h : i ≠ j) : graph.paths vertices (pivot i) (pivot j) = {entryV j,exitV i} := by
  ext x
  rw [paths,mem_filter,and_iff_right (covers x)]
  cases x <;> simp [graph,arc] <;> grind

/-- The samples at i that hit j form the two-by-two rectangle ℛᵢⱼ with rows vᵢ and wⱼ and
columns vⱼ and wᵢ. -/
theorem box (h : i ≠ j) :
    graph.rect vertices (pivot i) (pivot j) =
      ({entryV i,exitV j} : Finset Vertex) ×ˢ {entryV j,exitV i} := by
  rw [rect,middle h.symm,middle h]

/-- Only (vᵢ,wᵢ) hits both other pivots, giving the intersection mass Ξᵢ = 1 at unit prices. -/
theorem intersection (a : i ≠ j) (b : j ≠ k) (c : k ≠ i) :
    graph.rect vertices (pivot i) (pivot j) ∩ graph.rect vertices (pivot i) (pivot k) =
      {(entryV i,exitV i)} := by
  rw [box a,box c.symm]
  ext ⟨x,y⟩
  simp only [mem_inter,mem_product,mem_insert,mem_singleton,Prod.mk.injEq]
  grind

/-- The entry vᵢ and the other two exits wⱼ and wₖ supply the three possible first endpoints of
a sample at i. -/
theorem incoming (a : i ≠ j) (b : j ≠ k) (c : k ≠ i) (x : Vertex) :
    graph.edge x (pivot i) ↔ x ∈ ({entryV i,exitV j,exitV k} : Finset Vertex) := by
  cases x <;> simp [graph,arc]
  omega

/-- The exit wᵢ and the other two entries vⱼ and vₖ supply the three possible last endpoints of
a sample at i. -/
theorem outgoing (a : i ≠ j) (b : j ≠ k) (c : k ≠ i) (y : Vertex) :
    graph.edge (pivot i) y ↔ y ∈ ({exitV i,entryV j,entryV k} : Finset Vertex) := by
  cases y <;> simp [graph,arc] <;> omega

/-- The sample set 𝒢ᵢ consists of the holes in the three-by-three array of incoming and outgoing
endpoints at i. -/
theorem samples (a : i ≠ j) (b : j ≠ k) (c : k ≠ i) :
    graph.holes vertices (pivot i) =
      (({entryV i,exitV j,exitV k} : Finset Vertex) ×ˢ {exitV i,entryV j,entryV k}).filter
        (fun e ↦ graph.gap e.1 e.2) := by
  ext ⟨x,y⟩
  simp only [holes,mem_filter,mem_product,covers,true_and,incoming a b c,outgoing a b c]
  exact and_comm

/-- Removing the two adjacent pairs from the array leaves gᵢ = 7 samples at each pivot, the
denominator of the double-hit probability Jᵢ in Lemma 7. -/
theorem seven (a : i ≠ j) (b : j ≠ k) (c : k ≠ i) :
    (graph.holes vertices (pivot i)).card = 7 := by
  have count (A : Finset (Vertex × Vertex)) : A.card = ∑ _ ∈ A, (1:ℕ) := by simp
  rw [samples a b c,count]
  simp only [sum_filter,sum_product]
  norm_num [sum_insert,gap,graph,arc,a,b,c,a.symm,b.symm,c.symm,-sum_boole]
