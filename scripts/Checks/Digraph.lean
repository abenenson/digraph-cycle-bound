module

import DigraphCycleBound

/-! # Mathlib digraphs through the root import -/

open Finset CycleBound.Graph
open scoped Classical
noncomputable section
namespace DigraphChecks

variable {V : Type*} (G : Digraph V)

def arcs (A B : Finset V) : ℚ :=
  ∑ x ∈ A, ∑ y ∈ B, if G.Adj x y then 1 else 0

def holes (A B : Finset V) : ℚ :=
  ∑ x ∈ A, ∑ y ∈ B, if x ≠ y ∧ ¬ G.Adj x y ∧ ¬ G.Adj y x then 1 else 0

variable (asym : ∀ {x y}, G.Adj x y → ¬ G.Adj y x)
  (noTri : ∀ {x y z}, G.Adj x y → G.Adj y z → ¬ G.Adj z x)

theorem relation : (ofDigraph G asym noTri).edge = G.Adj := rfl

include asym noTri in
theorem cut (S : Finset V) (hn : 2 ≤ S.card) :
    ∃ L T : Finset V, L.Nonempty ∧ T.Nonempty ∧ Disjoint L T ∧ L ∪ T = S ∧
      246 * (S.card : ℚ) * arcs G T L + 109 * (holes G S S / 2) ≤
        173 * (S.card : ℚ) * holes G T L := by
  obtain ⟨L, T, ⟨hl, ht, hd, hu⟩, h⟩ := primary_majority_cut_of_digraph G asym noTri S hn
  exact ⟨L, T, hl, ht, hd, hu, h⟩

include asym noTri in
/-- The root import gives a single deletion witness, even for small orders. -/
theorem feedback (S : Finset V) :
    let E := (S ×ˢ S).filter (fun e ↦ G.Adj e.1 e.2)
    ∃ F : Finset (V × V), F ⊆ E ∧
      (∀ x, ¬ Relation.TransGen (fun u v ↦ (u,v) ∈ E ∧ (u,v) ∉ F) x x) ∧
      246 * (F.card : ℚ) ≤ 173 * (holes G S S / 2) ∧
      246 * (S.card : ℚ) * (F.card : ℚ) + 200 * (holes G S S / 2) ≤
        173 * (S.card : ℚ) * (holes G S S / 2) :=
  primary_feedback_of_digraph G asym noTri S

def path : Digraph ℕ where
  Adj x y := y = x + 1

/-- On 0 → 1 → 2, the single missing pair contributes the full saving. -/
theorem path_cut :
    ∃ L T, Proper {0, 1, 2} L T ∧
      246 * 3 * arcs path T L + 109 ≤ 173 * 3 * holes path T L := by
  obtain ⟨L, T, hp, h⟩ := primary_majority_cut_of_digraph path
    (by intro x y; change y = x + 1 → x ≠ y + 1; omega)
    (by intro x y z; change y = x + 1 → z = y + 1 → x ≠ z + 1; omega)
    {0, 1, 2} (by decide)
  refine ⟨L, T, hp, ?_⟩
  have hc : ({0, 1, 2} : Finset ℕ).card = 3 := by decide
  have hh : holes path {0, 1, 2} {0, 1, 2} = 2 := by
    norm_num [holes, path, sum_insert, -sum_boole]
  change 246 * (({0, 1, 2} : Finset ℕ).card : ℚ) * arcs path T L +
    109 * (holes path {0, 1, 2} {0, 1, 2} / 2) ≤
    173 * (({0, 1, 2} : Finset ℕ).card : ℚ) * holes path T L at h
  rw [hc, hh] at h
  norm_num at h ⊢
  exact h

/-- Reversing the two blocks changes the arc count but preserves the crossing hole. -/
theorem orientation :
    arcs path {1, 2} {0} = 0 ∧ arcs path {0} {1, 2} = 1 ∧
    holes path {1, 2} {0} = 1 ∧ holes path {0} {1, 2} = 1 ∧
    holes path {0} {0} = 0 ∧ holes path {1} {0} = 0 := by
  norm_num [arcs, holes, path, sum_insert, -sum_boole]

theorem loop_fails : ¬ (∀ x y, (⊤ : Digraph ℕ).Adj x y → ¬ (⊤ : Digraph ℕ).Adj y x) :=
  fun h ↦ h 0 0 trivial trivial

def digon : Digraph ℕ where
  Adj x y := (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)

theorem digon_fails :
    (∀ x y z, digon.Adj x y → digon.Adj y z → ¬ digon.Adj z x) ∧
    ¬ (∀ x y, digon.Adj x y → ¬ digon.Adj y x) := by
  simp only [digon]
  constructor
  · intro x y z; omega
  · exact fun h ↦ h 0 1 (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)

def triangle : Digraph ℕ where
  Adj x y := (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 0)

theorem triangle_fails :
    (∀ x y, triangle.Adj x y → ¬ triangle.Adj y x) ∧
    ¬ (∀ x y z, triangle.Adj x y → triangle.Adj y z → ¬ triangle.Adj z x) := by
  simp only [triangle]
  constructor
  · intro x y; omega
  · intro h
    have := h 0 1 2
    omega

theorem singleton_fails : ¬ 2 ≤ ({0} : Finset ℕ).card := by decide

def cycle4 : Digraph ℕ where
  Adj x y := (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 0)

/-- On the directed four-cycle, any valid feedback arc set is nonempty. -/
theorem cycle4_feedback :
    let S : Finset ℕ := {0, 1, 2, 3}
    let E := (S ×ˢ S).filter (fun e ↦ cycle4.Adj e.1 e.2)
    ∃ F : Finset (ℕ × ℕ), F ⊆ E ∧ F.Nonempty ∧
      (∀ x, ¬ Relation.TransGen (fun u v ↦ (u,v) ∈ E ∧ (u,v) ∉ F) x x) ∧
      246 * (F.card : ℚ) ≤ 173 * (holes cycle4 S S / 2) ∧
      246 * (S.card : ℚ) * (F.card : ℚ) + 200 * (holes cycle4 S S / 2) ≤
        173 * (S.card : ℚ) * (holes cycle4 S S / 2) := by
  have asym : ∀ {x y}, cycle4.Adj x y → ¬ cycle4.Adj y x := by
    intro x y; simp only [cycle4]; omega
  have noTri : ∀ {x y z}, cycle4.Adj x y → cycle4.Adj y z → ¬ cycle4.Adj z x := by
    intro x y z; simp only [cycle4]; omega
  obtain ⟨F, hsub, hacyc, h1, h2⟩ := primary_feedback_of_digraph cycle4 asym noTri {0, 1, 2, 3}
  have hne : F.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    subst hemp
    let R : ℕ → ℕ → Prop := fun u v ↦
      (u, v) ∈ (({0, 1, 2, 3} : Finset ℕ) ×ˢ ({0, 1, 2, 3} : Finset ℕ)).filter
        (fun e ↦ cycle4.Adj e.1 e.2) ∧ (u, v) ∉ (∅ : Finset (ℕ × ℕ))
    have h0 : (0 : ℕ) ∈ ({0, 1, 2, 3} : Finset ℕ) := mem_insert_self 0 _
    have h1m : (1 : ℕ) ∈ ({0, 1, 2, 3} : Finset ℕ) := mem_insert_of_mem (mem_insert_self 1 _)
    have h2m : (2 : ℕ) ∈ ({0, 1, 2, 3} : Finset ℕ) :=
      mem_insert_of_mem (mem_insert_of_mem (mem_insert_self 2 _))
    have h3m : (3 : ℕ) ∈ ({0, 1, 2, 3} : Finset ℕ) :=
      mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self 3)))
    have r01 : R 0 1 :=
      ⟨mem_filter.mpr ⟨mem_product.mpr ⟨h0, h1m⟩, Or.inl ⟨rfl, rfl⟩⟩, notMem_empty _⟩
    have r12 : R 1 2 :=
      ⟨mem_filter.mpr ⟨mem_product.mpr ⟨h1m, h2m⟩, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩, notMem_empty _⟩
    have r23 : R 2 3 :=
      ⟨mem_filter.mpr ⟨mem_product.mpr ⟨h2m, h3m⟩, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩, notMem_empty _⟩
    have r30 : R 3 0 :=
      ⟨mem_filter.mpr ⟨mem_product.mpr ⟨h3m, h0⟩, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩, notMem_empty _⟩
    exact hacyc 0
      (Relation.TransGen.tail
        (Relation.TransGen.tail
          (Relation.TransGen.tail (Relation.TransGen.single r01) r12) r23) r30)
  exact ⟨F, hsub, hne, hacyc, h1, h2⟩

/-- On a singleton vertex set, the induced arc set and deletion witness are empty. -/
theorem singleton_feedback :
    let S : Finset ℕ := {0}
    let E := (S ×ˢ S).filter (fun e ↦ cycle4.Adj e.1 e.2)
    ∃ F : Finset (ℕ × ℕ), F ⊆ E ∧ F = ∅ ∧
      (∀ x, ¬ Relation.TransGen (fun u v ↦ (u,v) ∈ E ∧ (u,v) ∉ F) x x) ∧
      246 * (F.card : ℚ) ≤ 173 * (holes cycle4 S S / 2) ∧
      246 * (S.card : ℚ) * (F.card : ℚ) + 200 * (holes cycle4 S S / 2) ≤
        173 * (S.card : ℚ) * (holes cycle4 S S / 2) := by
  have asym : ∀ {x y}, cycle4.Adj x y → ¬ cycle4.Adj y x := by
    intro x y; simp only [cycle4]; omega
  have noTri : ∀ {x y z}, cycle4.Adj x y → cycle4.Adj y z → ¬ cycle4.Adj z x := by
    intro x y z; simp only [cycle4]; omega
  obtain ⟨F, hsub, hacyc, h1, h2⟩ := primary_feedback_of_digraph cycle4 asym noTri {0}
  have hf : F = ∅ := eq_empty_of_forall_notMem fun e hx ↦ by
    have hm := mem_filter.mp (hsub hx)
    have hp := mem_product.mp hm.1
    have h1e : e.1 = 0 := mem_singleton.mp hp.1
    have h2e : e.2 = 0 := mem_singleton.mp hp.2
    have ha : cycle4.Adj e.1 e.2 := hm.2
    rw [h1e, h2e] at ha
    simp only [cycle4] at ha
    omega
  exact ⟨F, hsub, hf, hacyc, h1, h2⟩

end DigraphChecks
