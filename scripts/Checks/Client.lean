module

import DigraphCycleBound

/-! # Consumer check using only the original arc relation
Count arcs and missing pairs as natural cardinalities. For deletion,
test the positive transitive closure directly on the surviving arcs.
-/

open Finset
open scoped Classical
noncomputable section
namespace Client

variable {V : Type*} (A : V → V → Prop) (S : Finset V)

def arcs (T L : Finset V) := (T ×ˢ L).filter fun p ↦ A p.1 p.2

def holes (T L : Finset V) := (T ×ˢ L).filter fun p ↦
  p.1 ≠ p.2 ∧ ¬A p.1 p.2 ∧ ¬A p.2 p.1

variable (asym : ∀ x y, A x y → ¬A y x)
  (noTri : ∀ x y z, A x y → A y z → ¬A z x)

def graph (asym : ∀ x y, A x y → ¬A y x)
    (noTri : ∀ x y z, A x y → A y z → ¬A z x) : CycleBound.Graph V :=
  ⟨A,fun {_ _} ↦ asym _ _,fun {_ _ _} ↦ noTri _ _ _⟩

lemma arc_count (T L : Finset V) :
    (graph A asym noTri).edges T L = ((arcs A T L).card : ℚ) := by
  unfold arcs CycleBound.Graph.edges
  rw [← sum_boole,sum_product]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
  by_cases e : A x y <;> simp [graph,e]

lemma hole_count (T L : Finset V) :
    (graph A asym noTri).missing T L = ((holes A T L).card : ℚ) := by
  unfold holes CycleBound.Graph.missing
  rw [← sum_boole,sum_product]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
  exact if_congr (by rfl) rfl rfl

include asym noTri

theorem binary (n : 2 ≤ S.card) :
    ∃ L T : Finset V, L.Nonempty ∧ T.Nonempty ∧ Disjoint L T ∧ L ∪ T = S ∧
      118*(arcs A T L).card ≤ 83*(holes A L T).card := by
  obtain ⟨L,T,⟨h1,h2,h3,h4⟩,h⟩ := (graph A asym noTri).cut S n
  refine ⟨L,T,h1,h2,h3,h4,?_⟩
  rw [CycleBound.Graph.missing_comm,arc_count,hole_count] at h
  exact_mod_cast h

theorem deletion :
    ∃ F : Finset (V × V), F ⊆ arcs A S S ∧
      (∀ x, ¬ Relation.TransGen
        (fun u v ↦ u ∈ S ∧ v ∈ S ∧ A u v ∧ (u,v) ∉ F) x x) ∧
      236*F.card ≤ 83*(holes A S S).card := by
  let D := graph A asym noTri
  obtain ⟨F,⟨hf,acyc⟩,hc⟩ := D.minimum S
  refine ⟨F,hf,?_,?_⟩
  · intro x path
    apply acyc x
    refine Relation.TransGen.mono ?_ x x path
    intro u v h
    exact ⟨mem_filter.mpr ⟨mem_product.mpr ⟨h.1,h.2.1⟩,h.2.2.1⟩,h.2.2.2⟩
  have h := D.feedback_bound S
  rw [← hc,CycleBound.Graph.gamma,hole_count A asym noTri] at h
  have h' : 236*(F.card : ℚ) ≤ 83*((holes A S S).card : ℚ) := by linarith
  exact_mod_cast h'

/-- Count both orientations globally and one orientation across the cut. -/
theorem binary_finite (n : 2 ≤ S.card) :
    ∃ L T : Finset V, L.Nonempty ∧ T.Nonempty ∧ Disjoint L T ∧ L ∪ T = S ∧
      236*S.card*(arcs A T L).card + 13*(holes A S S).card ≤ 166*S.card*(holes A L T).card := by
  obtain ⟨L,T,⟨h1,h2,h3,h4⟩,h⟩ := (graph A asym noTri).cut_finite S n
  refine ⟨L,T,h1,h2,h3,h4,?_⟩
  rw [CycleBound.Graph.missing_comm,arc_count,hole_count,CycleBound.Graph.gamma,hole_count] at h
  have h' : 236*(S.card : ℚ)*(arcs A T L).card + 13*((holes A S S).card : ℚ) ≤
      166*(S.card : ℚ)*(holes A L T).card := by linarith only [h]
  exact_mod_cast h'

/-- Test acyclicity directly on the original relation after deleting the chosen arcs. -/
theorem deletion_finite :
    ∃ F : Finset (V × V), F ⊆ arcs A S S ∧
      (∀ x, ¬ Relation.TransGen
        (fun u v ↦ u ∈ S ∧ v ∈ S ∧ A u v ∧ (u,v) ∉ F) x x) ∧
      236*S.card*F.card + 13*(holes A S S).card ≤ 83*S.card*(holes A S S).card := by
  let D := graph A asym noTri
  obtain ⟨F,⟨hf,acyc⟩,hc⟩ := D.minimum S
  refine ⟨F,hf,?_,?_⟩
  · intro x path
    apply acyc x
    refine Relation.TransGen.mono ?_ x x path
    intro u v h
    exact ⟨mem_filter.mpr ⟨mem_product.mpr ⟨h.1,h.2.1⟩,h.2.2.1⟩,h.2.2.2⟩
  have h := D.feedback_finite S
  rw [← hc,CycleBound.Graph.gamma,hole_count A asym noTri] at h
  have h' : 236*(S.card : ℚ)*F.card + 13*((holes A S S).card : ℚ) ≤
      83*(S.card : ℚ)*(holes A S S).card := by linarith only [h]
  exact_mod_cast h'

/-- Count each hole across the outer blocks once and each incident hole once. -/
theorem three_blocks (n : 2 ≤ S.card) :
    ∃ i ∈ S, ∃ L T : Finset V, Disjoint L T ∧ L ∪ T = S.erase i ∧
      (∀ x ∈ L, ¬A i x) ∧ (∀ x ∈ T, ¬A x i) ∧
      236*S.card*(arcs A T L).card + 96*(holes A S S).card ≤
        166*S.card*((holes A L T).card + (holes A {i} S).card) := by
  let D := graph A asym noTri
  obtain ⟨i,hi,L,T,⟨hd,hu,hl,ht⟩,h⟩ := D.singleton_split S n
  refine ⟨i,hi,L,T,hd,hu,hl,ht,?_⟩
  have he : D.count S i = D.missing {i} S := by
    unfold CycleBound.Graph.count CycleBound.Graph.missing
    rw [sum_singleton]
  rw [he,D.missing_comm T L,arc_count A asym noTri,CycleBound.Graph.gamma,
    hole_count A asym noTri S S,hole_count A asym noTri L T,hole_count A asym noTri {i} S] at h
  have h' : 236*(S.card : ℚ)*(arcs A T L).card + 96*((holes A S S).card : ℚ) ≤
      166*(S.card : ℚ)*(((holes A L T).card : ℚ) + (holes A {i} S).card) := by
    linarith only [h]
  exact_mod_cast h'

/-- An actual deletion set with the optimal constant correction in the fixed scale. -/
theorem deletion_singleton :
    ∃ F : Finset (V × V), F ⊆ arcs A S S ∧
      (∀ x, ¬ Relation.TransGen
        (fun u v ↦ u ∈ S ∧ v ∈ S ∧ A u v ∧ (u,v) ∉ F) x x) ∧
      236*S.card*F.card + 96*(holes A S S).card ≤ 83*S.card*(holes A S S).card := by
  let D := graph A asym noTri
  obtain ⟨F,⟨hf,acyc⟩,hc⟩ := D.minimum S
  refine ⟨F,hf,?_,?_⟩
  · intro x path
    apply acyc x
    refine Relation.TransGen.mono ?_ x x path
    intro u v h
    exact ⟨mem_filter.mpr ⟨mem_product.mpr ⟨h.1,h.2.1⟩,h.2.2.1⟩,h.2.2.2⟩
  have h := D.feedback_singleton S
  rw [← hc,CycleBound.Graph.gamma,hole_count A asym noTri] at h
  have h' : 236*(S.card : ℚ)*F.card + 96*((holes A S S).card : ℚ) ≤
      83*(S.card : ℚ)*(holes A S S).card := by linarith only [h]
  exact_mod_cast h'

/-- A candidate deletion is tested on the original relation, even on zero-cost arcs. -/
def deletes (F : Finset (V × V)) : Prop :=
  F ⊆ arcs A S S ∧ ∀ x, ¬ Relation.TransGen
    (fun u v ↦ u ∈ S ∧ v ∈ S ∧ A u v ∧ (u,v) ∉ F) x x

lemma deletes_iff (F : Finset (V × V)) :
    deletes A S F ↔ (graph A asym noTri).Feedback S F := by
  constructor
  · rintro ⟨hf,ha⟩
    refine ⟨hf,fun x path ↦ ha x (Relation.TransGen.mono ?_ x x path)⟩
    intro u v h
    obtain ⟨hm,e⟩ := mem_filter.mp h.1
    exact ⟨(mem_product.mp hm).1,(mem_product.mp hm).2,e,h.2⟩
  rintro ⟨hf,ha⟩
  refine ⟨hf,fun x path ↦ ha x (Relation.TransGen.mono ?_ x x path)⟩
  intro u v h
  exact ⟨mem_filter.mpr ⟨mem_product.mpr ⟨h.1,h.2.1⟩,h.2.2.1⟩,h.2.2.2⟩

lemma ordered_gaps_eq : (graph A asym noTri).orderedGaps S = holes A S S := by
  ext e
  simp only [CycleBound.Graph.orderedGaps,holes,mem_filter]
  rfl

/-- The multiplicity version counts original arcs once and holes twice. -/
theorem integer_product (m : V → ℕ) (hm : ∀ x ∈ S, 0 < m x) :
    ∃ F, deletes A S F ∧
      236*(∑ e ∈ F, m e.1*m e.2) ≤ 83*(∑ e ∈ holes A S S, m e.1*m e.2) := by
  let D := graph A asym noTri
  obtain ⟨p,h⟩ := D.integer_ranks S m hm
  refine ⟨D.back S p,(deletes_iff A S asym noTri _).mpr (D.is_feedback S p),?_⟩
  rw [ordered_gaps_eq A S asym noTri] at h
  change 236*(∑ e ∈ D.back S p, (m e.1 : ℚ)*m e.2) ≤
    83*(∑ e ∈ holes A S S, (m e.1 : ℚ)*m e.2) at h
  exact_mod_cast h

/-- A single rational rank charges all nonincreasing arcs, including ties. -/
theorem product_rank (w : V → ℝ) (hw : ∀ x ∈ S, 0 ≤ w x) :
    ∃ p : V → ℚ, ∃ F, F = (arcs A S S).filter (fun e ↦ p e.2 ≤ p e.1) ∧
      deletes A S F ∧
      236*(∑ e ∈ F, w e.1*w e.2) ≤ 83*(∑ e ∈ holes A S S, w e.1*w e.2) := by
  let D := graph A asym noTri
  obtain ⟨p,h⟩ := D.weighted_ordering S w hw
  refine ⟨p,D.back S p,rfl,(deletes_iff A S asym noTri _).mpr (D.is_feedback S p),?_⟩
  rw [CycleBound.Graph.weightedGamma,ordered_gaps_eq A S asym noTri] at h
  change 118*(∑ e ∈ D.back S p, w e.1*w e.2) ≤
    83*((∑ e ∈ holes A S S, w e.1*w e.2)/2) at h
  linarith only [h]

/-- An optimal deletion, compared against every feasible set on the original arcs. -/
theorem product_minimum (w : V → ℝ) (hw : ∀ x ∈ S, 0 ≤ w x) :
    ∃ F, deletes A S F ∧
      (∀ E, deletes A S E → (∑ e ∈ F, w e.1*w e.2) ≤ ∑ e ∈ E, w e.1*w e.2) ∧
      236*(∑ e ∈ F, w e.1*w e.2) ≤ 83*(∑ e ∈ holes A S S, w e.1*w e.2) := by
  let D := graph A asym noTri
  obtain ⟨F,hf,hc⟩ := D.weighted_minimum S w
  refine ⟨F,(deletes_iff A S asym noTri _).mpr hf,?_,?_⟩
  · intro E he
    exact hc.trans_le (D.weightedBeta_le S w E ((deletes_iff A S asym noTri E).mp he))
  have h := D.weighted_feedback_bound S w hw
  rw [← hc] at h
  rw [CycleBound.Graph.weightedGamma,ordered_gaps_eq A S asym noTri] at h
  change 118*(∑ e ∈ F, w e.1*w e.2) ≤ 83*((∑ e ∈ holes A S S, w e.1*w e.2)/2) at h
  linarith only [h]

end Client
