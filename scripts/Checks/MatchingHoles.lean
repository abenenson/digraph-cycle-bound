module

import DigraphCycleBound.MatchingHoles

/-! # Matching holes on induced sets, directed paths and ordered joins -/

open Finset CycleBound CycleBound.Graph
open scoped Classical
noncomputable section
namespace MatchingChecks

variable {V : Type*} (D : Graph V) (S : Finset V)

theorem induced (h : D.MatchingHoles S) (A : Finset V) (sub : A ⊆ S) :
    D.MatchingHoles A ∧ 2 * D.gamma A ≤ A.card ∧ (D.beta A : ℚ) ≤ D.gamma A / 2 :=
  ⟨h.mono sub,(h.mono sub).density,(h.mono sub).feedback⟩

/-- Only the pointwise assumption on the original set is needed. -/
theorem joint (h : ∀ a ∈ S, (S.filter (D.gap a)).card ≤ 1)
    (A : Finset V) (sub : A ⊆ S) (n : 2 ≤ A.card) :
    ∃ L T, Proper A L T ∧
      (∀ t : ℝ, 1/2 ≤ t → t ≤ 1 →
        (D.edges T L : ℝ) ≤ t * D.missing T L - (4*t-2) * D.gamma A / A.card) ∧
      D.edges T L - D.missing T L / 2 ≤
        (D.gamma L / 2 - D.beta L) + (D.gamma T / 2 - D.beta T) := by
  have hm : D.MatchingHoles S := fun a b c ha hb hc ab ac ↦
    card_le_one.mp (h a ha) b (mem_filter.mpr ⟨hb,ab⟩) c (mem_filter.mpr ⟨hc,ac⟩)
  exact (hm.mono sub).joint_cut n

/-- Use both endpoint estimates and the two actual minima on the very same cut. -/
theorem product (h : D.MatchingHoles S) (z : V → ℝ) (hz : ∀ x ∈ S, 0 ≤ z x)
    (n : 2 ≤ S.card) :
    D.weightedBeta S z ≤ D.weightedGamma S z / 2 ∧
    ∃ L T, Proper S L T ∧
      vertexMass S z*D.prodEdges z T L ≤ vertexMass S z*D.prodHoles z T L / 2 ∧
      vertexMass S z*D.prodEdges z T L + D.holeMoment S z ≤ vertexMass S z*D.prodHoles z T L ∧
      D.prodEdges z T L - D.prodHoles z T L / 2 ≤
        (D.weightedGamma L z / 2 - D.weightedBeta L z) +
        (D.weightedGamma T z / 2 - D.weightedBeta T z) := by
  obtain ⟨L,T,pr,all,child⟩ := h.weighted_joint_cut z hz n
  refine ⟨h.weighted_feedback z hz,L,T,pr,?_,?_,child⟩
  · linarith only [all (1/2) le_rfl (by norm_num)]
  linarith only [all 1 (by norm_num) le_rfl]

theorem main_slope (h : D.MatchingHoles S) (n : 2 ≤ S.card) :
    ∃ L T, Proper S L T ∧
      246*(S.card : ℚ)*D.edges T L + 200*D.gamma S ≤ 173*(S.card : ℚ)*D.missing T L ∧
      246*(S.card : ℚ)*D.edges T L + 109*D.gamma S ≤ 173*(S.card : ℚ)*D.missing T L ∧
      246*(S.card : ℚ)*D.edges T L + 27*D.gamma S ≤ 173*(S.card : ℚ)*D.missing T L ∧
      D.edges T L - D.missing T L / 2 ≤
        (D.gamma L / 2 - D.beta L) + (D.gamma T / 2 - D.beta T) := by
  obtain ⟨L,T,hp,all,comp⟩ := h.primary_cut n
  exact ⟨L,T,hp,all 200 le_rfl,all 109 (by norm_num),all 27 (by norm_num),comp⟩

theorem small (n : S.card ≤ 1) :
    D.MatchingHoles S ∧ D.beta S = 0 ∧ ¬∃ L T, Proper S L T := by
  have h : D.MatchingHoles S := fun _ b c _ hb hc _ _ ↦ card_le_one.mp n b hb c hc
  have zero : D.gamma S = 0 := by
    unfold gamma missing
    rw [sum_eq_zero (fun a ha ↦ sum_eq_zero (fun b hb ↦
      ite_eq_right (fun g ↦ g.1 (card_le_one.mp n a ha b hb)))),zero_div]
  refine ⟨h,?_,?_⟩
  · have le := h.feedback
    rw [zero,zero_div] at le
    exact Nat.eq_zero_of_le_zero (by exact_mod_cast le)
  rintro ⟨L,T,⟨a,ha⟩,⟨b,hb⟩,hd,hu⟩
  rw [← hu] at n
  have e := card_le_one.mp n a (mem_union_left _ ha) b (mem_union_right _ hb)
  exact disjoint_left.mp hd (e ▸ ha) hb

open FourCycle

/-- A directed edge gives no saving term. Its reverse cut has positive cost. -/
theorem complete_pair :
    four.MatchingHoles {0,1} ∧ four.gamma {0,1} = 0 ∧
    four.edges {1} {0} = 0 ∧ four.edges {0} {1} = 1 := by
  refine ⟨?_,?_⟩
  · intro a b c ha hb _ ab
    simp only [mem_insert,mem_singleton,gap,four,E] at ha hb ab
    omega
  norm_num [gamma,missing,gap,edges,four,E,sum_insert,-sum_boole]

/-- A single missing pair forces the upper endpoint of the slope interval.
For larger slopes the right side is negative on every proper cut. -/
theorem missing_pair (t : ℝ) (ht : 1 < t) :
    four.MatchingHoles {0,2} ∧
    ∀ L T, Proper ({0,2} : Finset ℕ) L T →
      t * four.missing T L - (4*t-2) * four.gamma {0,2} /
        (({0,2} : Finset ℕ).card : ℝ) < (four.edges T L : ℝ) := by
  constructor
  · intro a b c ha hb hc ab ac
    simp only [mem_insert,mem_singleton,gap] at ha hb hc ab ac
    omega
  intro L T hp
  have split := four.gamma_split L T hp.2.2.1
  rw [hp.2.2.2] at split
  have nn (A : Finset ℕ) : 0 ≤ four.gamma A :=
    div_nonneg (four.missing_nn A A) (by norm_num)
  have e : 0 ≤ four.edges T L :=
    sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by split <;> norm_num
  have one : four.gamma {0,2} = 1 := by
    norm_num [gamma,missing,gap,four,E,sum_insert,-sum_boole]
  have u : (four.missing T L : ℝ) ≤ 1 := by
    exact_mod_cast (show four.missing T L ≤ 1 by linarith only [one,split,nn L,nn T])
  have size : ({0,2} : Finset ℕ).card = 2 := by norm_num
  rw [size,one]
  push_cast
  linarith only [ht,mul_le_mul_of_nonneg_left u (show 0 ≤ t by linarith),
    (Rat.cast_nonneg (K := ℝ)).mpr e]

/-- The path 0 → 1 → 2 has one hole and strict feedback slack.
Putting the wrong endpoint first loses a backward arc. -/
theorem path :
    four.MatchingHoles {0,1,2} ∧
    (four.beta {0,1,2} : ℚ) < four.gamma {0,1,2} / 2 ∧
    Proper ({0,1,2} : Finset ℕ) {1,2} {0} ∧
    four.missing {0} {1,2} / 2 < four.edges {0} {1,2} ∧
    four.edges {1,2} {0} = 0 := by
  have hm : four.MatchingHoles {0,1,2} := by
    intro a b c ha hb hc ab ac
    simp only [mem_insert,mem_singleton,gap,four,E] at ha hb hc ab ac
    omega
  have hp : Proper ({0,1,2} : Finset ℕ) {1,2} {0} :=
    ⟨by simp,by simp,by simp,by ext i; simp⟩
  refine ⟨hm,?_,hp,?_⟩
  · have le := four.beta_le_losses {0,1,2} (fun i ↦ i)
    norm_num [losses,gamma,missing,gap,four,E,sum_insert,-sum_boole] at le ⊢
    rw [le]
    norm_num
  norm_num [missing,gap,edges,four,E,sum_insert,-sum_boole]

/-- An edgeless triple violates the matching premise and its density bound. -/
def emptyGraph : Graph ℕ where
  edge := fun _ _ ↦ False
  asymm := fun h ↦ h.elim
  triangle := fun h ↦ h.elim

theorem excluded :
    ¬emptyGraph.MatchingHoles {0,1,2} ∧
    (({0,1,2} : Finset ℕ).card : ℚ) < 2 * emptyGraph.gamma {0,1,2} := by
  have lt : (({0,1,2} : Finset ℕ).card : ℚ) < 2 * emptyGraph.gamma {0,1,2} := by
    norm_num [emptyGraph,gamma,missing,gap,sum_insert,-sum_boole]
  exact ⟨fun h ↦ (not_lt.mpr h.density) lt,lt⟩

open OrderedCycles in
theorem joins (m : ℕ) (hm : 0 < m) :
    graph.MatchingHoles (OrderedCycles.vertices m) ∧
    graph.beta (OrderedCycles.vertices m) = m ∧
    ∃ L T, Proper (OrderedCycles.vertices m) L T ∧
      (graph.edges T L : ℝ) = graph.missing T L / 2 ∧
      (graph.edges T L : ℝ) = (graph.missing T L : ℝ) - 1 ∧
      graph.edges T L - graph.missing T L / 2 =
        (graph.gamma L / 2 - graph.beta L) + (graph.gamma T / 2 - graph.beta T) := by
  obtain ⟨L,T,hp,eq,comp⟩ := joint_sharp m hm
  refine ⟨matching m,beta_join m,L,T,hp,?_,?_,comp⟩
  · have h := eq (1/2) le_rfl (by norm_num)
    norm_num at h
    linarith only [h]
  have h := eq 1 (by norm_num) le_rfl
  rw [OrderedCycles.holes,order] at h
  push_cast at h
  have pos : 0 < (m:ℝ) := by exact_mod_cast hm
  have a : (4*(1:ℝ)-2)*(2*(m:ℝ))/(4*m) = 1 := by field_simp; ring
  linarith only [h,a]

/-- Concrete weighted matching-hole feedback and joint cut on the four-cycle with positive masses. -/
theorem four_product_pos :
    let S : Finset ℕ := {0, 1, 2, 3}
    let z : ℕ → ℝ := fun i ↦ if i = 0 ∨ i = 2 then 2 else 1
    four.weightedBeta S z ≤ four.weightedGamma S z / 2 ∧
    ∃ L T, Proper S L T ∧
      (∀ t : ℝ, 1/2 ≤ t → t ≤ 1 →
        vertexMass S z * four.prodEdges z T L + (2*t - 1) * four.holeMoment S z ≤
          t * vertexMass S z * four.prodHoles z T L) ∧
      four.prodEdges z T L - four.prodHoles z T L / 2 ≤
        (four.weightedGamma L z / 2 - four.weightedBeta L z) +
        (four.weightedGamma T z / 2 - four.weightedBeta T z) := by
  have hm : four.MatchingHoles {0, 1, 2, 3} := by
    intro a b c ha hb hc ab ac
    simp only [mem_insert, mem_singleton, gap, four, E] at ha hb hc ab ac
    omega
  have hz : ∀ x ∈ ({0, 1, 2, 3} : Finset ℕ), (0 : ℝ) ≤ if x = 0 ∨ x = 2 then 2 else 1 := by
    intro x _; split_ifs <;> norm_num
  have hc : ({0, 1, 2, 3} : Finset ℕ).card = 4 := by norm_num
  have hn : 2 ≤ ({0, 1, 2, 3} : Finset ℕ).card := by omega
  exact ⟨hm.weighted_feedback _ hz, hm.weighted_joint_cut _ hz hn⟩

/-- Concrete weighted matching-hole bounds on the four-cycle with a zero-mass vertex inside S. -/
theorem four_product_zero :
    let S : Finset ℕ := {0, 1, 2, 3}
    let z : ℕ → ℝ := fun i ↦ if i = 3 then 0 else 1
    four.weightedBeta S z ≤ four.weightedGamma S z / 2 ∧
    ∃ L T, Proper S L T ∧
      (∀ t : ℝ, 1/2 ≤ t → t ≤ 1 →
        vertexMass S z * four.prodEdges z T L + (2*t - 1) * four.holeMoment S z ≤
          t * vertexMass S z * four.prodHoles z T L) ∧
      four.prodEdges z T L - four.prodHoles z T L / 2 ≤
        (four.weightedGamma L z / 2 - four.weightedBeta L z) +
        (four.weightedGamma T z / 2 - four.weightedBeta T z) := by
  have hm : four.MatchingHoles {0, 1, 2, 3} := by
    intro a b c ha hb hc ab ac
    simp only [mem_insert, mem_singleton, gap, four, E] at ha hb hc ab ac
    omega
  have hz : ∀ x ∈ ({0, 1, 2, 3} : Finset ℕ), (0 : ℝ) ≤ if x = 3 then 0 else 1 := by
    intro x _; split_ifs <;> norm_num
  have hc : ({0, 1, 2, 3} : Finset ℕ).card = 4 := by norm_num
  have hn : 2 ≤ ({0, 1, 2, 3} : Finset ℕ).card := by omega
  exact ⟨hm.weighted_feedback _ hz, hm.weighted_joint_cut _ hz hn⟩

open OrderedCycles in
theorem rejects_201 (m : ℕ) (hm : 0 < m) :
    ¬∀ (G : Graph Vertex) (A : Finset Vertex), G.MatchingHoles A → A.card = 4*m →
      ∃ L T, Proper A L T ∧
        (G.edges T L : ℝ) ≤ 173/246 * G.missing T L - 201/246 * G.gamma A / A.card := by
  intro bound
  have bad := matching_ceiling m hm (173/246) (201/246) (by norm_num) (by norm_num) bound
  norm_num at bad

end MatchingChecks
