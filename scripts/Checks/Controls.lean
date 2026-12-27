module

import DigraphCycleBound

/-! # Boundary and falsification controls -/

open Finset CycleBound CycleBound.Graph
open scoped Classical
noncomputable section
namespace Controls

def E (x y : ℕ) : Prop :=
  (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 0)

def four : Graph ℕ where
  edge := E
  asymm := by intro x y; unfold E; omega
  triangle := by intro x y z; unfold E; omega

def vertices : Finset ℕ := {0,1,2,3}

theorem nonvacuous :
    (∀ x ∈ vertices, (∃ y ∈ vertices, four.edge y x) ∧ ∃ y ∈ vertices, four.edge x y) ∧ ¬four.edge 0 2 ∧ four.edge 0 1 := by
  norm_num [vertices,four,E]

theorem four_counts :
    four.gamma vertices = 2 ∧ four.edges {2,3} {0,1} = 1 ∧
      four.missing {2,3} {0,1} = 2 := by
  norm_num [gamma,vertices,edges,missing,gap,four,E,sum_insert,-sum_boole]

theorem four_beta : four.beta vertices = 1 := by
  have he := four.feedback_bound vertices
  rw [four_counts.1] at he
  have hu : (four.beta vertices : ℚ) < 2 := by linarith
  have hi : four.beta vertices < 2 := by exact_mod_cast hu
  have hn : four.beta vertices ≠ 0 := by
    intro h
    obtain ⟨F,⟨_,ac⟩,hc⟩ := four.minimum vertices
    have hf := card_eq_zero.mp (hc.trans h)
    rw [hf] at ac
    apply ac 0
    have e01 : (0,1) ∈ four.arcs vertices := by
      apply mem_filter.mpr
      exact ⟨mem_product.mpr (by norm_num [vertices]),by norm_num [four,E]⟩
    have e12 : (1,2) ∈ four.arcs vertices := by
      apply mem_filter.mpr
      exact ⟨mem_product.mpr (by norm_num [vertices]),by norm_num [four,E]⟩
    have e23 : (2,3) ∈ four.arcs vertices := by
      apply mem_filter.mpr
      exact ⟨mem_product.mpr (by norm_num [vertices]),by norm_num [four,E]⟩
    have e30 : (3,0) ∈ four.arcs vertices := by
      apply mem_filter.mpr
      exact ⟨mem_product.mpr (by norm_num [vertices]),by norm_num [four,E]⟩
    exact .tail (.tail (.tail (.single ⟨e01,by simp⟩) ⟨e12,by simp⟩)
      ⟨e23,by simp⟩) ⟨e30,by simp⟩
  omega

theorem small_orders : four.beta ∅ = 0 ∧ four.beta {0} = 0 ∧
    (∃ L T, Proper {0,1} L T ∧ four.edges T L = 0 ∧ four.missing T L = 0) := by
  have h0 := four.feedback_bound ∅
  have h1 := four.feedback_bound {0}
  norm_num [gamma,missing,-sum_boole] at h0 h1
  refine ⟨?_,?_,{0},{1},?_⟩
  · exact_mod_cast le_antisymm (show (four.beta ∅ : ℚ) ≤ 0 by linarith) (by positivity)
  · exact_mod_cast le_antisymm (show (four.beta {0} : ℚ) ≤ 0 by linarith) (by positivity)
  norm_num [Proper,edges,missing,gap,four,E,-sum_boole]
  ext x
  simp

lemma coverage {V : Type*} (L T S : Finset V) (h : L ∪ T = S) (x : V) :
    x ∈ S ↔ x ∈ L ∨ x ∈ T := by rw [← h,mem_union]

/-- Without triangle exclusion every proper cut of the directed triangle has
a backward arc, and the complete underlying graph has no missing pair. -/
theorem triangle_fails (L T : Finset ℕ) (hp : Proper {0,1,2} L T) :
    (0 ∈ T ∧ 1 ∈ L) ∨ (1 ∈ T ∧ 2 ∈ L) ∨ (2 ∈ T ∧ 0 ∈ L) := by
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩,hd,he⟩ := hp
  have side (t : ℕ) (h : t ∈ ({0,1,2} : Finset ℕ)) : t ∈ L ∨ t ∈ T :=
    (coverage L T _ he t).mp h
  have h0 := side 0 (by simp)
  have h1 := side 1 (by simp)
  have h2 := side 2 (by simp)
  have ax : x ∈ ({0,1,2} : Finset ℕ) := (coverage L T _ he x).mpr (Or.inl hx)
  have ay : y ∈ ({0,1,2} : Finset ℕ) := (coverage L T _ he y).mpr (Or.inr hy)
  have hd' := disjoint_left.mp hd
  simp only [mem_insert,mem_singleton] at ax ay
  grind

/-- Evaluate the proposed inequality on a specified split, with global hole count. -/
def saves (D : Graph ℕ) (S L T : Finset ℕ) : Prop :=
  118*(S.card : ℚ)*D.edges T L + 13*D.gamma S ≤ 83*(S.card : ℚ)*D.missing T L

/-- Both scaled inequalities on the four-cycle read 498 ≤ 664. -/
theorem four_finite :
    Proper vertices {0,1} {2,3} ∧ saves four vertices {0,1} {2,3} ∧
    118*(vertices.card : ℚ)*(four.beta vertices : ℚ) + 13*four.gamma vertices ≤
      83*(vertices.card : ℚ)*four.gamma vertices := by
  have hc : vertices.card = 4 := by norm_num [vertices]
  refine ⟨⟨by simp,by simp,by simp,?_⟩,?_⟩
  · ext x
    simp [vertices,or_assoc]
  norm_num [saves,hc,four_counts.1,four_counts.2.1,four_counts.2.2,four_beta]

/-- Opposite vertices induce two isolates. An empty first part loses the saving. -/
theorem isolated_pair :
    four.gamma {0,2} = 1 ∧ (∀ x ∈ ({0,2} : Finset ℕ), ∀ y ∈ ({0,2} : Finset ℕ), ¬four.edge x y) ∧
    Proper {0,2} {0} {2} ∧ saves four {0,2} {0} {2} ∧ ¬saves four {0,2} ∅ {0,2} := by
  have hp : Proper {0,2} {0} {2} := by
    refine ⟨by simp,by simp,by simp,?_⟩
    ext x
    simp
  refine ⟨?_,?_,hp,?_,?_⟩ <;>
    norm_num [saves,gamma,edges,missing,gap,four,E,sum_insert,-sum_boole]

/-- With just one arc the direction matters, even when both sides are singletons. -/
theorem zero_holes :
    four.gamma {0,1} = 0 ∧ saves four {0,1} {0} {1} ∧ ¬saves four {0,1} {1} {0} := by
  norm_num [saves,gamma,edges,missing,gap,four,E,sum_insert,-sum_boole]

def fork : Graph ℕ where
  edge x y := x = 0 ∧ (y = 1 ∨ y = 2)
  asymm := by intro x y; omega
  triangle := by intro x y z; omega

/-- A singleton source can leave the only hole on the other side. Moving one leaf
to the source side makes the hole cross and recovers the saving. -/
theorem source_split :
    Proper {0,1,2} {0} {1,2} ∧ ¬saves fork {0,1,2} {0} {1,2} ∧
    Proper {0,1,2} {0,1} {2} ∧ saves fork {0,1,2} {0,1} {2} := by
  have hp : Proper {0,1,2} {0} {1,2} := by
    refine ⟨by simp,by simp,by simp,?_⟩
    ext x
    simp
  have hq : Proper {0,1,2} {0,1} {2} := by
    refine ⟨by simp,by simp,by simp,?_⟩
    ext x
    simp only [mem_union,mem_insert,mem_singleton]
    grind
  refine ⟨hp,?_,hq,?_⟩ <;>
    norm_num [saves,gamma,edges,missing,gap,fork,sum_insert,-sum_boole]

/-- A single arc allows an empty outer block on either side, according to the pivot. -/
theorem empty_flanks :
    four.Flanks {0,1} 0 ∅ {1} ∧ four.Flanks {0,1} 1 {0} ∅ := by
  constructor
  · refine ⟨by simp,?_,by simp,?_⟩
    · ext x
      simp only [mem_union,mem_erase,mem_insert,mem_singleton,notMem_empty,false_or]
      omega
    norm_num [four,E]
  refine ⟨by simp,?_,?_,by simp⟩
  · ext x
    simp only [mem_union,mem_erase,mem_insert,mem_singleton,notMem_empty,or_false]
    omega
  norm_num [four,E]

/-- With two isolates the one missing pair is incident to the pivot. -/
theorem isolated_feedback :
    four.count {0,2} 0 = 1 ∧ four.beta {0,2} = 0 := by
  have hc : ({0,2} : Finset ℕ).card = 2 := by norm_num
  have h := four.feedback_singleton {0,2}
  rw [isolated_pair.1,hc] at h
  norm_num at h
  have hb : (four.beta {0,2} : ℚ) < 1 := by linarith only [h]
  have hn : four.beta {0,2} < 1 := by exact_mod_cast hb
  exact ⟨by norm_num [Graph.count,gap,four,E,sum_insert,-sum_boole],by omega⟩

/-- Increasing the proposed constant by even a positive fraction fails. -/
theorem larger_fails (c : ℚ) (hc : 96 < c) :
    83*(vertices.card : ℚ)*four.gamma vertices <
      118*(vertices.card : ℚ)*(four.beta vertices : ℚ) + c*four.gamma vertices := by
  have hn : vertices.card = 4 := by norm_num [vertices]
  rw [hn,four_beta,four_counts.1]
  norm_num
  linarith only [hc]

/-! ## Product weights and changes that invalidate the transfer -/

/-- Comparable siblings create no holes. Pinning creates a tied internal arc
that must stay out of the external loss. -/
theorem clone_tie :
    let C : Finset (ℕ × ℕ) := {(0,0),(0,1)}
    let r : ℕ × ℕ → ℚ := fun z ↦ z.2
    four.blowup.missing C C = 0 ∧ four.blowup.losses r C C = 0 ∧
    four.blowup.losses (pin r 0 0) C C = 1 ∧
    four.externalLoss {0} (fun _ ↦ 2) (pin r 0 0) = 0 := by
  norm_num [missing,losses,externalLoss,block,pin,gap,blowup,four,E,sum_insert,-sum_boole]

/-- Two isolates with multiplicities two and three produce twelve ordered gaps. -/
theorem clone_holes :
    let m : ℕ → ℕ := fun x ↦ if x = 0 then 2 else 3
    let C := copies {0,2} m
    four.blowup.missing C C = 12 ∧ four.weightedGamma {0,2} (fun x ↦ m x) = 6 := by
  dsimp only
  rw [four.clone_gaps]
  simp only [weightedGamma,pairWeight,orderedGaps,sum_filter,sum_product]
  norm_num [gap,four,E,sum_insert,-sum_boole]

/-- Pinning the middle fiber of a path helps one incident block and hurts the other. -/
theorem pin_tradeoff :
    let m : ℕ → ℕ := fun x ↦ if x = 1 then 2 else 1
    let r : ℕ × ℕ → ℚ := fun z ↦ if z.1 = 1 then 4*z.2 else z.1+1
    four.block m r 0 1 = 1 ∧ four.block m r 1 2 = 1 ∧
    four.block m (pin r 1 0) 0 1 = 2 ∧ four.block m (pin r 1 0) 1 2 = 0 ∧
    four.block m (pin r 1 1) 0 1 = 0 ∧ four.block m (pin r 1 1) 1 2 = 2 := by
  norm_num [block,pin,four,E,sum_range_succ,-sum_boole]

/-- Deterministically choosing index zero can double the loss on a single arc. -/
theorem first_clone_fails :
    let m : ℕ → ℕ := fun x ↦ if x = 0 then 2 else 1
    let r : ℕ × ℕ → ℚ := fun z ↦ if z.1 = 0 then (if z.2 = 0 then 2 else 0) else 1
    four.externalLoss {0,1} m r = 1 ∧ four.externalLoss {0,1} m (pin r 0 0) = 2 := by
  norm_num [externalLoss,block,pin,four,E,sum_insert,sum_range_succ,-sum_boole]

lemma empty_fails : ¬four.Feedback vertices ∅ := by
  intro h
  have hb : four.beta vertices ≤ (∅ : Finset (ℕ × ℕ)).card := Nat.sInf_le ⟨_,h,rfl⟩
  simp [four_beta] at hb

/-- Replacing nonincreasing by strictly decreasing misses a constant-rank cycle. -/
theorem strict_fails :
    let p : ℕ → ℚ := fun _ ↦ 0
    four.back vertices p = four.arcs vertices ∧
    ¬four.Feedback vertices ((four.arcs vertices).filter fun e ↦ p e.2 < p e.1) := by
  simp [back,empty_fails]

lemma diagonal_weight (w : ℕ → ℝ) :
    four.weightedGamma vertices w = w 0*w 2 + w 1*w 3 := by
  simp only [weightedGamma,pairWeight,orderedGaps,sum_filter,sum_product]
  norm_num [vertices,gap,four,E,sum_insert,-sum_boole]
  ring

/-- Empty, singleton and all-zero instances require no positive total mass. -/
theorem zero_mass (w : ℕ → ℝ) :
    four.weightedGamma ∅ w = 0 ∧ four.weightedGamma {0} w = 0 ∧
    four.weightedBeta ∅ w = 0 ∧ four.weightedBeta {0} w = 0 ∧
    four.weightedBeta vertices (fun _ ↦ 0) = 0 := by
  have small (S : Finset ℕ) (h : four.arcs S = ∅) : four.weightedBeta S w = 0 := by
    obtain ⟨F,hf,hc⟩ := four.weighted_minimum S w
    have he : F = ∅ := subset_empty.mp (h ▸ hf.1)
    rw [← hc,he]
    simp [pairWeight]
  obtain ⟨F,_,hc⟩ := four.weighted_minimum vertices (fun _ ↦ 0)
  refine ⟨?_,?_,small ∅ ?_,small {0} ?_,?_⟩
  · simp [weightedGamma,pairWeight,orderedGaps]
  · simp [weightedGamma,pairWeight,orderedGaps,sum_filter]
  · simp [arcs]
  · simp [arcs]
  rw [← hc]
  simp [pairWeight]

/-- A zero-weight vertex can lie on a cycle. Dropping zero-cost deletions
from a minimum feedback set leaves the entire cycle. -/
theorem zero_vertex (t : ℝ) (ht : 0 ≤ t) :
    let w : ℕ → ℝ := fun x ↦ if x = 0 then 0 else if x = 2 then t else 1
    four.weightedGamma vertices w = 1 ∧ four.weightedBeta vertices w = 0 ∧
    ∃ F, four.Feedback vertices F ∧ pairWeight w F = 0 ∧
      ¬four.Feedback vertices (F.filter fun e ↦ 0 < w e.1*w e.2) := by
  intro w
  let p : ℕ → ℚ := fun x ↦ x
  have he : four.back vertices p = {(3,0)} := by
    ext ⟨x,y⟩
    constructor
    · intro h
      obtain ⟨ha,hle⟩ := mem_filter.mp h
      have e : E x y := (mem_filter.mp ha).2
      have hy : y ≤ x := by exact_mod_cast (show (y : ℚ) ≤ x from hle)
      simp only [mem_singleton,Prod.mk.injEq]
      unfold E at e
      omega
    intro h
    rw [mem_singleton.mp h]
    apply mem_filter.mpr
    refine ⟨mem_filter.mpr ⟨mem_product.mpr (by norm_num [vertices]),by norm_num [four,E]⟩,?_⟩
    norm_num [p]
  have hf := four.is_feedback vertices p
  rw [he] at hf
  have hz : pairWeight w {(3,0)} = 0 := by simp [pairWeight,w]
  refine ⟨by simp [diagonal_weight,w],?_,_,hf,hz,?_⟩
  · refine le_antisymm ((four.weightedBeta_le _ _ _ hf).trans_eq hz) ?_
    obtain ⟨F,_,hc⟩ := four.weighted_minimum vertices w
    rw [← hc]
    have hw (x : ℕ) : 0 ≤ w x := by unfold w; split_ifs <;> positivity
    exact sum_nonneg fun e _ ↦ mul_nonneg (hw e.1) (hw e.2)
  have ho : ({(3,0)} : Finset (ℕ × ℕ)).filter (fun e ↦ 0 < w e.1*w e.2) = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro e hn
    rw [mem_singleton.mp hn]
    simp [w]
  rw [ho]
  exact empty_fails

/-- With unit weights the weighted minimum is one. Using the ordered coefficient
236 with an unordered right side would reject even this minimum. -/
theorem wrong_factor :
    let w : ℕ → ℝ := fun _ ↦ 1
    four.weightedBeta vertices w = 1 ∧
    83*four.weightedGamma vertices w < 236*four.weightedBeta vertices w := by
  intro w
  have cost (F : Finset (ℕ × ℕ)) : pairWeight w F = F.card := by simp [pairWeight,w]
  have h : four.weightedBeta vertices w = 1 := by
    apply le_antisymm
    · obtain ⟨F,hf,hc⟩ := four.minimum vertices
      exact (four.weightedBeta_le vertices w F hf).trans_eq (by rw [cost,hc,four_beta]; simp)
    obtain ⟨F,hf,hc⟩ := four.weighted_minimum vertices w
    have hn : four.beta vertices ≤ F.card := Nat.sInf_le ⟨_,hf,rfl⟩
    rw [four_beta] at hn
    rw [← hc,cost]
    exact_mod_cast hn
  exact ⟨h,by rw [h,diagonal_weight]; norm_num [w]⟩

/-- No single deletion works for every assignment. Weight four at vertex
zero excludes its incident arcs, and weight four at two excludes the others. -/
theorem uniform_fails :
    ¬∃ F, four.Feedback vertices F ∧
      ∀ w : ℕ → ℝ, (∀ x ∈ vertices, 0 ≤ w x) →
        118*pairWeight w F ≤ 83*four.weightedGamma vertices w := by
  rintro ⟨F,hf,h⟩
  have hn : F.Nonempty := nonempty_iff_ne_empty.mpr fun he ↦ empty_fails (he ▸ hf)
  obtain ⟨⟨x,y⟩,he⟩ := hn
  have e : E x y := (mem_filter.mp (hf.1 he)).2
  have bound (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) :
      118*(w x*w y) ≤ 83*(w 0*w 2 + w 1*w 3) := by
    rw [← diagonal_weight]
    have hb : w x*w y ≤ pairWeight w F :=
      single_le_sum (f := fun a : ℕ × ℕ ↦ w a.1*w a.2)
        (fun a _ ↦ mul_nonneg (hw a.1) (hw a.2)) he
    exact (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 118)).trans
      (h w fun i _ ↦ hw i)
  have h0 := bound (fun i ↦ if i = 0 then 4 else 1) (by intro i; split <;> norm_num)
  have h2 := bound (fun i ↦ if i = 2 then 4 else 1) (by intro i; split <;> norm_num)
  rcases e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    first | (solve | norm_num at h0) | norm_num at h2

/-- Increasing the primary unit numerator by one already fails at order four. -/
theorem primary_excess :
    ¬ ∀ (G : Graph ℕ) (S : Finset ℕ), 2 ≤ S.card →
      246*(S.card : ℚ)*(G.beta S : ℚ) + 201*G.gamma S ≤ 173*(S.card : ℚ)*G.gamma S := by
  intro h
  have bad := primary_correction_le (201 : ℚ) h
  norm_num at bad

/-- At or below the half threshold every universal saving is nonpositive. -/
theorem half_limit (t c : ℚ) (ht : t ≤ 1/2)
    (h : ∀ (G : Graph ℕ) (S : Finset ℕ), 2 ≤ S.card →
      (S.card : ℚ)*(G.beta S : ℚ) + c*G.gamma S ≤ t*(S.card : ℚ)*G.gamma S) :
    c ≤ 0 := by
  linarith only [feedback_correction_le t c h,ht]
