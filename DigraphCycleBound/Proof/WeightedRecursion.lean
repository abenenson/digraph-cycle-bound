module

public import DigraphCycleBound.Proof.WeightedPivot
import Mathlib.Data.Rat.BigOperators

@[expose] public section

/-! This file proves the feedback part of Lemma 3 in Section 2.2 by ranking the two outer blocks
around a single pivot. It passes to the minimum deletion price and uses the four-cycle test of
Proposition 8 to bound the correction. Here w gives the vertex masses z and D names the graph,
while D in (7) is a deletion price. The ranks p and q are functions, distinct from the integers
in the slope p/q. Read DigraphCycleBound/Headline.lean next for the bounds at the main slope. -/

open Finset
open scoped Classical
noncomputable section
namespace CycleBound.Graph

variable {V : Type*} (D : Graph V) (S : Finset V) (i : V) (w : V → ℝ)
variable (τ : Internal.Scale)

/-- Splitting both indices of a pair sum over two disjoint blocks separates the two internal
sums from the two directions across the cut. -/
lemma split_field {K : Type*} [Field K] (L T : Finset V) (hd : Disjoint L T) (p : V → V → K) :
    (∑ x ∈ L ∪ T, ∑ y ∈ L ∪ T, p x y) =
      (∑ x ∈ L, ∑ y ∈ L, p x y)+(∑ x ∈ L, ∑ y ∈ T, p x y)+
      (∑ x ∈ T, ∑ y ∈ L, p x y)+(∑ x ∈ T, ∑ y ∈ T, p x y) := by
  simp only [sum_union hd,sum_add_distrib,add_assoc]

/-- When the pivot’s diagonal entry vanishes, removing its row and column separates the terms
involving the pivot from the cost on the remaining vertices. -/
lemma peel_field {K : Type*} [Field K] (hi : i ∈ S) (f : V → V → K) (h : f i i = 0) :
    (∑ x ∈ S, ∑ y ∈ S, f x y) =
      (∑ x ∈ S.erase i, ∑ y ∈ S.erase i, f x y) + ∑ x ∈ S, (f i x + f x i) := by
  have hd : Disjoint {i} (S.erase i) := by simp
  have he := split_field {i} (S.erase i) hd f
  rw [singleton_union,insert_erase hi] at he
  simp only [sum_singleton,h] at he
  rw [sum_add_distrib]
  rw [he,← sum_erase_add S (f i) hi,← sum_erase_add S (fun x ↦ f x i) hi,h]
  ring

/-- The hole price γ_z on two disjoint blocks is the sum of their internal hole prices and the
crossing price u_z, with each crossing hole counted once. -/
lemma weightedGamma_split (L T : Finset V) (hd : Disjoint L T) :
    D.weightedGamma (L ∪ T) w =
      D.weightedGamma L w + D.weightedGamma T w + D.prodHoles w T L := by
  have h : D.prodHoles w (L ∪ T) (L ∪ T) =
      D.prodHoles w L L + D.prodHoles w L T + D.prodHoles w T L + D.prodHoles w T T :=
    split_field L T hd _
  rw [D.prodHoles_comm w L T,D.prodHoles_weighted,D.prodHoles_weighted,
    D.prodHoles_weighted] at h
  linarith only [h]

/-- Removing pivot i reduces γ_z by the price Iᵢ of its incident holes, the part of the saving
that comes from giving i its own block. -/
lemma weightedGamma_erase (hi : i ∈ S) :
    D.weightedGamma S w = D.weightedGamma (S.erase i) w + D.incidentMass S w i := by
  have h := D.weightedGamma_split w {i} (S.erase i) (by simp)
  rw [singleton_union,insert_erase hi,D.prodHoles_comm] at h
  have h0 : D.weightedGamma {i} w = 0 := by
    simp [weightedGamma,pairWeight,orderedGaps,sum_filter]
  have e : D.incidentMass S w i = D.prodHoles w {i} (S.erase i) := by
    rw [incident_eq,prodHoles,sum_singleton]
    simpa using (sum_erase_add S (fun j ↦ if D.gap i j then w i*w j else 0) hi).symm
  linarith only [h,h0,e]

/-- This sums the product prices of arcs from L to T whose ranks p fail to increase strictly,
giving the deletion price D in (7) when both sets are S. -/
def prodLoss (p : V → ℚ) (L T : Finset V) :=
  ∑ x ∈ L, ∑ y ∈ T, if D.edge x y ∧ p y ≤ p x then w x*w y else 0

/-- On S the rank loss is exactly the price of the feedback set back, so it bounds the minimum
deletion price β_z from above. -/
lemma prodLoss_back (p : V → ℚ) : D.prodLoss w p S S = pairWeight w (D.back S p) := by
  simp only [back,arcs,filter_filter,pairWeight,sum_filter,sum_product,prodLoss]

/-- Ranking all of L before T preserves both internal losses and adds exactly the price of the
arcs from T to L. -/
lemma prod_concat (L T : Finset V) (hd : Disjoint L T)
    (p q : V → ℚ) (hp : ∀ x, UnitFrac (p x)) (hq : ∀ x, UnitFrac (q x)) :
    D.prodLoss w (joinRank L p q) (L ∪ T) (L ∪ T) =
      D.prodLoss w p L L + D.prodLoss w q T T + D.prodEdges w T L := by
  let r := joinRank L p q
  have ht (x : V) (hx : x ∈ T) : x ∉ L := fun h ↦ disjoint_left.mp hd h hx
  have a1 : D.prodLoss w r L L = D.prodLoss w p L L := by
    refine sum_congr rfl fun x hx ↦ sum_congr rfl fun y hy ↦ ?_
    have he : r y ≤ r x ↔ p y ≤ p x := by
      simp [r,joinRank,hx,hy,div_le_div_iff_of_pos_right (by norm_num : (0:ℚ) < 3)]
    simp only [he]
  have a2 : D.prodLoss w r T T = D.prodLoss w q T T := by
    refine sum_congr rfl fun x hx ↦ sum_congr rfl fun y hy ↦ ?_
    have he : r y ≤ r x ↔ q y ≤ q x := by
      simp [r,joinRank,ht x hx,ht y hy,div_le_div_iff_of_pos_right (by norm_num : (0:ℚ) < 3)]
    simp only [he]
  have lt (x : V) (hx : x ∈ L) (y : V) (hy : y ∈ T) : r x < r y := by
    simp only [r,joinRank,ite_eq_left hx,ite_eq_right (ht y hy)]
    linarith [(hp x).hi,(hq y).lo]
  have a3 : D.prodLoss w r L T = 0 := by
    refine sum_eq_zero fun x hx ↦ sum_eq_zero fun y hy ↦ ?_
    simp [not_le.mpr (lt x hx y hy)]
  have a4 : D.prodLoss w r T L = D.prodEdges w T L := by
    refine sum_congr rfl fun x hx ↦ sum_congr rfl fun y hy ↦ ?_
    simp [(lt y hy x hx).le]
  unfold prodLoss prodEdges at *
  rw [split_field L T hd]
  linarith only [a1,a2,a3,a4]

/-- Inserting i at rank 1/2 between the two rescaled blocks makes every incident arc go forward,
so only the internal losses and the arcs from T to L cost anything. -/
lemma prod_flanks (hi : i ∈ S) (L T : Finset V) (hf : D.Flanks S i L T)
    (p q : V → ℚ) (hp : ∀ x, UnitFrac (p x)) (hq : ∀ x, UnitFrac (q x)) :
    ∃ r, (∀ x, UnitFrac (r x)) ∧
      D.prodLoss w r S S = D.prodLoss w p L L + D.prodLoss w q T T + D.prodEdges w T L := by
  obtain ⟨hd,hu,hl,ht⟩ := hf
  let r := Function.update (joinRank L p q) i (1/2)
  refine ⟨r,?_,?_⟩
  · intro x
    by_cases e : x = i
    · subst x
      simp only [r,Function.update_self]
      constructor <;> norm_num
    rw [show r x = joinRank L p q x from Function.update_of_ne e _ _]
    unfold joinRank
    split <;> constructor <;> linarith [(hp x).lo,(hp x).hi,(hq x).lo,(hq x).hi]
  have ri : r i = 1/2 := Function.update_self _ _ _
  have same (x : V) (hx : x ∈ S.erase i) : r x = joinRank L p q x :=
    Function.update_of_ne (mem_erase.mp hx).1 _ _
  have a : D.prodLoss w r (S.erase i) (S.erase i) =
      D.prodLoss w p L L + D.prodLoss w q T T + D.prodEdges w T L := by
    rw [← D.prod_concat w L T hd p q hp hq,hu]
    refine sum_congr rfl fun x hx ↦ sum_congr rfl fun y hy ↦ ?_
    rw [same x hx,same y hy]
  have forward (x : V) (hx : x ∈ S) :
      ¬(D.edge i x ∧ r x ≤ r i) ∧ ¬(D.edge x i ∧ r i ≤ r x) := by
    by_cases e : x = i
    · simp [e]
    have hm := mem_erase.mpr ⟨e,hx⟩
    rw [ri,same x hm]
    rw [← hu] at hm
    rcases mem_union.mp hm with h | h
    · refine ⟨fun u ↦ hl x h u.1,fun u ↦ ?_⟩
      have lt : joinRank L p q x < 1/2 := by
        rw [joinRank,ite_eq_left h]
        linarith only [(hp x).hi]
      exact (not_le.mpr lt) u.2
    refine ⟨fun u ↦ ?_,fun u ↦ ht x h u.1⟩
    have lt : 1/2 < joinRank L p q x := by
      rw [joinRank,ite_eq_right (fun hx ↦ disjoint_left.mp hd hx h)]
      linarith only [(hq x).lo]
    exact (not_le.mpr lt) u.2
  rw [← a]
  unfold prodLoss
  rw [peel_field S i hi (fun x y ↦ if D.edge x y ∧ r y ≤ r x then w x*w y else 0) (by simp)]
  suffices (∑ x ∈ S, ((if D.edge i x ∧ r x ≤ r i then w i*w x else 0) +
      (if D.edge x i ∧ r i ≤ r x then w x*w i else 0))) = 0 by rw [this,add_zero]
  exact sum_eq_zero fun x hx ↦ by
    rw [ite_eq_right (forward x hx).1,ite_eq_right (forward x hx).2,add_zero]

/-- Given (5) on every subset, Lemma 3 combines the uniform bounds on the two children with the
first split (8) to give one rational ranking whose deletion price satisfies both bounds in (7). -/
lemma ranks_of_outer (hw : ∀ x ∈ S, 0 ≤ w x)
    (est : ∀ A ⊆ S, D.OuterEstimate A w τ) :
    ∃ r : V → ℚ, (∀ x, UnitFrac (r x)) ∧
      τ.q ℝ * D.prodLoss w r S S ≤ τ.p ℝ * D.weightedGamma S w ∧
      τ.q ℝ * vertexMass S w * D.prodLoss w r S S +
        (2*τ.p ℝ-τ.q ℝ) * D.holeMoment S w ≤
          τ.p ℝ * vertexMass S w * D.weightedGamma S w := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hW : 0 < vertexMass S w
    · obtain ⟨a,ha,_⟩ := (sum_pos_iff_of_nonneg hw).mp hW
      obtain ⟨i,hi,L,T,hf,h⟩ :=
        D.scaled_split_of_outer S w τ hw ⟨a,ha⟩ (est S (by rfl))
      have sub (A : Finset V) (e : A ⊆ L ∪ T) : A ⊂ S := by
        rw [hf.2.1] at e
        exact ⟨e.trans (erase_subset _ _),fun u ↦ notMem_erase i S (e (u hi))⟩
      have hl := sub L subset_union_left
      have ht := sub T subset_union_right
      obtain ⟨p,hp,h1,_⟩ := ih L hl (fun x hx ↦ hw x (hl.1 hx))
        (fun A hA ↦ est A (hA.trans hl.1))
      obtain ⟨q,hq,h2,_⟩ := ih T ht (fun x hx ↦ hw x (ht.1 hx))
        (fun A hA ↦ est A (hA.trans ht.1))
      obtain ⟨r,hr,e⟩ := D.prod_flanks S i w hi L T hf p q hp hq
      have g := D.weightedGamma_erase S i w hi
      rw [← hf.2.1,D.weightedGamma_split w L T hf.1] at g
      have f : τ.q ℝ * vertexMass S w * D.prodLoss w r S S +
          (2*τ.p ℝ-τ.q ℝ) * D.holeMoment S w ≤
            τ.p ℝ * vertexMass S w * D.weightedGamma S w := by
        rw [e,g]
        linarith only [h,mul_le_mul_of_nonneg_left (add_le_add h1 h2) hW.le]
      refine ⟨r,hr,?_,f⟩
      apply le_of_mul_le_mul_left _ hW
      have hn : 0 ≤ 2*τ.p ℝ-τ.q ℝ := by
        cases τ <;> norm_num [Internal.Scale.p,Internal.Scale.q]
      linarith only [f,mul_nonneg hn (D.moment_nn S w hw)]
    have zero (x : V) (hx : x ∈ S) : w x = 0 :=
      le_antisymm (le_of_not_gt fun e ↦ hW (sum_pos' hw ⟨x,hx,e⟩)) (hw x hx)
    have noLoss : D.prodLoss w (fun _ ↦ 0) S S = 0 :=
      sum_eq_zero fun x hx ↦ sum_eq_zero fun y _ ↦ by simp [zero x hx]
    have noGap : D.prodHoles w S S = 0 :=
      sum_eq_zero fun x hx ↦ sum_eq_zero fun y _ ↦ by simp [zero x hx]
    rw [D.prodHoles_weighted] at noGap
    have noMoment : D.holeMoment S w = 0 := sum_eq_zero fun x hx ↦ by simp [zero x hx]
    refine ⟨fun _ ↦ 0,fun _ ↦ ⟨le_rfl,zero_le_one⟩,?_⟩
    simp [noLoss,noMoment,show D.weightedGamma S w = 0 by linarith only [noGap]]

/-- If the pivot estimate (5) holds on every subset, minimizing over feedback sets gives both
bounds of Lemma 3 for β_z at every order, even when W vanishes. -/
theorem feedback_of_outer (hw : ∀ x ∈ S, 0 ≤ w x)
    (est : ∀ A ⊆ S, D.OuterEstimate A w τ) :
    τ.q ℝ * D.weightedBeta S w ≤ τ.p ℝ * D.weightedGamma S w ∧
    τ.q ℝ * vertexMass S w * D.weightedBeta S w +
      (2*τ.p ℝ-τ.q ℝ)*D.holeMoment S w ≤
        τ.p ℝ * vertexMass S w * D.weightedGamma S w := by
  obtain ⟨r,_,hu,hf⟩ := D.ranks_of_outer S w τ hw est
  have h := D.weightedBeta_le S w _ (D.is_feedback S r)
  rw [← D.prodLoss_back] at h
  have hq : 0 ≤ τ.q ℝ := by cases τ <;> norm_num [Internal.Scale.q]
  exact ⟨(mul_le_mul_of_nonneg_left h hq).trans hu,
    (add_le_add_left (mul_le_mul_of_nonneg_left h (mul_nonneg hq (sum_nonneg hw))) _).trans hf⟩

/-- With every vertex mass one, the minimum deletion price β_z equals the minimum number β of
arcs needed to break all directed cycles. -/
lemma weightedBeta_unit :
    D.weightedBeta S (fun _ ↦ 1) = (D.beta S : ℝ) := by
  have cost (F : Finset (V × V)) : pairWeight (fun _ ↦ 1) F = F.card := by
    simp [pairWeight]
  apply le_antisymm
  · obtain ⟨F,hf,hc⟩ := D.minimum S
    exact (D.weightedBeta_le _ _ _ hf).trans_eq (by rw [cost,hc])
  obtain ⟨F,hf,hc⟩ := D.weighted_minimum S (fun _ ↦ 1)
  have h : D.beta S ≤ F.card := Nat.sInf_le ⟨_,hf,rfl⟩
  rw [← hc,cost]
  exact_mod_cast h

/-- With every vertex mass one, the total hole price γ_z counts each unordered missing pair once
and equals γ. -/
lemma weightedGamma_unit :
    D.weightedGamma S (fun _ ↦ 1) = (D.gamma S : ℝ) := by
  simp only [weightedGamma,pairWeight,orderedGaps,sum_filter,sum_product,gamma,missing]
  simp [Rat.cast_sum]

/-- Unit masses count both ends in the moment. -/
lemma holeMoment_unit :
    D.holeMoment S (fun _ ↦ (1:ℝ)) = 2*D.weightedGamma S (fun _ ↦ 1) := by
  rw [← D.prodHoles_weighted]
  simp only [holeMoment,incident_eq,prodHoles,one_mul]

/-- Testing a universal feedback bound at unit masses turns cH into 2cγ, so the four-cycle in
Proposition 8 limits c to 2p − q when the multiplier on Wβ_z is q and that on Wγ_z is p. -/
theorem weighted_scaled_correction_le (p q c : ℝ)
    (h : ∀ (G : Graph ℕ) (A : Finset ℕ) (z : ℕ → ℝ), 2 ≤ A.card → (∀ i ∈ A, 0 ≤ z i) →
      q*vertexMass A z*G.weightedBeta A z + c*G.holeMoment A z ≤
        p*vertexMass A z*G.weightedGamma A z) :
    c ≤ 2*p-q := by
  have bound : 2*c ≤ 4*p-2*q := by
    apply scaled_correction_le
    intro G A hn
    have u := h G A (fun _ ↦ 1) hn (by simp)
    rw [G.holeMoment_unit,G.weightedBeta_unit,G.weightedGamma_unit] at u
    simp only [vertexMass,sum_const,nsmul_eq_mul,mul_one] at u
    linarith only [u]
  linarith only [bound]

/-- Proposition 8 uses the unit four-cycle to show that any universal feedback bound at real
slope t has coefficient at most 2t − 1 on H. -/
theorem weighted_correction_le (t c : ℝ)
    (h : ∀ (G : Graph ℕ) (A : Finset ℕ) (z : ℕ → ℝ), 2 ≤ A.card → (∀ i ∈ A, 0 ≤ z i) →
      vertexMass A z*G.weightedBeta A z + c*G.holeMoment A z ≤
        t*vertexMass A z*G.weightedGamma A z) :
    c ≤ 2*t-1 :=
  weighted_scaled_correction_le t 1 c (fun G A z hn hz ↦ by
    simpa only [one_mul] using h G A z hn hz)

/-- At slope 173/246 the four-cycle test in Proposition 8 caps the coefficient of H in the
scaled feedback bound (4) at 100. -/
theorem weighted_primary_correction_le (c : ℝ)
    (h : ∀ (G : Graph ℕ) (A : Finset ℕ) (z : ℕ → ℝ), 2 ≤ A.card → (∀ i ∈ A, 0 ≤ z i) →
      246*vertexMass A z*G.weightedBeta A z + c*G.holeMoment A z ≤
        173*vertexMass A z*G.weightedGamma A z) :
    c ≤ 100 := by
  linarith only [weighted_scaled_correction_le 173 246 c h]

/-- At the comparison slope 83/118 of Appendix A.3, Proposition 8 limits the coefficient of H to
48 when the multiplier on Wβ_z is 118. -/
theorem weighted_comparison_correction_le (c : ℝ)
    (h : ∀ (G : Graph ℕ) (A : Finset ℕ) (z : ℕ → ℝ), 2 ≤ A.card → (∀ i ∈ A, 0 ≤ z i) →
      118*vertexMass A z*G.weightedBeta A z + c*G.holeMoment A z ≤
        83*vertexMass A z*G.weightedGamma A z) :
    c ≤ 48 := by
  linarith only [weighted_scaled_correction_le 83 118 c h]

/-- At the main slope the estimate (5) on every subset gives the finite part of Theorem 1 (2) at
every order, since unit masses turn 100H into 200γ. -/
theorem unit_feedback_of_outer
    (est : ∀ A ⊆ S, D.OuterEstimate A (fun _ ↦ (1:ℝ)) .primary) :
    246*(S.card : ℚ)*(D.beta S : ℚ)+200*D.gamma S ≤ 173*(S.card : ℚ)*D.gamma S := by
  have h := (D.feedback_of_outer S (fun _ ↦ 1) .primary (by simp) est).2
  rw [D.holeMoment_unit,D.weightedBeta_unit,D.weightedGamma_unit] at h
  simp only [vertexMass,sum_const,nsmul_eq_mul,mul_one,Internal.Scale.p,Internal.Scale.q] at h
  have g : 246*(S.card : ℝ)*(D.beta S : ℝ)+200*(D.gamma S : ℝ) ≤
      173*(S.card : ℝ)*(D.gamma S : ℝ) := by linarith only [h]
  exact_mod_cast g
