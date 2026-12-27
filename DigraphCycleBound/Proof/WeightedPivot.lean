module

public import DigraphCycleBound.Foundation
public import DigraphCycleBound.Scalar

@[expose] public section

/-! Section 2 defines the product prices and uses the same average over pivots twice. This file
proves the cut and split steps of Lemma 3. Joining the pivot to one side earns half its incident
hole price on average, while keeping it between the sides earns all of it. Read
Proof/WeightedRecursion.lean next for the deletion bound. -/

open Finset
open scoped Classical
noncomputable section
namespace CycleBound.Graph
open CycleBound.Internal

variable {V : Type*} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable (D : Graph V) (S : Finset V) (z : V → K) (τ : Scale)

/-- The total mass W of S in Section 2.1 is the sum of the vertex masses zᵢ and equals the order
n at unit masses. -/
def vertexMass (S : Finset V) (z : V → K) := ∑ i ∈ S, z i

/-- For the order (L,T), e_z counts backward arcs from T to L at price zᵢzⱼ per arc and reduces
to edges T L at unit masses. -/
def prodEdges (T L : Finset V) :=
  ∑ i ∈ T, ∑ j ∈ L, if D.edge i j then z i * z j else 0

/-- Pricing the ordered holes counted by missing T L at zᵢzⱼ gives the crossing price u_z for
disjoint sides and twice the total hole price γ_z when both arguments are S. -/
def prodHoles (T L : Finset V) :=
  ∑ i ∈ T, ∑ j ∈ L, if D.gap i j then z i * z j else 0

/-- The incident price Iᵢ of Section 2.1 counts each hole from pivot i to a vertex in S once at
its product price. -/
def incidentMass (i : V) := D.prodHoles z {i} S

/-- Weighting each incident price Iᵢ by the pivot mass gives H of Section 2.1, so a hole with
ends i and j contributes its price times the sum of their masses. -/
def holeMoment := ∑ i ∈ S, z i * D.incidentMass S z i

/-- Before placing pivot i, the outer cost Cᵢ of Section 2.2 charges λ times the price of arcs
from T to L and credits the price of crossing holes. -/
def outerCost (L T : Finset V) :=
  τ.lam K * D.prodEdges z T L - D.prodHoles z T L

/-- Equation (5) asks for outer blocks at each pivot, possibly empty and excluding the pivot,
whose costs Cᵢ weighted by zᵢ sum to at most μH. -/
def OuterEstimate : Prop :=
  ∃ L T : V → Finset V, (∀ i ∈ S, D.Flanks S i (L i) (T i)) ∧
    (∑ i ∈ S, z i * D.outerCost z τ (L i) (T i)) ≤ τ.mu K * D.holeMoment S z

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Swapping the two sets preserves the price of ordered holes, so either side can supply the
first endpoint when counting holes through the pivot. -/
lemma prodHoles_comm (T L : Finset V) : D.prodHoles z T L = D.prodHoles z L T := by
  unfold prodHoles
  rw [sum_comm]
  exact sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦
    if_congr ⟨D.flip,D.flip⟩ (mul_comm _ _) rfl

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Expanding Iᵢ over the possible second endpoints in S lets us test which holes contribute
positive price. -/
lemma incident_eq (i : V) :
    D.incidentMass S z i = ∑ j ∈ S, if D.gap i j then z i*z j else 0 := by
  rw [incidentMass,prodHoles,sum_singleton]

/-- With nonnegative masses on S, every pivot in S has nonnegative incident price Iᵢ, so no term
can cancel a positive contribution to H. -/
lemma incident_nn (hz : ∀ x ∈ S, 0 ≤ z x) {i : V} (hi : i ∈ S) :
    0 ≤ D.incidentMass S z i := by
  rw [D.incident_eq]
  exact sum_nonneg fun j hj ↦ by split; exact mul_nonneg (hz i hi) (hz j hj); exact le_rfl

/-- For nonnegative masses, H is positive exactly when some hole has two positive-mass ends. -/
lemma moment_pos_iff (hz : ∀ x ∈ S, 0 ≤ z x) :
    0 < D.holeMoment S z ↔ ∃ i ∈ S, ∃ j ∈ S, D.gap i j ∧ 0 < z i ∧ 0 < z j := by
  unfold holeMoment
  rw [sum_pos_iff_of_nonneg (fun i hi ↦ mul_nonneg (hz i hi) (D.incident_nn S z hz hi))]
  constructor
  · rintro ⟨i,hi,h⟩
    have hp := pos_of_mul_pos_right h (hz i hi)
    rw [D.incident_eq,sum_pos_iff_of_nonneg (fun j hj ↦
      by split; exact mul_nonneg (hz i hi) (hz j hj); exact le_rfl)] at hp
    obtain ⟨j,hj,e⟩ := hp
    split at e
    · exact ⟨i,hi,j,hj,by assumption,pos_of_mul_pos_left e (hz j hj),
        pos_of_mul_pos_right e (hz i hi)⟩
    exact (lt_irrefl _ e).elim
  rintro ⟨i,hi,j,hj,g,pi,pj⟩
  refine ⟨i,hi,mul_pos pi ?_⟩
  rw [D.incident_eq]
  exact sum_pos' (fun k hk ↦ by split; exact mul_nonneg pi.le (hz k hk); exact le_rfl)
    ⟨j,hj,by rw [ite_eq_left g]; exact mul_pos pi pj⟩

/-- Nonnegative masses give H ≥ 0, leaving the zero and positive cases in the cut argument of
Lemma 3. -/
lemma moment_nn (hz : ∀ x ∈ S, 0 ≤ z x) : 0 ≤ D.holeMoment S z :=
  sum_nonneg fun i hi ↦ mul_nonneg (hz i hi) (D.incident_nn S z hz hi)

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Reversing the ordered holes in Section 3.3 shows that the diagonal weights zᵢzⱼ² sum to H
even though its definition squares the first mass. -/
lemma moment_reverse :
    (∑ i ∈ S, ∑ j ∈ S, if D.gap i j then z i*z j^2 else 0) = D.holeMoment S z := by
  rw [sum_comm]
  simp only [holeMoment,incident_eq,mul_sum,mul_ite,mul_zero]
  exact sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦
    if_congr ⟨D.flip,D.flip⟩ (by ring) rfl

/-- At unit masses each hole contributes once at each end, so the correction term H becomes
twice the hole count γ. -/
lemma moment_unit : D.holeMoment S (fun _ ↦ (1:ℚ)) = 2*D.gamma S := by
  simp only [holeMoment,incident_eq,one_mul,gamma,missing]
  ring

/-- For real masses, summing over orderedGaps with the first mass squared recovers H from the
two orientations of each hole. -/
lemma moment_weighted (w : V → ℝ) :
    D.holeMoment S w = ∑ e ∈ D.orderedGaps S, (w e.1)^2*w e.2 := by
  simp only [orderedGaps,sum_filter,sum_product,holeMoment,incident_eq,mul_sum,mul_ite,mul_zero]
  exact sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ if_congr Iff.rfl (by ring) rfl

/-- Counting ordered holes on S × S gives twice weightedGamma, the price γ_z of unordered holes
in Section 2.1. -/
lemma prodHoles_weighted (w : V → ℝ) :
    D.prodHoles w S S = 2*D.weightedGamma S w := by
  simp only [weightedGamma,pairWeight,orderedGaps,sum_filter,sum_product,prodHoles]
  ring

/-- When W is positive, fixing the credit multiplier t on Iᵢ before averaging gives a
positive-mass pivot meeting the adjusted cost bound at the chosen slope p/q. -/
lemma pivot_at (hz : ∀ x ∈ S, 0 ≤ z x) (hw : 0 < vertexMass S z)
    (est : D.OuterEstimate S z τ) (t : K) :
    ∃ i ∈ S, 0 < z i ∧ ∃ L T, D.Flanks S i L T ∧
      vertexMass S z * (D.outerCost z τ L T - t * D.incidentMass S z i) ≤
        (τ.mu K - t) * D.holeMoment S z := by
  obtain ⟨L,T,hf,he⟩ := est
  let W := vertexMass S z
  let c := (τ.mu K-t)*D.holeMoment S z
  let f := fun i ↦ D.outerCost z τ (L i) (T i)-t*D.incidentMass S z i
  by_contra! bad
  have gt (i) (hi : i ∈ S) (hp : 0 < z i) : c < W*f i :=
    bad i hi hp _ _ (hf i hi)
  obtain ⟨i,hi,hp⟩ := (sum_pos_iff_of_nonneg hz).mp hw
  have h : (∑ j ∈ S, z j*c) < ∑ j ∈ S, z j*(W*f j) := by
    refine sum_lt_sum ?_ ?_
    swap
    · exact ⟨i,hi,mul_lt_mul_of_pos_left (gt i hi hp) hp⟩
    intro j hj
    rcases (hz j hj).eq_or_lt with e | e
    · simp [← e]
    exact mul_le_mul_of_nonneg_left (gt j hj e).le e.le
  rw [← sum_mul] at h
  have id : (∑ j ∈ S, z j*(W*f j)) =
      W*((∑ j ∈ S, z j*D.outerCost z τ (L j) (T j))-t*D.holeMoment S z) := by
    simp only [holeMoment,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun j _ ↦ by unfold f; ring
  rw [id] at h
  change W*c < W*_ at h
  unfold c at h
  linarith only [lt_of_mul_lt_mul_left h hw.le,he]

/-- When H vanishes and S has at least two vertices, putting a zero-mass vertex or a source
alone on the left gives a proper cut of zero cost. -/
lemma zero_cut (hz : ∀ x ∈ S, 0 ≤ z x) (hn : 2 ≤ S.card)
    (hm : D.holeMoment S z = 0) :
    ∃ L T, Proper S L T ∧ D.outerCost z τ L T = 0 := by
  have ex : ∃ i ∈ S, z i = 0 ∨ (∀ j ∈ S, ¬D.edge j i ∧ ¬D.gap j i) := by
    by_cases h : ∃ i ∈ S, z i = 0
    · obtain ⟨i,hi,e⟩ := h
      exact ⟨i,hi,Or.inl e⟩
    have hp (i) (hi : i ∈ S) := lt_of_le_of_ne (hz i hi)
      (fun e ↦ h ⟨i,hi,e.symm⟩)
    have hg (i) (hi : i ∈ S) (j) (hj : j ∈ S) (g : D.gap i j) : False := by
      have pos := (D.moment_pos_iff S z hz).mpr ⟨i,hi,j,hj,g,hp i hi,hp j hj⟩
      exact (ne_of_gt pos) hm
    obtain ⟨i,hi,e⟩ := D.source_of_no_gap S (card_pos.mp (by omega)) hg
    exact ⟨i,hi,Or.inr fun j hj ↦ ⟨e j hj,hg j hj i hi⟩⟩
  obtain ⟨i,hi,h⟩ := ex
  refine ⟨{i},S.erase i,⟨singleton_nonempty _,card_pos.mp (by
    rw [card_erase_of_mem hi]; omega),by simp,by rw [singleton_union,insert_erase hi]⟩,?_⟩
  simp only [outerCost,prodEdges,prodHoles,sum_singleton,mul_sum,← sum_sub_distrib]
  apply sum_eq_zero
  intro j hj
  rcases h with e | e
  · simp [e]
  simp [(e j (mem_erase.mp hj).2).1,(e j (mem_erase.mp hj).2).2]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Neither placement of the pivot adds a backward arc, and each incident hole crosses in
exactly one of the two placements. -/
lemma place_pivot {i : V} (hi : i ∈ S) {L T : Finset V} (hf : D.Flanks S i L T) :
    D.outerCost z τ (insert i L) T + D.outerCost z τ L (insert i T) =
      2*D.outerCost z τ L T - D.incidentMass S z i := by
  obtain ⟨hd,hu,hl,hr⟩ := hf
  have ne : i ∉ L ∪ T := by simp [hu]
  rw [mem_union,not_or] at ne
  have inc : D.incidentMass S z i = D.prodHoles z L {i} + D.prodHoles z T {i} := by
    rw [incidentMass,D.prodHoles_comm z L,D.prodHoles_comm z T]
    simp only [prodHoles,sum_singleton,← sum_union hd,hu]
    simpa using (sum_erase_add S (fun j ↦ if D.gap i j then z i*z j else 0) hi).symm
  have el : D.prodEdges z T (insert i L) = D.prodEdges z T L := by
    refine sum_congr rfl fun j hj ↦ ?_
    rw [sum_insert ne.1,ite_eq_right (hr j hj),zero_add]
  have er : D.prodEdges z (insert i T) L = D.prodEdges z T L := by
    rw [prodEdges,sum_insert ne.2,sum_eq_zero (fun j hj ↦ ite_eq_right (hl j hj)),zero_add]
    rfl
  rw [inc,D.prodHoles_comm z L]
  unfold outerCost
  rw [el,er,D.prodHoles_comm z T (insert i L),D.prodHoles_comm z T {i}]
  have hs := D.prodHoles_comm z L T
  simp only [prodHoles,sum_singleton,sum_insert ne.1,sum_insert ne.2] at hs ⊢
  rw [hs]
  ring

/-- For positive H the cheaper placement after averaging with half credit gives a negative cost
and hence a proper cut, while zero_cut handles H = 0. -/
lemma binary_of_outer (hz : ∀ x ∈ S, 0 ≤ z x) (hn : 2 ≤ S.card)
    (est : D.OuterEstimate S z τ) :
    ∃ L T, Proper S L T ∧
      vertexMass S z * D.outerCost z τ L T ≤ (τ.mu K-1/2)*D.holeMoment S z := by
  rcases (D.moment_nn S z hz).eq_or_lt with hm | hm
  · obtain ⟨L,T,hp,e⟩ := D.zero_cut S z τ hz hn hm.symm
    exact ⟨L,T,hp,by simp [e,← hm]⟩
  have hw : 0 < vertexMass S z := by
    obtain ⟨i,hi,_,_,_,h,_⟩ := (D.moment_pos_iff S z hz).mp hm
    exact sum_pos' hz ⟨i,hi,h⟩
  obtain ⟨i,hi,_,L,T,hf,h⟩ := D.pivot_at S z τ hz hw est (1/2)
  have e := congrArg (fun x ↦ vertexMass S z * x) (D.place_pivot S z τ hi hf)
  have neg := mul_neg_of_neg_of_pos (sub_neg.mpr (τ.positive (K := K)).2.1) hm
  have ne : i ∉ L ∪ T := by simp [hf.2.1]
  rw [mem_union,not_or] at ne
  by_cases a : vertexMass S z * D.outerCost z τ (insert i L) T ≤
      (τ.mu K-1/2)*D.holeMoment S z
  · refine ⟨insert i L,T,⟨insert_nonempty _ _,?_,?_,?_⟩,a⟩
    · apply nonempty_iff_ne_empty.mpr
      intro he
      have b := a.trans_lt neg
      simp [he,outerCost,prodEdges,prodHoles] at b
    · exact disjoint_insert_left.mpr ⟨ne.2,hf.1⟩
    rw [insert_union,hf.2.1,insert_erase hi]
  have b : vertexMass S z * D.outerCost z τ L (insert i T) ≤
      (τ.mu K-1/2)*D.holeMoment S z := by linarith only [h,e,lt_of_not_ge a]
  refine ⟨L,insert i T,⟨?_,insert_nonempty _ _,?_,?_⟩,b⟩
  · apply nonempty_iff_ne_empty.mpr
    intro he
    have c := b.trans_lt neg
    simp [he,outerCost,prodEdges,prodHoles] at c
  · exact disjoint_insert_right.mpr ⟨ne.1,hf.1⟩
  rw [union_comm,insert_union,union_comm T,hf.2.1,insert_erase hi]

/-- Keeping the pivot alone between the outer blocks gives the full credit Iᵢ in Lemma 3 even
when the total mass is zero. -/
lemma singleton_of_outer (hz : ∀ x ∈ S, 0 ≤ z x) (hn : S.Nonempty)
    (est : D.OuterEstimate S z τ) :
    ∃ i ∈ S, ∃ L T, D.Flanks S i L T ∧
      vertexMass S z * (D.outerCost z τ L T - D.incidentMass S z i) ≤
        (τ.mu K-1)*D.holeMoment S z := by
  by_cases hw : 0 < vertexMass S z
  · obtain ⟨i,hi,_,L,T,hf,h⟩ := D.pivot_at S z τ hz hw est 1
    exact ⟨i,hi,L,T,hf,by simpa using h⟩
  have h0 := le_antisymm (le_of_not_gt hw) (sum_nonneg hz)
  have hm : D.holeMoment S z = 0 := by
    apply le_antisymm _ (D.moment_nn S z hz)
    by_contra! h
    obtain ⟨i,hi,_,_,_,hp,_⟩ := (D.moment_pos_iff S z hz).mp h
    exact hw (sum_pos' hz ⟨i,hi,hp⟩)
  obtain ⟨i,hi⟩ := hn
  obtain ⟨L,T,hf,_⟩ := est
  exact ⟨i,hi,L i,T i,hf i hi,by simp [hm,h0]⟩

/-- From (5) on S alone, the cut step of Lemma 3 gives (6) with saving (3p − 2q)H and two
nonempty sides even if one has zero mass. -/
lemma scaled_cut_of_outer (hz : ∀ x ∈ S, 0 ≤ z x) (hn : 2 ≤ S.card)
    (est : D.OuterEstimate S z τ) :
    ∃ L T, Proper S L T ∧
      2*τ.q K*vertexMass S z*D.prodEdges z T L + (3*τ.p K-2*τ.q K)*D.holeMoment S z ≤
        2*τ.p K*vertexMass S z*D.prodHoles z T L := by
  obtain ⟨L,T,hp,h⟩ := D.binary_of_outer S z τ hz hn est
  refine ⟨L,T,hp,?_⟩
  cases τ <;> simp only [outerCost,Scale.mu,Scale.lam,Scale.p,Scale.q] at h ⊢ <;>
    linarith only [h]

/-- The three blocks in (8) of Lemma 3 separate holes of price Uᵢ, including every hole at the
singleton pivot, giving the saving (2p − q)H for recursion. -/
lemma scaled_split_of_outer (hz : ∀ x ∈ S, 0 ≤ z x) (hn : S.Nonempty)
    (est : D.OuterEstimate S z τ) :
    ∃ i ∈ S, ∃ L T, D.Flanks S i L T ∧
      τ.q K*vertexMass S z*D.prodEdges z T L + (2*τ.p K-τ.q K)*D.holeMoment S z ≤
        τ.p K*vertexMass S z*(D.prodHoles z T L+D.incidentMass S z i) := by
  obtain ⟨i,hi,L,T,hf,h⟩ := D.singleton_of_outer S z τ hz hn est
  refine ⟨i,hi,L,T,hf,?_⟩
  cases τ <;> simp only [outerCost,Scale.mu,Scale.lam,Scale.p,Scale.q] at h ⊢ <;>
    linarith only [h]
