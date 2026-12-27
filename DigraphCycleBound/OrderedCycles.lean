module

public import DigraphCycleBound

@[expose] public section

/-! Section 6, Proposition 8. In an ordered join of m directed four-cycles, counting the copies
split by a cut gives the exact minimum of e − tu and a limit on the saving at order 4m. Read
DigraphCycleBound/MatchingHoles.lean next for the matching-hole bound that these joins meet with
equality. -/

open Finset
open scoped Classical
noncomputable section
namespace CycleBound.Graph.OrderedCycles

/-- A vertex label (i, a) gives the copy number i and the position a in that copy. -/
abbrev Vertex := ℕ × ℕ
/-- The vertex set S in Proposition 8 consists of positions 0 through 3 in each of the m copies
numbered from 0. -/
def vertices (m : ℕ) := range m ×ˢ FourCycle.vertices
/-- An arc goes from any earlier copy to any later copy or follows the directed four-cycle
within a copy. -/
def arc (x y : Vertex) := x.1 < y.1 ∨ (x.1 = y.1 ∧ FourCycle.E x.2 y.2)

/-- The arc rule gives a 3-free graph whose restriction to vertices m is the ordered join in
Proposition 8. -/
def graph : Graph Vertex where
  edge := arc
  asymm := by
    intro x y a b
    rcases a with a | ⟨a,e⟩ <;> rcases b with b | ⟨b,f⟩
    · omega
    · omega
    · omega
    exact FourCycle.four.asymm e f
  triangle := by
    intro x y z a b c
    rcases a with a | ⟨a,e⟩ <;> rcases b with b | ⟨b,f⟩ <;>
      rcases c with c | ⟨c,g⟩ <;> try omega
    exact FourCycle.four.triangle e f g

/-- Every vertex of an earlier copy sends an arc to every vertex of a later copy, so two split
copies force a backward arc between them. -/
lemma cross {i j : ℕ} (h : i < j) (a b : ℕ) : graph.edge (i,a) (j,b) :=
  Or.inl h

/-- Within a copy the four-cycle alone determines adjacency in each direction, so the attaining
cut can be checked on the first cycle. -/
lemma same (i a b : ℕ) : graph.edge (i,a) (i,b) ↔ FourCycle.E a b := by
  simp [graph,arc]

/-- Two vertices form a hole precisely when they belong to the same copy and form a hole in that
four-cycle. -/
lemma gaps (i a j b : ℕ) :
    graph.gap (i,a) (j,b) ↔ i = j ∧ FourCycle.four.gap a b := by
  rcases lt_trichotomy i j with h | rfl | h
  · simp [gap,cross h,h.ne]
  · simp [gap,same,FourCycle.four]
  simp [gap,cross h,h.ne']

/-- The m copies give order n = 4m for the fixed-order test in Proposition 8. -/
lemma order (m : ℕ) : (vertices m).card = 4*m := by
  rw [vertices,card_product,card_range,FourCycle.size,mul_comm]

/-- Grouping ordered vertex pairs by their two copy numbers lets us count contributions within
and between copies separately. -/
lemma blocks (m : ℕ) (f : Vertex → Vertex → ℚ) :
    (∑ x ∈ vertices m, ∑ y ∈ vertices m, f x y) =
      ∑ i ∈ range m, ∑ j ∈ range m,
        ∑ a ∈ FourCycle.vertices, ∑ b ∈ FourCycle.vertices, f (i,a) (j,b) := by
  simp only [vertices,sum_product]
  exact sum_congr rfl fun _ _ ↦ sum_comm

/-- Each copy contributes its two diagonals to γ, giving 2m holes in all. -/
lemma holes (m : ℕ) : graph.gamma (vertices m) = 2*m := by
  have e : FourCycle.four.missing FourCycle.vertices FourCycle.vertices = 4 := by
    have h := FourCycle.holes
    unfold gamma at h
    linarith
  have h : graph.missing (vertices m) (vertices m) = ∑ _i ∈ range m, (4 : ℚ) := by
    rw [missing,blocks]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [sum_eq_single_of_mem i hi]
    · simp only [gaps,true_and]; exact e
    intro j _ hji
    simp [gaps,hji.symm]
  rw [gamma,h,sum_const,card_range,nsmul_eq_mul]
  ring

/-- A coloring records membership in the right side of the cut. -/
def side (m : ℕ) (r : Vertex → Prop) := (vertices m).filter r

/-- Copy i is split when it has a vertex on the right, where r holds, and another on the left. -/
def divided (r : Vertex → Prop) (i : ℕ) :=
  (∃ a ∈ FourCycle.vertices, r (i,a)) ∧ (∃ b ∈ FourCycle.vertices, ¬r (i,b))

/-- The indices of the split copies form the set whose size is k in the proof of Proposition 8. -/
def splits (m : ℕ) (r : Vertex → Prop) := (range m).filter (divided r)

/-- For a relation R, this counts pairs from the right of copy i to the left of copy j that
satisfy R, giving their contribution to e for arcs or u for holes. -/
def entry (r : Vertex → Prop) (R : Vertex → Vertex → Prop) (i j : ℕ) :=
  ∑ a ∈ FourCycle.vertices, ∑ b ∈ FourCycle.vertices,
    if r (i,a) ∧ ¬r (j,b) ∧ R (i,a) (j,b) then (1:ℚ) else 0

/-- Summing the counts for all ordered pairs of copies recovers the full right-to-left count for
either arcs or holes. -/
lemma decompose (m : ℕ) (r : Vertex → Prop) (R : Vertex → Vertex → Prop) :
    (∑ x ∈ side m r, ∑ y ∈ side m (fun v ↦ ¬r v), if R x y then (1:ℚ) else 0) =
      ∑ i ∈ range m, ∑ j ∈ range m, entry r R i j := by
  refine Eq.trans ?_ (blocks m (fun x y ↦ if r x ∧ ¬r y ∧ R x y then 1 else 0))
  simp only [side,sum_filter]
  refine sum_congr rfl fun x _ ↦ ?_
  by_cases h : r x
  · rw [ite_eq_left h]
    refine sum_congr rfl fun y _ ↦ ?_
    by_cases e : r y <;> simp [h,e]
  simp [h]

/-- A split copy contributes at least one backward arc and at most two crossing holes
internally, while an intact copy contributes neither. -/
lemma internal (r : Vertex → Prop) (i : ℕ) :
    (if divided r i then (1:ℚ) else 0) ≤ entry r graph.edge i i ∧
    entry r graph.gap i i ≤ (if divided r i then (2:ℚ) else 0) := by
  simp only [entry,divided,FourCycle.vertices,exists_mem_insert,mem_singleton,exists_eq_left]
  norm_num [sum_insert,graph,arc,gap,FourCycle.E,-sum_boole]
  by_cases h₀ : r (i,0) <;> by_cases h₁ : r (i,1) <;>
    by_cases h₂ : r (i,2) <;> by_cases h₃ : r (i,3) <;> norm_num [h₀,h₁,h₂,h₃]

/-- The right side of an earlier split copy sends at least one backward arc to the left side of
a later split copy. -/
lemma penalty (r : Vertex → Prop) (i j : ℕ) (h : i < j)
    (hi : divided r i) (hj : divided r j) : 1 ≤ entry r graph.edge i j := by
  obtain ⟨a,ha,ra⟩ := hi.1
  obtain ⟨b,hb,lb⟩ := hj.2
  let f := fun x y ↦ if r (i,x) ∧ ¬r (j,y) ∧ graph.edge (i,x) (j,y) then (1:ℚ) else 0
  have nn (x y) : 0 ≤ f x y := by unfold f; split <;> norm_num
  calc
    (1:ℚ) = f a b := by simp [f,ra,lb,cross h]
    _ ≤ ∑ y ∈ FourCycle.vertices, f a y := single_le_sum (fun y _ ↦ nn a y) hb
    _ ≤ entry r graph.edge i j := single_le_sum
      (f := fun x ↦ ∑ y ∈ FourCycle.vertices, f x y)
      (fun x _ ↦ sum_nonneg fun y _ ↦ nn x y) ha

/-- Each count is nonnegative, so discarding terms outside the split copies preserves a lower
bound on backward arcs. -/
lemma entry_nn (r : Vertex → Prop) (R : Vertex → Vertex → Prop) (i j : ℕ) :
    0 ≤ entry r R i j :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by split <;> norm_num

/-- Every split copy costs at least one internal arc. Between two
distinct split copies the earlier one also sends a backward arc. -/
lemma split_pair (r : Vertex → Prop) (i j : ℕ) (hi : divided r i) (hj : divided r j) :
    1 + (if i = j then (1:ℚ) else 0) ≤ entry r graph.edge i j + entry r graph.edge j i := by
  rcases lt_trichotomy i j with h | rfl | h
  · rw [ite_eq_right h.ne,add_zero]
    exact (penalty r i j h hi hj).trans (le_add_of_nonneg_right (entry_nn _ _ _ _))
  · rw [ite_eq_left rfl]
    have h := (internal r i).1
    rw [ite_eq_left hi] at h
    exact add_le_add h h
  rw [ite_eq_right h.ne',add_zero]
  exact (penalty r j i h hj hi).trans (le_add_of_nonneg_left (entry_nn _ _ _ _))

/-- With k split copies, e counts at least one backward arc per split copy and one more per
unordered pair of split copies. -/
lemma edge_bound (m : ℕ) (r : Vertex → Prop) :
    let k : ℚ := (splits m r).card
    k + k*(k-1)/2 ≤ graph.edges (side m r) (side m (fun v ↦ ¬r v)) := by
  let K := splits m r
  let f := entry r graph.edge
  have sub : K ⊆ range m := filter_subset _ _
  have restrict : (∑ i ∈ K, ∑ j ∈ K, f i j) ≤ ∑ i ∈ range m, ∑ j ∈ range m, f i j := by
    refine (sum_le_sum (s := K) (g := fun i ↦ ∑ j ∈ range m, f i j)
      fun i _ ↦ sum_le_sum_of_subset_of_nonneg sub fun j _ _ ↦ entry_nn r graph.edge i j).trans ?_
    exact sum_le_sum_of_subset_of_nonneg sub fun i _ _ ↦ sum_nonneg fun j _ ↦ entry_nn _ _ i j
  have b : (∑ i ∈ K, ∑ j ∈ K, (1 + if i = j then (1:ℚ) else 0)) ≤
      ∑ i ∈ K, ∑ j ∈ K, (f i j + f j i) :=
    sum_le_sum fun i hi ↦ sum_le_sum fun j hj ↦
      split_pair r i j (mem_filter.mp hi).2 (mem_filter.mp hj).2
  have swap : (∑ i ∈ K, ∑ j ∈ K, f j i) = ∑ i ∈ K, ∑ j ∈ K, f i j := sum_comm
  have diag : (∑ i ∈ K, ∑ j ∈ K, if i = j then (1:ℚ) else 0) = K.card := by
    calc
      _ = ∑ _i ∈ K, (1:ℚ) := sum_congr rfl fun i hi ↦ by simp [hi]
      _ = _ := by simp
  simp only [sum_add_distrib,swap,diag,sum_const,nsmul_eq_mul,mul_one] at b
  dsimp only
  rw [edges,decompose]
  apply le_trans _ restrict
  change (K.card : ℚ) + K.card*(K.card-1)/2 ≤ _
  linarith only [b]

/-- Distinct copies contribute zero to the crossing hole count, leaving only the terms with
equal copy indices. -/
lemma no_cross_gap (r : Vertex → Prop) {i j : ℕ} (h : i ≠ j) :
    entry r graph.gap i j = 0 := by simp [entry,gaps,h]

/-- Only split copies supply crossing holes, so u is at most twice the number of split copies. -/
lemma hole_bound (m : ℕ) (r : Vertex → Prop) :
    graph.missing (side m r) (side m (fun v ↦ ¬r v)) ≤ 2*(splits m r).card := by
  rw [missing,decompose]
  calc
    _ ≤ ∑ i ∈ range m, if divided r i then (2:ℚ) else 0 := by
      refine sum_le_sum fun i hi ↦ ?_
      rw [sum_eq_single_of_mem i hi (fun j _ h ↦ no_cross_gap r (Ne.symm h))]
      exact (internal r i).2
    _ = _ := by rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]; rfl

/-- Taking membership in T as the coloring gives both the lower bound on e and the upper bound
on u for any proper cut (L, T). -/
lemma counts (m : ℕ) {L T : Finset Vertex} (hp : Proper (vertices m) L T) :
    let k : ℚ := (splits m (· ∈ T)).card
    k + k*(k-1)/2 ≤ graph.edges T L ∧ graph.missing T L ≤ 2*k := by
  obtain ⟨_,_,hd,hu⟩ := hp
  have a : side m (· ∈ T) = T := by
    ext v
    simp only [side,mem_filter,← hu,mem_union]
    exact ⟨And.right,fun h ↦ ⟨Or.inr h,h⟩⟩
  have b : side m (fun v ↦ v ∉ T) = L := by
    ext v
    simp only [side,mem_filter,← hu,mem_union]
    exact ⟨fun h ↦ h.1.resolve_right h.2,fun h ↦ ⟨Or.inl h,disjoint_left.mp hd h⟩⟩
  have e := edge_bound m (· ∈ T)
  have u := hole_bound m (· ∈ T)
  rw [a,b] at e u
  exact ⟨e,u⟩

/-- For 1/2 ≤ t ≤ 1 the cost bound from k split copies is smallest at k = 1, even allowing k =
0. -/
lemma scalar (k : ℕ) (t : ℝ) (ht : 1/2 ≤ t) (hu : t ≤ 1) :
    1-2*t ≤ (k:ℝ) + k*(k-1)/2 - t*(2*k) := by
  rcases k with _ | _ | k
  · norm_num; linarith
  · norm_num; linarith
  push_cast
  linarith only [sq_nonneg (k:ℝ),Nat.cast_nonneg (α := ℝ) k,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sub_nonneg.mpr hu),hu]

/-- The counting argument in Proposition 8 gives e − tu ≥ 1 − 2t for every proper cut of the
join when 1/2 ≤ t ≤ 1. -/
theorem lower (m : ℕ) (t : ℝ) (ht : 1/2 ≤ t) (hu : t ≤ 1)
    {L T : Finset Vertex} (hp : Proper (vertices m) L T) :
    1-2*t ≤ (graph.edges T L : ℝ) - t * graph.missing T L := by
  obtain ⟨a,b⟩ := counts m hp
  have e := (Rat.cast_le (K := ℝ)).mpr a
  have u := (Rat.cast_le (K := ℝ)).mpr b
  push_cast at e u
  exact (scalar (splits m (· ∈ T)).card t ht hu).trans
    (sub_le_sub e (mul_le_mul_of_nonneg_left u (by linarith)))

/-- The attaining cut puts positions 2 and 3 of the first copy and all later copies in T,
leaving positions 0 and 1 in L. -/
def right (x : Vertex) := 0 < x.1 ∨ 2 ≤ x.2

/-- For this cut only the first copy contributes to the count of a relation R if no vertex in a
later copy is related by R to one in the first. -/
lemma first_only (m : ℕ) (hm : 0 < m) (R : Vertex → Vertex → Prop)
    (back : ∀ i a b, 0 < i → ¬R (i,a) (0,b)) :
    (∑ i ∈ range m, ∑ j ∈ range m, entry right R i j) = entry right R 0 0 := by
  have h : 0 ∈ range m := mem_range.mpr hm
  have col (i j : ℕ) (hj : j ≠ 0) : entry right R i j = 0 := by
    simp [entry,right,Nat.pos_of_ne_zero hj]
  rw [sum_eq_single_of_mem 0 h]
  · exact sum_eq_single_of_mem 0 h fun j _ hj ↦ col 0 j hj
  intro i _ hi
  rw [sum_eq_single_of_mem 0 h (fun j _ hj ↦ col i j hj)]
  simp [entry,back i _ _ (Nat.pos_of_ne_zero hi)]

/-- Consecutive pairs in the first copy attain one backward arc and two holes. -/
theorem attain (m : ℕ) (hm : 0 < m) :
    ∃ L T, Proper (vertices m) L T ∧ graph.edges T L = 1 ∧ graph.missing T L = 2 := by
  refine ⟨side m (fun v ↦ ¬right v),side m right,⟨⟨(0,0),?_⟩,⟨(0,2),?_⟩,?_,?_⟩,?_,?_⟩
  · simp [side,vertices,FourCycle.vertices,right,hm]
  · simp [side,vertices,FourCycle.vertices,right,hm]
  · apply disjoint_left.mpr
    intro x a b
    simp only [side,mem_filter] at a b
    exact a.2 b.2
  · ext x
    by_cases h : right x <;> simp [side,h]
  · rw [edges,decompose,first_only m hm graph.edge (fun i a b hi ↦
      graph.asymm (cross hi b a))]
    norm_num [entry,FourCycle.vertices,right,same,FourCycle.E,sum_insert,-sum_boole]
  rw [missing,decompose,first_only m hm graph.gap (fun i a b hi g ↦ g.2.2 (cross hi b a))]
  norm_num [entry,FourCycle.vertices,right,gap,graph,arc,FourCycle.E,sum_insert,-sum_boole]

/-- Proposition 8 gives minimum cost e − tu = 1 − 2t over proper cuts of any nonempty ordered
join of directed four-cycles for 1/2 ≤ t ≤ 1. -/
theorem minimum_cost (m : ℕ) (hm : 0 < m) (t : ℝ) (ht : 1/2 ≤ t) (hu : t ≤ 1) :
    IsLeast {z : ℝ | ∃ L T, Proper (vertices m) L T ∧
      z = (graph.edges T L : ℝ) - t * graph.missing T L} (1-2*t) := by
  obtain ⟨L,T,hp,e,u⟩ := attain m hm
  refine ⟨⟨L,T,hp,by rw [e,u]; push_cast; ring⟩,?_⟩
  rintro _ ⟨A,B,h,rfl⟩
  exact lower m t ht hu h

/-- Proposition 8 bounds the coefficient c of the saving cγ/n in a universal cut inequality by
4t − 2 at each order 4m with m ≥ 1 and 1/2 ≤ t ≤ 1, even when testing only graphs on pairs of
natural numbers. -/
theorem binary_ceiling (m : ℕ) (hm : 0 < m) (t c : ℝ)
    (ht : 1/2 ≤ t) (hu : t ≤ 1)
    (h : ∀ (D : Graph Vertex) (S : Finset Vertex), S.card = 4*m →
      ∃ L T, Proper S L T ∧ (D.edges T L : ℝ) ≤
        t * D.missing T L - c * D.gamma S / S.card) :
    c ≤ 4*t-2 := by
  obtain ⟨L,T,hp,hc⟩ := h graph (vertices m) (order m)
  rw [holes,order] at hc
  push_cast at hc
  have pos : 0 < (m:ℝ) := by exact_mod_cast hm
  have eq : c*(2*(m:ℝ))/(4*m) = c/2 := by field_simp; ring
  rw [eq] at hc
  linarith only [hc,lower m t ht hu hp]
