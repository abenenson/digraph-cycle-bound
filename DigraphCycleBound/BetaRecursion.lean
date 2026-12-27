module

public import DigraphCycleBound

@[expose] public section

/-! This file proves the recursion (26) of Section 7.2 for n ≥ 2 by minimizing the combined cost
of backward arcs across a proper cut and optimal deletions within its two sides. A vertex of
least rank after an optimal deletion can form the first side alone. Read MatchingHoles.lean next
for the child inequality (27) when the holes form a matching. -/

open Finset
open scoped Classical
noncomputable section
namespace CycleBound.Graph

variable {V : Type*} (D : Graph V) (S : Finset V)

/-- Every rank, including one with ties, pays at least the deletion minimum. -/
lemma beta_le_losses (p : V → ℚ) : (D.beta S : ℚ) ≤ D.losses p S S := by
  have h : D.beta S ≤ (D.back S p).card := Nat.sInf_le ⟨_,D.is_feedback S p,rfl⟩
  rw [D.loss_card S p]
  exact_mod_cast h

/-- The minimum over feasible deletions is attained by a unit-interval rank. -/
theorem beta_rank :
    ∃ p : V → ℚ, (∀ x, UnitFrac (p x)) ∧ D.losses p S S = (D.beta S : ℚ) := by
  obtain ⟨F,hf,hcard⟩ := D.minimum S
  let R := fun u v : V ↦ (u,v) ∈ D.arcs S ∧ (u,v) ∉ F
  let pred := fun v ↦ S.filter fun u ↦ Relation.TransGen R u v
  let p := fun v ↦ ((pred v).card : ℚ) / ((S.card : ℚ) + 1)
  have den : 0 < (S.card : ℚ) + 1 := by positivity
  have inc (u v : V) (e : R u v) : p u < p v := by
    have hu : u ∈ S := (mem_product.mp (mem_filter.mp e.1).1).1
    have sub : pred u ⊂ pred v := by
      constructor
      · intro x hx
        obtain ⟨hs,path⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨hs,.tail path e⟩
      intro h
      have mem : u ∈ pred v := mem_filter.mpr ⟨hu,.single e⟩
      exact hf.2 u (mem_filter.mp (h mem)).2
    exact (div_lt_div_iff_of_pos_right den).mpr (Nat.cast_lt.mpr (card_lt_card sub))
  have sub : D.back S p ⊆ F := by
    rintro ⟨u,v⟩ h
    obtain ⟨ha,hle⟩ := mem_filter.mp h
    by_contra hn
    exact (not_lt.mpr hle) (inc u v ⟨ha,hn⟩)
  refine ⟨p,?_,le_antisymm ?_ (D.beta_le_losses S p)⟩
  · intro v
    have le : (pred v).card ≤ S.card := card_le_card (filter_subset _ _)
    exact ⟨div_nonneg (Nat.cast_nonneg _) den.le,
      (div_le_one den).mpr ((Nat.cast_le.mpr le).trans (le_add_of_nonneg_right zero_le_one))⟩
  rw [D.loss_card S p,← hcard]
  exact_mod_cast card_le_card sub

/-- For any proper ordered cut, placing an optimal order of L before one of T costs the two
child minima plus exactly the arcs from T to L, giving the upper bound on β(S) in (26). -/
theorem beta_le_cut {L T : Finset V} (hp : Proper S L T) :
    (D.beta S : ℚ) ≤ D.edges T L + D.beta L + D.beta T := by
  obtain ⟨p,hp',a⟩ := D.beta_rank L
  obtain ⟨q,hq,b⟩ := D.beta_rank T
  obtain ⟨_,_,hd,hu⟩ := hp
  have le := D.beta_le_losses S (joinRank L p q)
  rw [← hu,D.concatenate L T hd p q hp' hq,a,b] at le
  rw [← hu]
  linarith only [le]

/-- Any rank pays at least the two child minima plus the arcs from T to L whose ranks fail to
increase strictly. -/
lemma cut_le_losses {L T : Finset V} (hp : Proper S L T) (p : V → ℚ) :
    D.losses p T L + D.beta L + D.beta T ≤ D.losses p S S := by
  have nn : 0 ≤ D.losses p L T :=
    sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by split <;> norm_num
  have a := D.beta_le_losses L p
  have b := D.beta_le_losses T p
  obtain ⟨_,_,hd,hu⟩ := hp
  rw [← hu]
  unfold losses at nn a b ⊢
  rw [split_sum L T hd]
  linarith only [a,b,nn]

/-- The child minima are a lower bound even if neither side is a rank prefix. -/
theorem add_beta_le {L T : Finset V} (hp : Proper S L T) :
    (D.beta L : ℚ) + D.beta T ≤ D.beta S := by
  obtain ⟨p,_,he⟩ := D.beta_rank S
  have nn : 0 ≤ D.losses p T L :=
    sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by split <;> norm_num
  linarith only [D.cut_le_losses S hp p,he,nn]

/-- A least-rank vertex starts an optimal order. All arcs entering it from the
other side are charged, even when their endpoints have the same rank. -/
theorem exists_cut_le_beta (hn : 2 ≤ S.card) :
    ∃ x ∈ S, Proper S {x} (S.erase x) ∧
      D.edges (S.erase x) {x} + D.beta {x} + D.beta (S.erase x) ≤ D.beta S := by
  obtain ⟨p,_,he⟩ := D.beta_rank S
  obtain ⟨x,hx,hmin⟩ := S.exists_min_image p (card_pos.mp (by omega))
  have hp : Proper S {x} (S.erase x) :=
    ⟨singleton_nonempty _,card_pos.mp (by rw [card_erase_of_mem hx]; omega),
      by simp,by rw [singleton_union,insert_erase hx]⟩
  have cross : D.losses p (S.erase x) {x} = D.edges (S.erase x) {x} := by
    refine sum_congr rfl fun y hy ↦ ?_
    simp only [sum_singleton,hmin y (mem_erase.mp hy).2,and_true]
  have le := D.cut_le_losses S hp p
  rw [cross,he] at le
  exact ⟨x,hx,hp,le⟩

/-- There is a proper cut for which concatenation loses exactly the minimum. -/
theorem beta_cut_attained (hn : 2 ≤ S.card) :
    ∃ L T, Proper S L T ∧ (D.beta S : ℚ) = D.edges T L + D.beta L + D.beta T := by
  obtain ⟨x,_,hp,le⟩ := D.exists_cut_le_beta S hn
  exact ⟨{x},S.erase x,hp,le_antisymm (D.beta_le_cut S hp) le⟩

/-- Equation (26) of Section 7.2 gives β(S) for n ≥ 2 by minimizing the number of arcs from T to
L plus β(L) and β(T) over all proper ordered cuts. -/
theorem beta_cut_minimum (hn : 2 ≤ S.card) :
    IsLeast {c : ℚ | ∃ L T, Proper S L T ∧ c = D.edges T L + D.beta L + D.beta T}
      (D.beta S : ℚ) := by
  refine ⟨D.beta_cut_attained S hn,?_⟩
  rintro _ ⟨L,T,hp,rfl⟩
  exact D.beta_le_cut S hp

end CycleBound.Graph
