module

public import DigraphCycleBound.Accounting
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Logic.Relation
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.BigOperators

@[expose] public section

/-! This file defines the feedback minima β and β_z from Sections 1.2 and 2.1 and proves that
deleting arcs whose ranks fail to increase breaks every directed cycle. The four-cycle gives the
upper limit on the unit feedback correction in Proposition 8. The rational pivot estimates and
the construction with clones are separate from the weighted recursion. Read
DigraphCycleBound/Proof/WeightedRecursion.lean next to see how Lemma 3 combines the child
rankings. -/

open Finset CycleBound.Internal.RationalTransfer
open scoped Classical
noncomputable section
namespace CycleBound.Graph
variable {V : Type*} (D : Graph V) (S : Finset V) (i j k : V)

/-- Actual arcs on the induced graph. -/
def arcs := (S ×ˢ S).filter (fun e ↦ D.edge e.1 e.2)

/-- A feedback set F consists only of arcs with both ends in S and leaves no positive-length
closed directed walk in S after deletion. -/
def Feedback (F : Finset (V × V)) := F ⊆ D.arcs S ∧
  ∀ x, ¬Relation.TransGen (fun u v ↦ (u,v) ∈ D.arcs S ∧ (u,v) ∉ F) x x

/-- The unit minimum β of Section 1.2 counts the fewest arcs one must delete from S to break
every directed cycle. -/
def beta := sInf {n : ℕ | ∃ F, D.Feedback S F ∧ F.card = n}

/-- Given a number p for each vertex, the arcs that do not go strictly up in p. Deleting them
leaves no directed cycle (is_feedback). -/
def back (p : V → ℚ) := (D.arcs S).filter fun e ↦ p e.2 ≤ p e.1

/-- Every remaining arc strictly increases the rank p, so no positive-length walk can return to
its starting vertex. -/
lemma is_feedback (p : V → ℚ) : D.Feedback S (D.back S p) := by
  refine ⟨filter_subset _ _,fun x h ↦ lt_irrefl (p x) ?_⟩
  have inc {u v : V} (e : (u,v) ∈ D.arcs S ∧ (u,v) ∉ D.back S p) : p u < p v :=
    lt_of_not_ge fun hn ↦ e.2 (mem_filter.mpr ⟨e.1,hn⟩)
  have chain {u v : V} (a : Relation.TransGen
      (fun s t ↦ (s,t) ∈ D.arcs S ∧ (s,t) ∉ D.back S p) u v) : p u < p v := by
    induction a with
    | single e => exact inc e
    | tail _ e ih => exact lt_trans ih (inc e)
  exact chain h

/-- The minimum number of deleted arcs is attained by a feasible set. -/
lemma minimum : ∃ F, D.Feedback S F ∧ F.card = D.beta S :=
  Nat.sInf_mem (s := {n : ℕ | ∃ F, D.Feedback S F ∧ F.card = n})
    ⟨_,_,D.is_feedback S (fun _ ↦ 0),rfl⟩

/-- For vertex ranks p, this counts each arc from L to T once if its head ranks below or ties
its tail. -/
def losses (p : V → ℚ) (L T : Finset V) : ℚ :=
  ∑ x ∈ L, ∑ y ∈ T, if D.edge x y ∧ p y ≤ p x then 1 else 0

/-- On S the unit loss counts exactly the arcs deleted by back, so a loss bound gives a bound on
the size of a feedback set. -/
lemma loss_card (p : V → ℚ) : D.losses p S S = (D.back S p).card := by
  unfold back arcs losses
  rw [filter_filter,← sum_boole,sum_product]

/-- Splitting both indices by block separates the two internal sums from the two directions
across the cut. -/
lemma split_sum (L T : Finset V) (hd : Disjoint L T) (p : V → V → ℚ) :
    (∑ x ∈ L ∪ T, ∑ y ∈ L ∪ T, p x y) =
      (∑ x ∈ L, ∑ y ∈ L, p x y)+(∑ x ∈ L, ∑ y ∈ T, p x y)+
      (∑ x ∈ T, ∑ y ∈ L, p x y)+(∑ x ∈ T, ∑ y ∈ T, p x y) := by
  simp only [sum_union hd,sum_add_distrib,add_assoc]

/-- The unit hole count γ on two disjoint blocks counts the holes inside each block and the
crossing holes u once each. -/
lemma gamma_split (L T : Finset V) (hd : Disjoint L T) :
    D.gamma (L ∪ T) = D.gamma L+D.gamma T+D.missing T L := by
  have he := D.missing_comm L T
  unfold gamma missing
  unfold missing at he
  rw [split_sum L T hd,he]
  ring

/-- In Lemma 3 the child rankings p and q fit into the bottom and top thirds of the unit
interval after rescaling, leaving room for the pivot at 1/2. -/
def joinRank (L : Finset V) (p q : V → ℚ) (x : V) :=
  if x ∈ L then p x/3 else (q x+2)/3

/-- Ranking L before T preserves both internal loss counts and adds exactly the e(T,L) arcs from
T to L. -/
lemma concatenate (L T : Finset V) (hd : Disjoint L T)
    (p q : V → ℚ) (hp : ∀ x, UnitFrac (p x)) (hq : ∀ x, UnitFrac (q x)) :
    D.losses (joinRank L p q) (L ∪ T) (L ∪ T) =
      D.losses p L L + D.losses q T T + D.edges T L := by
  let r := joinRank L p q
  have ht (x : V) (hx : x ∈ T) : x ∉ L := fun h ↦ disjoint_left.mp hd h hx
  have a1 : D.losses r L L = D.losses p L L := by
    refine sum_congr rfl fun x hx ↦ sum_congr rfl fun y hy ↦ ?_
    have he : r y ≤ r x ↔ p y ≤ p x := by
      simp [r,joinRank,hx,hy,div_le_div_iff_of_pos_right (by norm_num : (0:ℚ) < 3)]
    simp only [he]
  have a2 : D.losses r T T = D.losses q T T := by
    refine sum_congr rfl fun x hx ↦ sum_congr rfl fun y hy ↦ ?_
    have he : r y ≤ r x ↔ q y ≤ q x := by
      simp [r,joinRank,ht x hx,ht y hy,div_le_div_iff_of_pos_right (by norm_num : (0:ℚ) < 3)]
    simp only [he]
  have lt (x : V) (hx : x ∈ L) (y : V) (hy : y ∈ T) : r x < r y := by
    simp only [r,joinRank,ite_eq_left hx,ite_eq_right (ht y hy)]
    linarith [(hp x).hi,(hq y).lo]
  have a3 : D.losses r L T = 0 := by
    refine sum_eq_zero fun x hx ↦ sum_eq_zero fun y hy ↦ ?_
    simp [not_le.mpr (lt x hx y hy)]
  have a4 : D.losses r T L = D.edges T L := by
    refine sum_congr rfl fun x hx ↦ sum_congr rfl fun y hy ↦ ?_
    simp [(lt y hy x hx).le]
  unfold losses edges at *
  rw [split_sum L T hd]
  linarith only [a1,a2,a3,a4]

/-! ## Rational rounding and the diagonal estimate

These lemmas use the parameters of `Internal.RationalTransfer`. The public numerical
bounds use the common weighted estimate at the comparison scale.
-/

/-- If every proper cut costs more than a negative threshold, every fractional placement does
too, since rounding can only lower cost and an empty side costs zero. -/
lemma rounded_neg {c : ℚ} (hc : c < 0)
    (bad : ∀ L T, Proper S L T → c < lam*D.edges T L-D.missing T L)
    (p : V → ℚ) (hp : ∀ x, UnitFrac (p x)) : c < D.cost S p := by
  obtain ⟨q,hq,hb,_,_⟩ := D.round S S p hp
  apply lt_of_lt_of_le _ hq
  rw [D.cost_binary S q hb]
  rcases eq_empty_or_nonempty (S.filter fun x ↦ q x = 0) with hl | hl
  · simpa [hl,edges,missing] using hc
  rcases eq_empty_or_nonempty (S.filter fun x ↦ q x = 1) with ht | ht
  · simpa [ht,edges,missing] using hc
  apply bad
  refine ⟨hl,ht,?_,?_⟩
  · apply disjoint_left.mpr
    intro z h₁ h₂
    exact zero_ne_one ((mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2)
  · ext z
    simp only [mem_union,mem_filter]
    exact ⟨fun h ↦ h.elim And.left And.left,fun h ↦
      (hb z h).elim (fun e ↦ Or.inl ⟨h,e⟩) (fun e ↦ Or.inr ⟨h,e⟩)⟩

/-- A strict lower bound valid for every sample and sign still holds for the pivot score after
averaging over the sign and then the sample. -/
lemma score_gt_of_prob {c : ℚ}
    (h : ∀ p σ, σ = 1 ∨ σ = -1 → c < D.cost S (D.prob S i p σ)) :
    c < ∑ j ∈ S, ∑ k ∈ S, D.score S i j k := by
  have e (p : V × V) :
      (D.cost S (D.prob S i p 1)+D.cost S (D.prob S i p (-1)))/2 =
      ∑ x ∈ S, ∑ y ∈ S, D.coeff x y * (D.center S i x*(1-D.center S i y)-
        (1/4)*(D.fluct S i x p*D.fluct S i y p)) := by
    simp only [cost,← sum_add_distrib,sum_div]
    exact sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ by unfold prob; ring
  have ht := D.avg_gt S i (fun p ↦
    (D.cost S (D.prob S i p 1)+D.cost S (D.prob S i p (-1)))/2) (c := c)
    (fun p ↦ by
      linarith only [h p 1 (Or.inl rfl),
        h p (-1) (Or.inr rfl)])
  simp only [e,avg_sum,avg_scale,avg_sub,avg_const,avg_fluct] at ht
  refine ht.trans_eq (sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_)
  unfold score
  ring

/-- In the rational calculation, the bound on the adjusted hit rate Rᵢⱼ in (16) limits the
diagonal charge to μ per nonneighbor and zero elsewhere. -/
lemma diag_sharp : D.quad S i j j ≤
    (if D.gap i j then μ else 0) := by
  by_cases e : D.gap i j
  · have h1 := (D.pair S i j j).bias
    have h2 := D.quad_eq S i j j e e
    have ha := D.rf S i j
    have hr : R (D.r S i j) (D.r S j i) ≤ 1 := by
      have bound := (ha.adjust (D.rf S j i)).2
      unfold θ at bound
      linarith only [bound,ha.hi]
    have hz : 0 ≤ R (D.r S i j) (D.r S j i) := mul_nonneg ha.lo (sq_nonneg _)
    rw [ite_eq_left e]
    unfold Q at h1
    unfold μ at h1 ⊢
    have hh := mul_nonneg hz (sq_nonneg (D.q S i j))
    linear_combination h1/2 + h2/2 + 35/83*hr + 35/83*hh
  simp [quad,part,e]

/-- Subtracting the diagonal allowance of μ per nonneighbor from the lower bound for the whole
square leaves a lower bound for the terms with distinct indices. -/
lemma off_sharp : μ*(2*D.volume S i-D.g S i) - μ*D.count S i ≤
    ∑ j ∈ S, ∑ k ∈ S, if j = k then 0 else D.quad S i j k := by
  have hh (j : V) (hj : j ∈ S) :
      (∑ k ∈ S, if j = k then 0 else D.quad S i j k) =
      (∑ k ∈ S, D.quad S i j k)-D.quad S i j j := by
    conv_rhs => rhs; rw [← sum_ite_eq_of_mem S j (D.quad S i j) hj]
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun k _ ↦ by by_cases h : j = k <;> simp [h]
  have hd := sum_le_sum (s := S) (fun j _ ↦ D.diag_sharp S i j)
  have hm : (∑ j ∈ S, if D.gap i j then μ else 0) =
      μ*D.count S i := by
    rw [count,mul_sum]
    exact sum_congr rfl fun _ _ ↦ by split <;> simp
  rw [hm] at hd
  rw [sum_congr rfl hh,sum_sub_distrib]
  exact sub_le_sub (D.square S i) hd

/-- For one pivot, combining the off-diagonal estimate with the path and incident hole counts
isolates a saving of 1/2 − μ per incident hole before summing over pivots. -/
lemma row_lower_sharp (hi : i ∈ S) :
    (∑ j ∈ S, ∑ k ∈ S, D.score S i j k) + (1-μ)*D.g S i +
      2*μ*D.volume S i + (1/2-μ)*D.count S i ≤
    (∑ j ∈ S, ∑ k ∈ S, D.entry S i j k) + ∑ j ∈ S, ∑ k ∈ S, D.bill S i j k := by
  simp only [entry,sum_add_distrib,sum_sub_distrib,D.sum_mid,D.sum_incident S i hi]
  linear_combination D.off_sharp S i

/-- In the separate rational calculation at μ = 35/83, summing over pivots counts each hole
twice and gives a total score of at most −13γ/83. -/
lemma summed_sharp :
    (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, D.score S i j k) +
    13/83*D.gamma S ≤ 0 := by
  have hh := sum_le_sum (s := S) (fun i hi ↦ D.row_lower_sharp S i hi)
  simp only [sum_add_distrib,← mul_sum] at hh
  rw [D.bills S] at hh
  have he : D.gamma S = (∑ i ∈ S, D.count S i)/2 := rfl
  rw [he]
  unfold μ at hh
  linarith only [hh,D.entries S]

/-- Every nonempty induced tournament without a directed triangle has a vertex with no incoming
arc, which can go first. -/
lemma source_of_no_gap (hne : S.Nonempty)
    (hg : ∀ i ∈ S, ∀ j ∈ S, ¬ D.gap i j) :
    ∃ i ∈ S, ∀ j ∈ S, ¬ D.edge j i := by
  induction S using Finset.induction_on with
  | empty => simp at hne
  | @insert a S ha ih =>
    rcases eq_empty_or_nonempty S with e | e
    · simp [e]
    obtain ⟨i,hi,h⟩ := ih e (fun x hx y hy ↦
      hg _ (mem_insert_of_mem hx) _ (mem_insert_of_mem hy))
    by_cases g : D.edge a i
    · refine ⟨a,mem_insert_self _ _,?_⟩
      intro j hj ja
      rcases mem_insert.mp hj with rfl | hj
      · exact D.loop j ja
      exact hg i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)
        ⟨fun he ↦ by subst j; exact D.asymm g ja,D.triangle ja g,h j hj⟩
    refine ⟨i,mem_insert_of_mem hi,?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · exact g
    exact h j hj

/-- With no holes, isolating a source leaves no backward arc or crossing hole. -/
theorem cut_zero (n : 2 ≤ S.card) (hg : D.gamma S = 0) :
    ∃ L T, Proper S L T ∧ D.edges T L = 0 ∧ D.missing T L = 0 := by
  have ng (x : V) (hx : x ∈ S) (y : V) (hy : y ∈ S) : ¬D.gap x y := by
    intro g
    have hm : 0 < D.missing S S := by
      refine sum_pos' (fun i _ ↦ sum_nonneg fun j _ ↦ by split <;> norm_num) ⟨x,hx,?_⟩
      exact sum_pos' (fun j _ ↦ by split <;> norm_num) ⟨y,hy,by simp [g]⟩
    exact (ne_of_gt (div_pos hm (by norm_num : (0:ℚ) < 2))) hg
  obtain ⟨x,hx,src⟩ := D.source_of_no_gap S (card_pos.mp (by omega)) ng
  refine ⟨{x},S.erase x,⟨singleton_nonempty _,card_pos.mp (by
    rw [card_erase_of_mem hx]; omega),by simp,by rw [singleton_union,insert_erase hx]⟩,?_,?_⟩
  · exact sum_eq_zero fun y hy ↦ by rw [sum_singleton,ite_eq_right (src y (mem_erase.mp hy).2)]
  exact sum_eq_zero fun y hy ↦ by rw [sum_singleton,ite_eq_right (ng y (mem_erase.mp hy).2 x hx)]

/-! ## Keeping the pivot in a singleton block

The outer sets may be empty. All holes incident with the pivot now cross,
while the forced directions keep every incident arc forward.
-/

/-- Remove a row and column with zero diagonal entry, counting both directions. -/
lemma peel (hi : i ∈ S) (f : V → V → ℚ) (h : f i i = 0) :
    (∑ x ∈ S, ∑ y ∈ S, f x y) =
      (∑ x ∈ S.erase i, ∑ y ∈ S.erase i, f x y) + ∑ x ∈ S, (f i x + f x i) := by
  have hd : Disjoint {i} (S.erase i) := by simp
  have he := split_sum {i} (S.erase i) hd f
  rw [singleton_union,insert_erase hi] at he
  simp only [sum_singleton,h] at he
  rw [sum_add_distrib]
  linarith only [he,sum_erase_add S (f i) hi,sum_erase_add S (fun x ↦ f x i) hi,h]

/-- Removing pivot i reduces the unit hole count γ by exactly the number of its nonneighbors in
S, the unit value of Iᵢ in Section 2.1. -/
lemma gamma_erase (hi : i ∈ S) :
    D.gamma S = D.gamma (S.erase i) + D.count S i := by
  unfold gamma missing count
  rw [peel S i hi (fun x y ↦ if D.gap x y then 1 else 0) (by simp)]
  have hs : (∑ x ∈ S, if D.gap x i then (1:ℚ) else 0) =
      ∑ x ∈ S, if D.gap i x then (1:ℚ) else 0 :=
    sum_congr rfl fun x _ ↦ if_congr ⟨D.flip,D.flip⟩ rfl rfl
  rw [sum_add_distrib,hs]
  ring

/-- With neighbors on their forced sides, placing i by a fair coin lowers the expected unit cost
by half its incident hole count, as in Lemma 3. -/
lemma cost_erase (hi : i ∈ S) (p : V → ℚ) (hp : p i = 1/2)
    (hl : ∀ x, D.edge x i → p x = 0) (hr : ∀ x, D.edge i x → p x = 1) :
    D.cost S p = D.cost (S.erase i) p - D.count S i/2 := by
  unfold cost count
  rw [peel S i hi (fun x y ↦ D.coeff x y*p x*(1-p y)) (by simp [coeff_self])]
  conv_rhs => rw [sub_eq_add_neg, sum_div, ← sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro x _
  by_cases g : D.gap i x
  · simp only [coeff,hp,ite_eq_left g,ite_eq_left (D.flip g),
      ite_eq_right g.2.1,ite_eq_right g.2.2]
    ring
  have g' : ¬D.gap x i := fun e ↦ g (D.flip e)
  by_cases e : D.edge i x
  · simp [coeff,g,g',e,D.asymm e,hr x e]
  by_cases a : D.edge x i
  · simp [coeff,g,g',e,a,hl x a]
  simp [coeff,g,g',e,a]

/-- The outer blocks Lᵢ and Tᵢ of Section 2.2 partition S without i, with all in-neighbors on
the left and all out-neighbors on the right, and either block may be empty. -/
def Flanks (L T : Finset V) : Prop :=
  Disjoint L T ∧ L ∪ T = S.erase i ∧
  (∀ x ∈ L, ¬D.edge i x) ∧ ∀ x ∈ T, ¬D.edge x i

/-- Round only the vertices outside the singleton, keeping the neighbors fixed. -/
lemma round_flanks (hi : i ∈ S) (sample : V × V) (σ : ℚ) (hσ : σ = 1 ∨ σ = -1) :
    ∃ L T, D.Flanks S i L T ∧
      lam*D.edges T L-D.missing T L-D.count S i/2 ≤ D.cost S (D.prob S i sample σ) := by
  let p := D.prob S i sample σ
  have hl (x : V) (e : D.edge x i) : p x = 0 := by
    have h : ¬ D.gap i x := fun u ↦ u.2.2 e
    simp [p,prob,center,fluct,h,e,D.asymm e]
  have hr (x : V) (e : D.edge i x) : p x = 1 := by
    have h : ¬ D.gap i x := fun u ↦ u.2.1 e
    simp [p,prob,center,fluct,h,e]
  have hp : p i = 1/2 := by simp [p,prob,center,fluct]
  obtain ⟨q,hq,hb,_,hf⟩ := D.round (S.erase i) (S.erase i) p
    (fun x ↦ D.prob_ok S i x sample σ hσ)
  rw [D.cost_binary _ q hb] at hq
  refine ⟨(S.erase i).filter fun x ↦ q x = 0,(S.erase i).filter fun x ↦ q x = 1,
    ⟨?_,?_,?_,?_⟩,?_⟩
  · apply disjoint_left.mpr
    intro x h₁ h₂
    exact zero_ne_one ((mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2)
  · ext x
    simp only [mem_union,mem_filter]
    exact ⟨fun h ↦ h.elim And.left And.left,fun h ↦
      (hb x h).elim (fun e ↦ Or.inl ⟨h,e⟩) (fun e ↦ Or.inr ⟨h,e⟩)⟩
  · intro x hx e
    exact zero_ne_one (((mem_filter.mp hx).2.symm.trans (hf x (Or.inr (hr x e)))).trans (hr x e))
  · intro x hx e
    exact one_ne_zero (((mem_filter.mp hx).2.symm.trans (hf x (Or.inl (hl x e)))).trans (hl x e))
  rw [D.cost_erase S i hi p hp hl hr]
  exact sub_le_sub hq le_rfl

/-- Giving the pivot rank 1/2 between the two child rankings keeps all its arcs forward, so only
arcs from T to L add to the child losses. -/
lemma flank_losses (hi : i ∈ S) (L T : Finset V) (hf : D.Flanks S i L T)
    (p q : V → ℚ) (hp : ∀ x, UnitFrac (p x)) (hq : ∀ x, UnitFrac (q x)) :
    ∃ r, D.losses r S S = D.losses p L L + D.losses q T T + D.edges T L := by
  obtain ⟨hd,hu,hl,ht⟩ := hf
  let r := Function.update (joinRank L p q) i (1/2)
  refine ⟨r,?_⟩
  have ri : r i = 1/2 := Function.update_self _ _ _
  have same (x : V) (hx : x ∈ S.erase i) : r x = joinRank L p q x :=
    Function.update_of_ne (mem_erase.mp hx).1 _ _
  have a : D.losses r (S.erase i) (S.erase i) =
      D.losses p L L + D.losses q T T + D.edges T L := by
    rw [← D.concatenate L T hd p q hp hq,hu]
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
  unfold losses
  rw [peel S i hi (fun x y ↦ if D.edge x y ∧ r y ≤ r x then 1 else 0) (by simp)]
  suffices (∑ x ∈ S, ((if D.edge i x ∧ r x ≤ r i then (1:ℚ) else 0) +
      (if D.edge x i ∧ r i ≤ r x then (1:ℚ) else 0))) = 0 by rw [this,add_zero]
  exact sum_eq_zero fun x hx ↦ by
    rw [ite_eq_right (forward x hx).1,ite_eq_right (forward x hx).2,add_zero]

/-! ## Equality and optimality of the constant correction -/

namespace FourCycle

/-- The arc relation of the opening example consists of the four steps 0 → 1 → 2 → 3 → 0. -/
def E (x y : ℕ) : Prop :=
  (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 0)

/-- The graph used to test the feedback correction in Proposition 8 has the directed four-cycle
on 0 through 3 and all other natural numbers isolated. -/
def four : Graph ℕ where
  edge := E
  asymm := by intro x y; unfold E; omega
  triangle := by intro x y z; unfold E; omega

/-- The induced set S for the four-cycle example consists of the four vertices on the cycle. -/
def vertices : Finset ℕ := {0,1,2,3}

/-- The four-cycle contributes n = 4 when testing the correction across orders. -/
lemma size : vertices.card = 4 := by norm_num [vertices]

/-- The two diagonals are the only missing pairs on the four-cycle, giving γ = 2. -/
lemma holes : four.gamma vertices = 2 := by
  norm_num [gamma,vertices,missing,gap,four,E,sum_insert,-sum_boole]

/-- Every feedback set meets the cycle. The natural vertex order loses just 3 → 0. -/
theorem beta_eq : four.beta vertices = 1 := by
  let p : ℕ → ℚ := fun x ↦ x
  have hl : four.losses p vertices vertices = 1 := by
    norm_num [losses,p,vertices,four,E,sum_insert,-sum_boole]
  rw [four.loss_card vertices p] at hl
  have hi : four.beta vertices ≤ 1 := by
    have hu : four.beta vertices ≤ (four.back vertices p).card :=
      Nat.sInf_le ⟨_,four.is_feedback vertices p,rfl⟩
    exact hu.trans_eq (by exact_mod_cast hl)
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

/-- With blocks {2,3}, {0}, {1}, one arc goes backward and both diagonals cross between blocks,
giving equality in the singleton split (8) at 83/118. -/
theorem split_eq :
    four.Flanks vertices 0 {2,3} {1} ∧ four.edges {1} {2,3} = 1 ∧
    four.missing {1} {2,3} + four.count vertices 0 = 2 ∧
    118*(vertices.card : ℚ)*four.edges {1} {2,3} + 96*four.gamma vertices =
      83*(vertices.card : ℚ)*(four.missing {1} {2,3} + four.count vertices 0) := by
  have hf : four.Flanks vertices 0 {2,3} {1} := by
    refine ⟨by simp,?_,?_,?_⟩
    · ext x
      simp only [vertices,mem_union,mem_insert,mem_singleton,mem_erase]
      omega
    · norm_num [four,E]
    norm_num [four,E]
  refine ⟨hf,?_⟩
  rw [size,holes]
  norm_num [edges,missing,Graph.count,vertices,gap,four,E,sum_insert,-sum_boole]

/-- The unit four-cycle attains the finite feedback bound of Appendix A.3 at 83/118, with both
sides equal to 664. -/
theorem feedback_eq :
    118*(vertices.card : ℚ)*(four.beta vertices : ℚ) + 96*four.gamma vertices =
      83*(vertices.card : ℚ)*four.gamma vertices := by
  rw [size,beta_eq,holes]
  norm_num

end FourCycle

section Corrections

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- In the scaled form of Proposition 8 the four-cycle bounds the unit feedback numerator by 4p
− 2q without dividing by q. -/
theorem scaled_correction_le (p q c : K)
    (h : ∀ (G : Graph ℕ) (A : Finset ℕ), 2 ≤ A.card →
      q*(A.card : K)*(G.beta A : K) + c*(G.gamma A : K) ≤ p*(A.card : K)*(G.gamma A : K)) :
    c ≤ 4*p-2*q := by
  have h4 := h FourCycle.four FourCycle.vertices (by rw [FourCycle.size]; decide)
  rw [FourCycle.size,FourCycle.beta_eq,FourCycle.holes] at h4
  norm_num at h4
  linarith only [h4]

/-- Proposition 8 bounds the coefficient of γ in the unit feedback correction by 4t − 2 for any
slope t valid across orders. -/
theorem feedback_correction_le (t c : K)
    (h : ∀ (G : Graph ℕ) (A : Finset ℕ), 2 ≤ A.card →
      (A.card : K)*(G.beta A : K) + c*(G.gamma A : K) ≤ t*(A.card : K)*(G.gamma A : K)) :
    c ≤ 4*t-2 := by
  simpa only [mul_one] using
    scaled_correction_le t 1 c (fun G A hn ↦ by simpa only [one_mul] using h G A hn)

/-- In the rate form of Proposition 8, a universal reduction of c/n in deletions per hole at
slope t requires c ≤ 4t − 2. -/
theorem feedback_rate_correction_le (t c : K)
    (h : ∀ (G : Graph ℕ) (A : Finset ℕ), 2 ≤ A.card →
      (G.beta A : K) ≤ (t-c/(A.card : K))*(G.gamma A : K)) :
    c ≤ 4*t-2 := by
  apply feedback_correction_le
  intro G A hn
  have pos : 0 < (A.card : K) := by exact_mod_cast (show 0 < A.card by omega)
  have b := mul_le_mul_of_nonneg_left (h G A hn) pos.le
  rw [← mul_assoc,mul_sub,mul_div_cancel₀ _ pos.ne'] at b
  linarith only [b]

/-- The four-cycle forces the numerator of the unit feedback correction in Theorem 1, equation
(2), to be at most 200 at slope 173/246. -/
theorem primary_correction_le (c : K)
    (h : ∀ (G : Graph ℕ) (A : Finset ℕ), 2 ≤ A.card →
      246*(A.card : K)*(G.beta A : K) + c*(G.gamma A : K) ≤ 173*(A.card : K)*(G.gamma A : K)) :
    c ≤ 200 := by
  linarith only [scaled_correction_le 173 246 c h]

/-- At the comparison slope 83/118 in Appendix A.3, the four-cycle limits the unit feedback
numerator to 96. -/
theorem correction_le (c : K)
    (h : ∀ (G : Graph ℕ) (A : Finset ℕ), 2 ≤ A.card →
      118*(A.card : K)*(G.beta A : K) + c*(G.gamma A : K) ≤ 83*(A.card : K)*(G.gamma A : K)) :
    c ≤ 96 := by
  linarith only [scaled_correction_le 83 118 c h]

end Corrections

/-! ## Product vertex weights

Following the substitution argument of Peng and Wu, replace each vertex by
a transitive tournament. The representative and mesh lemmas describe this
construction for clients studying the substitution.
-/

section ProductWeights

/-- Replace each vertex by clones ordered by increasing index and copy every original arc
between all clones of its two ends. -/
def blowup : Graph (V × ℕ) where
  edge u v := D.edge u.1 v.1 ∨ (u.1 = v.1 ∧ u.2 < v.2)
  asymm := by
    rintro ⟨x,a⟩ ⟨y,b⟩ (e | ⟨e,h⟩) (f | ⟨f,k⟩)
    · exact D.asymm e f
    · change y = x at f
      subst y
      exact D.loop x e
    · change x = y at e
      subst x
      exact D.loop y f
    exact lt_asymm h k
  triangle := by
    rintro ⟨x,a⟩ ⟨y,b⟩ ⟨z,c⟩
    change (D.edge x y ∨ (x = y ∧ a < b)) → (D.edge y z ∨ (y = z ∧ b < c)) →
      ¬(D.edge z x ∨ (z = x ∧ c < a))
    rintro (e | ⟨rfl,h⟩) (f | ⟨rfl,k⟩) (g | ⟨u,l⟩)
    · exact D.triangle e f g
    · subst z; exact D.asymm e f
    · exact D.asymm e g
    · subst y; exact D.loop _ e
    · exact D.asymm f g
    · subst z; exact D.loop _ f
    · exact D.loop _ g
    omega

/-- Two clones form a hole exactly when their original vertices do, so a single group of clones
contains no hole. -/
lemma gap_blowup (x y : V) (a b : ℕ) :
    D.blowup.gap (x,a) (y,b) ↔ D.gap x y := by
  by_cases h : x = y
  · subst y
    simp [gap,blowup]
    omega
  simp [gap,blowup,h,Ne.symm h]

variable (m : V → ℕ) (r : V × ℕ → ℚ)

/-- For each vertex x in S take the first m(x) clones, where m counts copies and mᵢⱼ in Section
3.1 measures the mass of path middles. -/
def copies := S.biUnion fun x ↦ ({x} : Finset V) ×ˢ range (m x)

/-- Grouping the clones by original vertex lets each group be summed over its own range of
indices. -/
lemma sum_copies (f : V × ℕ → ℚ) :
    (∑ z ∈ copies S m, f z) = ∑ x ∈ S, ∑ a ∈ range (m x), f (x,a) := by
  unfold copies
  rw [sum_biUnion]
  · simp only [sum_product,sum_singleton]
  intro x _ y _ h
  refine disjoint_left.mpr fun z hx hy ↦ h ?_
  exact (mem_singleton.mp (mem_product.mp hx).1).symm.trans
    (mem_singleton.mp (mem_product.mp hy).1)

/-- Grouping ordered clone pairs by their two original vertices lets one count losses and holes
one pair of groups at a time. -/
lemma sum_blocks (f : V × ℕ → V × ℕ → ℚ) :
    (∑ x ∈ copies S m, ∑ y ∈ copies S m, f x y) =
    ∑ x ∈ S, ∑ y ∈ S, ∑ a ∈ range (m x), ∑ b ∈ range (m y), f (x,a) (y,b) := by
  simp only [sum_copies]
  exact sum_congr rfl fun _ _ ↦ sum_comm

/-- For an original arc x → y this counts the clone pairs whose ranks r fail to increase along
the arc, and it gives zero when the arc is absent. -/
def block (x y : V) : ℚ :=
  ∑ a ∈ range (m x), ∑ b ∈ range (m y),
    if D.edge x y ∧ r (y,b) ≤ r (x,a) then 1 else 0

/-- This counts all arcs between distinct groups of clones on which the rank r fails to
increase, ignoring arcs within a group. -/
def externalLoss := ∑ x ∈ S, ∑ y ∈ S, D.block m r x y

/-- Dropping losses within each group leaves an external loss bounded by the full loss on the
cloned graph. -/
lemma external_le :
    D.externalLoss S m r ≤ D.blowup.losses r (copies S m) (copies S m) := by
  unfold losses
  rw [sum_blocks]
  refine sum_le_sum fun x _ ↦ sum_le_sum fun y _ ↦ sum_le_sum fun a _ ↦ sum_le_sum fun b _ ↦ ?_
  by_cases h : D.edge x y ∧ r (y,b) ≤ r (x,a)
  · rw [ite_eq_left h,ite_eq_left (show D.blowup.edge (x,a) (y,b) ∧ r (y,b) ≤ r (x,a)
      from ⟨Or.inl h.1,h.2⟩)]
  rw [ite_eq_right h]
  split <;> norm_num

/-- Give every clone in the chosen fiber the same representative rank. -/
def pin (x : V) (k : ℕ) (z : V × ℕ) := r (z.1, if z.1 = x then k else z.2)

/-- Choosing a representative uniformly from the nonempty group over x preserves the loss of
each ordered pair of groups on average. -/
lemma pin_block (x y z : V) :
    (∑ k ∈ range (m x), D.block m (pin r x k) y z) = (m x : ℚ)*D.block m r y z := by
  by_cases e : y = z
  · subst z
    simp [block]
  by_cases h : y = x
  · subst y
    simp only [block,pin,ite_true,ite_eq_right (Ne.symm e),sum_const,
      card_range,nsmul_eq_mul,mul_sum]
  by_cases g : z = x
  · subst z
    simp only [block,pin,ite_eq_right h,ite_true,sum_const,
      card_range,nsmul_eq_mul,mul_sum]
    exact sum_comm
  simp [block,pin,h,g,sum_const,nsmul_eq_mul]

/-- Averaging over the representatives of a nonempty group preserves total external loss, so at
least one choice does not increase it. -/
lemma pin_loss (x : V) :
    (∑ k ∈ range (m x), D.externalLoss S m (pin r x k)) =
      (m x : ℚ)*D.externalLoss S m r := by
  unfold externalLoss
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [sum_comm,mul_sum]
  exact sum_congr rfl fun z _ ↦ D.pin_block m r x y z

/-- When every group is nonempty, one can give each group over T a single representative rank
without increasing the total loss between groups. -/
lemma representatives (hm : ∀ x ∈ S, 0 < m x) (T : Finset V) (ht : T ⊆ S) :
    ∃ s, D.externalLoss S m s ≤ D.externalLoss S m r ∧
      ∀ x ∈ T, ∀ a, s (x,a) = s (x,0) := by
  induction T using Finset.induction_on with
  | empty => exact ⟨r,le_rfl,by simp⟩
  | @insert x T hx ih =>
    obtain ⟨s,hs,he⟩ := ih (Subset.trans (subset_insert _ _) ht)
    have hk : ∃ k ∈ range (m x), D.externalLoss S m (pin s x k) ≤ D.externalLoss S m s := by
      by_contra! bad
      have hu : (range (m x)).Nonempty := ⟨0,mem_range.mpr (hm x (ht (mem_insert_self _ _)))⟩
      have h := sum_lt_sum_of_nonempty hu bad
      rw [sum_const,card_range,nsmul_eq_mul,D.pin_loss] at h
      exact lt_irrefl _ h
    obtain ⟨k,_,hk⟩ := hk
    refine ⟨pin s x k,hk.trans hs,?_⟩
    intro y hy a
    rcases mem_insert.mp hy with rfl | hy
    · simp [pin]
    have hn : y ≠ x := fun e ↦ hx (e ▸ hy)
    simpa [pin,hn] using he y hy a

/-- Both ordered copies of each missing pair. -/
def orderedGaps := (S ×ˢ S).filter fun e ↦ D.gap e.1 e.2

/-- Each ordered hole xy gives one hole for every choice of a clone at each end, so its
contribution is the product of the two group sizes. -/
lemma clone_gaps :
    D.blowup.missing (copies S m) (copies S m) =
      ∑ e ∈ D.orderedGaps S, (m e.1 : ℚ)*m e.2 := by
  unfold missing orderedGaps
  rw [sum_blocks,sum_filter,sum_product]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
  by_cases h : D.gap x y <;> simp [gap_blowup,h,sum_const,nsmul_eq_mul]

/-- Once each group has a common rank, external loss equals the price of the original arcs in
back when the masses are the group sizes. -/
lemma pinned_loss (hr : ∀ x ∈ S, ∀ a, r (x,a) = r (x,0)) :
    D.externalLoss S m r =
      ∑ e ∈ D.back S (fun x ↦ r (x,0)), (m e.1 : ℚ)*m e.2 := by
  unfold externalLoss back arcs
  rw [filter_filter,sum_filter,sum_product]
  refine sum_congr rfl fun x hx ↦ sum_congr rfl fun y hy ↦ ?_
  have he : D.block m r x y = ∑ _a ∈ range (m x), ∑ _b ∈ range (m y),
      if D.edge x y ∧ r (y,0) ≤ r (x,0) then (1:ℚ) else 0 := by
    refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
    simp only [hr x hx a,hr y hy b]
  rw [he]
  by_cases h : D.edge x y ∧ r (y,0) ≤ r (x,0) <;> simp [h,sum_const,nsmul_eq_mul]

end ProductWeights

section RealWeights

variable (w : V → ℝ)

/-- With w i denoting the mass zᵢ of Section 2.1, this sums the price zᵢzⱼ over the ordered
pairs in F. -/
def pairWeight (F : Finset (V × V)) : ℝ := ∑ e ∈ F, w e.1 * w e.2

/-- The hole price γ_z of Section 2.1 counts each unordered hole once by halving the total price
of both orders. -/
def weightedGamma : ℝ := pairWeight w (D.orderedGaps S) / 2

/-- An actual feedback set of minimum product weight exists, even with ties. -/
lemma exists_min_feedback :
    ∃ F, D.Feedback S F ∧ ∀ E, D.Feedback S E → pairWeight w F ≤ pairWeight w E := by
  let A := (D.arcs S).powerset.filter (D.Feedback S)
  have mem (F : Finset (V × V)) : F ∈ A ↔ D.Feedback S F := by
    unfold A
    rw [mem_filter,mem_powerset]
    exact ⟨And.right,fun h ↦ ⟨h.1,h⟩⟩
  have ne : A.Nonempty := ⟨_,(mem _).mpr (D.is_feedback S fun _ ↦ 0)⟩
  obtain ⟨F,hf,h⟩ := A.exists_min_image (pairWeight w) ne
  exact ⟨F,(mem F).mp hf,fun E he ↦ h E ((mem E).mpr he)⟩

/-- The minimum deletion price β_z of Section 2.1 is the least total price of a feedback set,
which must break every directed cycle even when some arcs cost zero. -/
def weightedBeta : ℝ := pairWeight w (D.exists_min_feedback S w).choose

/-- An actual feedback set attaining the minimum product price. -/
theorem weighted_minimum :
    ∃ F, D.Feedback S F ∧ pairWeight w F = D.weightedBeta S w :=
  ⟨_,(D.exists_min_feedback S w).choose_spec.1,rfl⟩

/-- Compare the minimum product price with any feasible deletion. -/
lemma weightedBeta_le (F : Finset (V × V)) (h : D.Feedback S F) :
    D.weightedBeta S w ≤ pairWeight w F :=
  (D.exists_min_feedback S w).choose_spec.2 F h

/-- A single rank minimizes loss for the target weights. The finite objects
being compared are sets of arcs, even though ranks range over all functions. -/
lemma min_rank :
    ∃ p : V → ℚ, ∀ q : V → ℚ, pairWeight w (D.back S p) ≤ pairWeight w (D.back S q) := by
  let A := (D.arcs S).powerset.filter fun F ↦ ∃ p : V → ℚ, D.back S p = F
  have mem (q : V → ℚ) : D.back S q ∈ A :=
    mem_filter.mpr ⟨mem_powerset.mpr (D.is_feedback S q).1,q,rfl⟩
  obtain ⟨F,hF,h⟩ := A.exists_min_image (pairWeight w) ⟨_,mem fun _ ↦ 0⟩
  obtain ⟨p,rfl⟩ := (mem_filter.mp hF).2
  exact ⟨p,fun q ↦ h _ (mem q)⟩

/-- For a nonnegative mass zₓ at scale N ≥ 1, take the first integer strictly above N zₓ as the
clone count, giving one clone even at zero mass. -/
def multiplicity (N : ℝ) (x : V) : ℕ := ⌊N*w x⌋₊ + 1

/-- The clone count exceeds the scaled mass by at most one, which bounds the rounding error at
each end of a pair. -/
lemma mesh (N : ℝ) (hN : 1 ≤ N) (x : V) (hx : 0 ≤ w x) :
    N*w x ≤ (multiplicity w N x : ℝ) ∧ (multiplicity w N x : ℝ) ≤ N*w x+1 := by
  unfold multiplicity
  rw [Nat.cast_add,Nat.cast_one]
  exact ⟨(Nat.lt_floor_add_one _).le,
    by linarith only [Nat.floor_le (mul_nonneg (show 0 ≤ N by linarith) hx)]⟩

/-- The rounding error on a pair grows at most linearly in the scale. -/
lemma mesh_pair (N : ℝ) (hN : 1 ≤ N) (x y : V) (hx : 0 ≤ w x) (hy : 0 ≤ w y) :
    N^2*(w x*w y) ≤ (multiplicity w N x : ℝ)*multiplicity w N y ∧
    (multiplicity w N x : ℝ)*multiplicity w N y ≤ N^2*(w x*w y)+N*(w x+w y+1) := by
  have hn : 0 ≤ N := by linarith
  obtain ⟨a,b⟩ := mesh w N hN x hx
  obtain ⟨c,d⟩ := mesh w N hN y hy
  constructor
  · have h := mul_le_mul a c (mul_nonneg hn hy) (Nat.cast_nonneg _)
    linarith only [h]
  have h := mul_le_mul b d (Nat.cast_nonneg _) (by positivity)
  linarith only [h,hN]

/-- For a fixed set of pairs, the excess of the total clone price over N² times the original
price grows at most linearly in N. -/
lemma mesh_sum (hw : ∀ x ∈ S, 0 ≤ w x) (N : ℝ) (hN : 1 ≤ N)
    (F : Finset (V × V)) (hf : F ⊆ S ×ˢ S) :
    N^2*pairWeight w F ≤ pairWeight (fun x ↦ (multiplicity w N x : ℝ)) F ∧
    pairWeight (fun x ↦ (multiplicity w N x : ℝ)) F ≤
      N^2*pairWeight w F + N*(∑ e ∈ F, (w e.1+w e.2+1)) := by
  have h (e : V × V) (he : e ∈ F) :=
    mesh_pair w N hN e.1 e.2 (hw _ (mem_product.mp (hf he)).1) (hw _ (mem_product.mp (hf he)).2)
  unfold pairWeight
  simp only [mul_sum,← sum_add_distrib]
  exact ⟨sum_le_sum fun e he ↦ (h e he).1,sum_le_sum fun e he ↦ (h e he).2⟩

end RealWeights
