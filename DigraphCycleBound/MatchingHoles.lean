module

public import DigraphCycleBound.BetaRecursion
public import DigraphCycleBound.OrderedCycles
public import DigraphCycleBound.OneArc

@[expose] public section

/-! When the holes form a matching, Appendix E bounds the minimum feedback cost by half the
total cost of the holes. For n ≥ 2, one proper cut works for every slope from 1/2 to 1 and
satisfies the child inequality of Section 7.2. Proposition 15 counts arcs and holes, and
Appendix E.1 uses product prices. Put a and its in-neighbors on the left. If a misses b, the
backward arcs are exactly the first arcs of paths b → y → a. Here m counts the middle vertices y
at unit prices, while middleMass sums their masses for the product price calculation. Read
OrderedCycles.lean next to see why the unit cut correction is sharp. -/

open Finset
open scoped Classical
noncomputable section
namespace CycleBound.Graph

variable {V : Type*} (D : Graph V) (S : Finset V)

/-- The holes in S form a matching when each vertex i in S has at most one other nonneighbor in
S, so the set Zᵢ of Section 2.1 has size at most one. -/
def MatchingHoles : Prop :=
  ∀ ⦃a b c⦄, a ∈ S → b ∈ S → c ∈ S → D.gap a b → D.gap a c → b = c

namespace MatchingHoles

variable {D S} (h : D.MatchingHoles S)
include h

/-- Every subset of S inherits the matching condition, so the feedback proof can apply induction
on both sides of a cut. -/
lemma mono {A : Finset V} (sub : A ⊆ S) : D.MatchingHoles A :=
  fun _ _ _ ha hb hc ↦ h (sub ha) (sub hb) (sub hc)

/-- Counting the two distinct endpoints of each hole gives 2γ ≤ n, the bound used at slope one. -/
lemma density : 2 * D.gamma S ≤ S.card := by
  have bound (a : V) (ha : a ∈ S) :
      (∑ b ∈ S, if D.gap a b then (1:ℚ) else 0) ≤ 1 := by
    rw [sum_boole]
    have one : (S.filter (D.gap a)).card ≤ 1 := by
      refine card_le_one.mpr fun b hb c hc ↦ ?_
      obtain ⟨sb,ab⟩ := mem_filter.mp hb
      obtain ⟨sc,ac⟩ := mem_filter.mp hc
      exact h ha sb sc ab ac
    exact_mod_cast one
  have le : D.missing S S ≤ ∑ _a ∈ S, (1:ℚ) := sum_le_sum bound
  rw [sum_const,nsmul_eq_mul,mul_one] at le
  unfold gamma
  linarith only [le]

/-- With the ends of a hole ordered as in Proposition 15, the pivot cut separates that hole and
has either no backward arc or one backward arc that forces a second crossing hole. -/
lemma split_gap {a b : V} (ha : a ∈ S) (hb : b ∈ S) (g : D.gap a b)
    (orient : (D.paths S b a).Nonempty → (D.paths S a b).Nonempty) :
    ∃ L T, Proper S L T ∧ ((D.edges T L = 0 ∧ 1 ≤ D.missing T L) ∨
      (D.edges T L = 1 ∧ 2 ≤ D.missing T L)) := by
  let p := fun v ↦ v = a ∨ D.edge v a
  let L := S.filter p
  let T := S.filter fun v ↦ ¬p v
  have al : a ∈ L := mem_filter.mpr ⟨ha,Or.inl rfl⟩
  have bt : b ∈ T := mem_filter.mpr ⟨hb,not_or.mpr ⟨g.1.symm,g.2.2⟩⟩
  refine ⟨L,T,⟨⟨a,al⟩,⟨b,bt⟩,disjoint_filter_filter_not S S p,
    filter_union_filter_not_eq _ _⟩,?_⟩
  have count : D.edges T L = D.m S b a := by
    rw [edges,sum_eq_single_of_mem b bt]
    · rw [sum_boole,m]
      congr 2
      ext y
      simp only [L,p,paths,mem_filter]
      constructor
      · rintro ⟨⟨hy,rfl | ya⟩,by'⟩
        · exact (g.2.2 by').elim
        exact ⟨hy,by',ya⟩
      rintro ⟨hy,by',ya⟩
      exact ⟨⟨hy,Or.inr ya⟩,by'⟩
    intro x hx ne
    obtain ⟨sx,nx⟩ := mem_filter.mp hx
    have ax : D.edge a x := by
      by_contra na
      exact ne (h ha sx hb ⟨fun e ↦ nx (.inl e.symm),na,fun e ↦ nx (.inr e)⟩ g)
    refine sum_eq_zero fun y hy ↦ ite_eq_right ?_
    rcases (mem_filter.mp hy).2 with rfl | ya
    · exact D.asymm ax
    exact D.triangle ya ax
  let row := fun v ↦ ∑ w ∈ L, if D.gap v w then (1:ℚ) else 0
  have nn (v w : V) : 0 ≤ (if D.gap v w then (1:ℚ) else 0) := by split <;> norm_num
  have nonneg (v : V) : 0 ≤ row v := sum_nonneg fun w _ ↦ nn v w
  have hit {v w : V} (hw : w ∈ L) (vw : D.gap v w) : 1 ≤ row v := by
    have le := single_le_sum (fun u (_ : u ∈ L) ↦ nn v u) hw
    rw [ite_eq_left vw] at le
    exact le
  have first := hit al (D.flip g)
  rw [count]
  rcases eq_empty_or_nonempty (D.paths S b a) with empty | rev
  · exact Or.inl ⟨by simp [m,empty],first.trans (single_le_sum (fun v _ ↦ nonneg v) bt)⟩
  obtain ⟨x,hx⟩ := orient rev
  obtain ⟨y,hy⟩ := rev
  obtain ⟨sx,ax,xb⟩ := mem_filter.mp hx
  have xt : x ∈ T := mem_filter.mpr ⟨sx,not_or.mpr
    ⟨fun e ↦ D.loop a (e ▸ ax),D.asymm ax⟩⟩
  have opposite (z) (hz : z ∈ D.paths S b a) : D.gap x z := by
    have pair : (z,x) ∈ D.rect S a b := mem_product.mpr ⟨hz,hx⟩
    exact D.flip (mem_filter.mp (D.rect_sub S a b pair)).2.1
  have only : D.paths S b a = {y} := by
    ext z
    rw [mem_singleton]
    exact ⟨fun hz ↦ h sx (mem_filter.mp hz).1 (mem_filter.mp hy).1 (opposite z hz)
      (opposite y hy),fun e ↦ e.symm ▸ hy⟩
  refine Or.inr ⟨by simp [m,only],?_⟩
  have yl : y ∈ L := mem_filter.mpr ⟨(mem_filter.mp hy).1,.inr (mem_filter.mp hy).2.2⟩
  have ne : x ≠ b := fun e ↦ D.loop b (e ▸ xb)
  have second := (hit yl (opposite y hy)).trans
    (single_le_sum (fun v _ ↦ nonneg v) (mem_erase.mpr ⟨ne,xt⟩))
  change 2 ≤ ∑ v ∈ T, row v
  rw [← add_sum_erase T row bt]
  linarith only [first,second]

/-- The unit proof of Proposition 15 uses one proper cut with at most half as many backward arcs
as crossing holes and at least 2γ/n more crossing holes than backward arcs. -/
theorem endpoints (n : 2 ≤ S.card) :
    ∃ L T, Proper S L T ∧ D.edges T L ≤ D.missing T L / 2 ∧
      (S.card : ℚ) * D.edges T L + 2 * D.gamma S ≤ S.card * D.missing T L := by
  by_cases hg : D.gamma S = 0
  · obtain ⟨L,T,hp,e,u⟩ := D.cut_zero S n hg
    exact ⟨L,T,hp,by simp [e,u],by simp [e,u,hg]⟩
  have pair : ∃ a ∈ S, ∃ b ∈ S, D.gap a b := by
    by_contra! none
    apply hg
    unfold gamma missing
    rw [sum_eq_zero (fun a ha ↦ sum_eq_zero (fun b hb ↦ ite_eq_right (none a ha b hb))),
      zero_div]
  obtain ⟨a,ha,b,hb,g⟩ := pair
  have cut : ∃ L T, Proper S L T ∧ ((D.edges T L = 0 ∧ 1 ≤ D.missing T L) ∨
      (D.edges T L = 1 ∧ 2 ≤ D.missing T L)) := by
    by_cases f : (D.paths S a b).Nonempty
    · exact h.split_gap ha hb g (fun _ ↦ f)
    exact h.split_gap hb ha (D.flip g) (fun r ↦ (f r).elim)
  obtain ⟨L,T,hp,counts⟩ := cut
  refine ⟨L,T,hp,?_⟩
  rcases counts with ⟨e,u⟩ | ⟨e,u⟩ <;> rw [e] <;>
    exact ⟨by linarith only [u],by
      linarith only [h.density,mul_le_mul_of_nonneg_left u (Nat.cast_nonneg S.card)]⟩

/-- Proposition 15 shows that at every order one can break all directed cycles by deleting at
most half as many arcs as there are holes. -/
theorem feedback : (D.beta S : ℚ) ≤ D.gamma S / 2 := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases n : 2 ≤ S.card
    · obtain ⟨L,T,hp,half,_⟩ := h.endpoints n
      have cost := D.beta_le_cut S hp
      obtain ⟨⟨a,ha⟩,⟨b,hb⟩,hd,hu⟩ := hp
      have l : L ⊂ S := by
        rw [← hu]
        exact ⟨subset_union_left,fun sub ↦ disjoint_left.mp hd (sub (mem_union_right _ hb)) hb⟩
      have r : T ⊂ S := by
        rw [← hu]
        exact ⟨subset_union_right,fun sub ↦ disjoint_left.mp hd ha (sub (mem_union_left _ ha))⟩
      have split := D.gamma_split L T hd
      rw [hu] at split
      linarith only [split,half,cost,ih L l (h.mono l.1),ih T r (h.mono r.1)]
    have zero : D.losses (fun _ ↦ 0) S S = 0 := by
      have small : S.card ≤ 1 := by omega
      refine sum_eq_zero fun a ha ↦ sum_eq_zero fun b hb ↦ ?_
      simp [card_le_one.mp small a ha b hb]
    exact (D.beta_le_losses S _).trans (zero.le.trans
      (div_nonneg (div_nonneg (D.missing_nn S S) (by norm_num)) (by norm_num)))

/-- In Proposition 15 one proper cut saves at least (4t−2)γ/n from the allowance tu for backward
arcs at every slope 1/2 ≤ t ≤ 1 and satisfies the child inequality (27) using the minimum
deletions on both sides. -/
theorem joint_cut (n : 2 ≤ S.card) :
    ∃ L T, Proper S L T ∧
      (∀ t : ℝ, 1/2 ≤ t → t ≤ 1 →
        (D.edges T L : ℝ) ≤ t * D.missing T L - (4*t-2) * D.gamma S / S.card) ∧
      D.edges T L - D.missing T L / 2 ≤
        (D.gamma L / 2 - D.beta L) + (D.gamma T / 2 - D.beta T) := by
  obtain ⟨L,T,hp,half,one⟩ := h.endpoints n
  refine ⟨L,T,hp,?_,?_⟩
  · intro t lo hi
    have a := (Rat.cast_le (K := ℝ)).mpr half
    have b := (Rat.cast_le (K := ℝ)).mpr one
    push_cast at a b
    have pos : 0 < (S.card : ℝ) := by exact_mod_cast (show 0 < S.card by omega)
    apply le_of_mul_le_mul_left _ pos
    rw [mul_sub,mul_div_cancel₀ _ pos.ne']
    linarith only [mul_le_mul_of_nonneg_left b (show 0 ≤ 2*t-1 by linarith),
      mul_le_mul_of_nonneg_left a (mul_nonneg pos.le (show 0 ≤ 2-2*t by linarith))]
  have l : L ⊆ S := hp.2.2.2 ▸ subset_union_left
  have r : T ⊆ S := hp.2.2.2 ▸ subset_union_right
  linarith only [half,(h.mono l).feedback,(h.mono r).feedback]

/-- At slope 173/246 the same unit cut in Proposition 15 satisfies (27) and allows any rational
numerator up to 200 in place of 109 in (1). -/
theorem primary_cut (n : 2 ≤ S.card) :
    ∃ L T, Proper S L T ∧
      (∀ c : ℚ, c ≤ 200 →
        246*(S.card : ℚ)*D.edges T L + c*D.gamma S ≤ 173*(S.card : ℚ)*D.missing T L) ∧
      D.edges T L - D.missing T L / 2 ≤
        (D.gamma L / 2 - D.beta L) + (D.gamma T / 2 - D.beta T) := by
  obtain ⟨L,T,hp,all,comp⟩ := h.joint_cut n
  refine ⟨L,T,hp,?_,comp⟩
  intro c hc
  have pos : 0 < (S.card : ℝ) := by exact_mod_cast (show 0 < S.card by omega)
  have main := mul_le_mul_of_nonneg_left (all (173/246) (by norm_num) (by norm_num)) pos.le
  rw [mul_sub,mul_div_cancel₀ _ pos.ne'] at main
  have sharp : 246*(S.card : ℚ)*D.edges T L + 200*D.gamma S ≤
      173*(S.card : ℚ)*D.missing T L := by
    apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    linarith only [main]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right hc
    (div_nonneg (D.missing_nn S S) (by norm_num : (0:ℚ) ≤ 2)))).trans sharp

end MatchingHoles

namespace MatchingHoles

open OneArc CycleBound.Internal
variable {D S} (h : D.MatchingHoles S) (z : V → ℝ) (hz : ∀ x ∈ S, 0 ≤ z x)
variable {a b x y : V}

-- The two sets of middles of a missing pair are opposite corners
-- of a path rectangle. When both are nonempty they are singletons.
private lemma diagonal (f : x ∈ D.paths S a b) (r : y ∈ D.paths S b a) :
    D.gap x y := by
  have pair : (y,x) ∈ D.rect S a b := mem_product.mpr ⟨r,f⟩
  exact D.flip (mem_filter.mp (D.rect_sub S a b pair)).2.1

include h in
private lemma unique_middle (f : x ∈ D.paths S a b) (r : y ∈ D.paths S b a)
    {v : V} (p : v ∈ D.paths S a b) : v = x :=
  h (mem_filter.mp r).1 (mem_filter.mp p).1 (mem_filter.mp f).1
    (diagonal r p) (diagonal r f)

include h in
private lemma pivot_price (ha : a ∈ S) (hb : b ∈ S) (g : D.gap a b) :
    D.prodEdges z (right D S a) (left D S a) = z b * D.middleMass S z b a := by
  rw [prodEdges,← OneArc.row D S z D.edge a,plane,sum_eq_single_of_mem b hb]
  · rw [middleMass,paths,sum_filter,mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [OneArc.backward]
    by_cases p : D.edge b k ∧ D.edge k a
    · rw [ite_eq_left (And.intro g p),ite_eq_left p,mul_one]
    have no : ¬ (D.gap a b ∧ D.edge b k ∧ D.edge k a) := fun u ↦ p u.2
    simp only [ite_eq_right no,ite_eq_right p,mul_zero]
  intro j hj ne
  have ng : ¬ D.gap a j := fun f ↦ ne (h ha hj hb f g)
  simp [OneArc.backward,ng]

include h in
private lemma cycle_price (ha : a ∈ S) (hb : b ∈ S) (g : D.gap a b)
    (f : x ∈ D.paths S a b) (r : y ∈ D.paths S b a) :
    D.prodEdges z (right D S a) (left D S a) = z b*z y := by
  rw [pivot_price h z ha hb g,middleMass,sum_eq_single_of_mem y r]
  exact fun v hv ne ↦ (ne (unique_middle h r f hv)).elim

-- A hole crossing at a either keeps its direction at b or is one
-- of the two diagonals, which both reverse.
include h in
private lemma switch_gap (ha : a ∈ S) (hb : b ∈ S) (g : D.gap a b)
    (f : x ∈ D.paths S a b) (r : y ∈ D.paths S b a)
    {j k : V} (hj : j ∈ S) (hk : k ∈ S) (jk : D.gap j k)
    (tj : ¬ before D a j) (lk : before D a k) :
    (¬ before D b j ∧ before D b k) ∨ (¬ before D b k ∧ before D b j) := by
  by_cases jb : j = b
  · subst j
    have ka := h hb hk ha jk (D.flip g)
    subst k
    exact Or.inr ⟨not_or.mpr ⟨g.1,g.2.1⟩,Or.inl rfl⟩
  have aj : D.edge a j := by
    by_contra e
    exact jb (h ha hj hb ⟨fun p ↦ tj (Or.inl p.symm),e,fun p ↦ tj (Or.inr p)⟩ g)
  have ka : D.edge k a := Or.resolve_left lk fun e ↦ by
    subst k
    exact jb (h ha hj hb (D.flip jk) g)
  have rev : j = x → k = y → ¬ before D b k ∧ before D b j := by
    rintro rfl rfl
    have bk := (mem_filter.mp r).2.1
    exact ⟨not_or.mpr ⟨fun e ↦ D.loop b (e ▸ bk),D.asymm bk⟩,
      Or.inr (mem_filter.mp f).2.2⟩
  by_cases e : before D b j
  · have jx := unique_middle h f r (v := j) (mem_filter.mpr ⟨hj,aj,Or.resolve_left e jb⟩)
    have jy : D.gap j y := by rw [jx]; exact diagonal f r
    exact Or.inr (rev jx (h hj hk (mem_filter.mp r).1 jk jy))
  by_cases u : before D b k
  · exact Or.inl ⟨e,u⟩
  have bk : D.edge b k := by
    by_contra v
    have eq := h hb hk ha ⟨fun p ↦ u (Or.inl p.symm),v,fun p ↦ u (Or.inr p)⟩ (D.flip g)
    exact D.loop a (eq ▸ ka)
  have ky := unique_middle h r f (v := k) (mem_filter.mpr ⟨hk,bk,ka⟩)
  have kx : D.gap k x := by rw [ky]; exact diagonal r f
  exact Or.inr (rev (h hk hj (mem_filter.mp f).1 (D.flip jk) kx) ky)

include h hz in
private lemma switch_holes (ha : a ∈ S) (hb : b ∈ S) (g : D.gap a b)
    (f : x ∈ D.paths S a b) (r : y ∈ D.paths S b a) :
    D.prodHoles z (right D S a) (left D S a) ≤
      D.prodHoles z (right D S b) (left D S b) := by
  let sep := fun i j k ↦ crossing D D.gap i j k + crossing D D.gap i k j
  have count (i : V) : plane S z (sep i) =
      2*D.prodHoles z (right D S i) (left D S i) := by
    have flip := plane_flip S z (crossing D D.gap i)
    rw [prodHoles,← OneArc.row D S z D.gap i]
    simp only [sep,plane,mul_add,sum_add_distrib] at flip ⊢
    linarith only [flip]
  have le : plane S z (sep a) ≤ plane S z (sep b) := by
    refine sum_le_sum fun j hj ↦ sum_le_sum fun k hk ↦
      mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hz j hj) (hz k hk))
    have nn : 0 ≤ sep b j k := by
      unfold sep crossing
      split_ifs <;> norm_num
    by_cases jk : D.gap j k
    · have kj := D.flip jk
      have eval (i : V) : sep i j k =
          (if ¬ before D i j ∧ before D i k then (1 : ℝ) else 0) +
          (if ¬ before D i k ∧ before D i j then (1 : ℝ) else 0) := by
        simp [sep,crossing,jk,kj]
      by_cases u : before D a j <;> by_cases v : before D a k
      · rw [show sep a j k = 0 by simp [eval,u,v]]
        exact nn
      · rcases switch_gap h ha hb g f r hk hj kj v u with ⟨p,q⟩ | ⟨p,q⟩ <;>
          simp [eval,u,v,p,q]
      · rcases switch_gap h ha hb g f r hj hk jk u v with ⟨p,q⟩ | ⟨p,q⟩ <;>
          simp [eval,u,v,p,q]
      rw [show sep a j k = 0 by simp [eval,u,v]]
      exact nn
    have kj : ¬ D.gap k j := fun e ↦ jk (D.flip e)
    simp [sep,crossing,jk,kj]
  rw [count,count] at le
  linarith only [le]

-- Sum a row of crossing holes. This also permits reserving a second
-- row for the other diagonal without counting a hole twice.
include hz in
private lemma gap_bound {T L : Finset V} (st : T ⊆ S) (sl : L ⊆ S)
    (ha : a ∈ L) (hb : b ∈ T) (g : D.gap a b) :
    z b*z a ≤ D.prodHoles z T L := by
  have nn (j : V) (hj : j ∈ T) (k : V) (hk : k ∈ L) :
      0 ≤ if D.gap j k then z j*z k else 0 := by
    split
    · exact mul_nonneg (hz j (st hj)) (hz k (sl hk))
    exact le_rfl
  have le := single_le_sum (nn b hb) ha
  rw [ite_eq_left (D.flip g)] at le
  exact le.trans (single_le_sum (fun j hj ↦ sum_nonneg (nn j hj)) hb)

include h hz in
private lemma cycle_half (ha : a ∈ S) (hb : b ∈ S) (g : D.gap a b)
    (f : x ∈ D.paths S a b) (r : y ∈ D.paths S b a)
    (best : OneArc.cost D S z a ≤ OneArc.cost D S z b) :
    D.prodEdges z (right D S a) (left D S a) ≤
      D.prodHoles z (right D S a) (left D S a) / 2 := by
  have switch := switch_holes h z hz ha hb g f r
  unfold OneArc.cost at best
  rw [cycle_price h z ha hb g f r,cycle_price h z hb ha (D.flip g) r f] at best
  rw [cycle_price h z ha hb g f r]
  have le : z b*z y ≤ z a*z x := by linarith only [best,switch]
  obtain ⟨sx,ax,xb⟩ := mem_filter.mp f
  obtain ⟨sy,_,ya⟩ := mem_filter.mp r
  have al : a ∈ left D S a := mem_filter.mpr ⟨ha,Or.inl rfl⟩
  have bt : b ∈ right D S a := mem_filter.mpr ⟨hb,not_or.mpr ⟨g.1.symm,g.2.2⟩⟩
  have yl : y ∈ left D S a := mem_filter.mpr ⟨sy,Or.inr ya⟩
  have xt : x ∈ (right D S a).erase b := mem_erase.mpr
    ⟨fun e ↦ D.loop b (e ▸ xb),mem_filter.mpr
      ⟨sx,not_or.mpr ⟨fun e ↦ D.loop a (e ▸ ax),D.asymm ax⟩⟩⟩
  have second := gap_bound (D := D) z hz (T := (right D S a).erase b) (L := left D S a)
    (fun _ e ↦ (mem_filter.mp (mem_erase.mp e).2).1) (filter_subset _ _) yl xt (diagonal r f)
  have first : z b*z a ≤ ∑ k ∈ left D S a, if D.gap b k then z b*z k else 0 := by
    have nn (k : V) (hk : k ∈ left D S a) : 0 ≤ if D.gap b k then z b*z k else 0 := by
      split
      · exact mul_nonneg (hz b hb) (hz k (mem_filter.mp hk).1)
      exact le_rfl
    have u := single_le_sum nn al
    rw [ite_eq_left (D.flip g)] at u
    exact u
  have both : z b*z a + z x*z y ≤ D.prodHoles z (right D S a) (left D S a) := by
    unfold prodHoles
    rw [← add_sum_erase _ _ bt]
    exact add_le_add first second
  have nn := mul_nonneg (hz b hb) (hz y sy)
  have am : 2*(z b*z y) ≤ z b*z a + z x*z y := by
    refine le_of_sq_le_sq ?_ (add_nonneg (mul_nonneg (hz b hb) (hz a ha))
      (mul_nonneg (hz x sx) (hz y sy)))
    linarith only [mul_le_mul_of_nonneg_left le nn,sq_nonneg (z b*z a-z x*z y)]
  linarith only [am,both]

-- With no forward path, the pivot at b is free. If the original
-- cut misses the half bound, moving b left retains enough saving.
include h hz in
private lemma move_partner (ha : a ∈ S) (hb : b ∈ S) (g : D.gap a b)
    (none : ¬ (D.paths S a b).Nonempty)
    (best : OneArc.cost D S z a ≤ OneArc.cost D S z b)
    (bad : D.prodHoles z (right D S a) (left D S a) / 2 <
      D.prodEdges z (right D S a) (left D S a))
    (save : OneArc.cost D S z a < 0) :
    ∃ L T, Proper S L T ∧ D.prodEdges z T L = 0 ∧
      -OneArc.cost D S z a ≤ D.prodHoles z T L := by
  let L := left D S a
  let T := right D S a
  have al : a ∈ L := mem_filter.mpr ⟨ha,Or.inl rfl⟩
  have bt : b ∈ T := mem_filter.mpr ⟨hb,not_or.mpr ⟨g.1.symm,g.2.2⟩⟩
  obtain ⟨hd,hu⟩ := OneArc.partition D S a
  have bl : b ∉ L := fun e ↦ disjoint_left.mp hd e bt
  have old : z a*z b ≤ -OneArc.cost D S z a := by
    have bb : b ∈ left D S b := mem_filter.mpr ⟨hb,Or.inl rfl⟩
    have at' : a ∈ right D S b := mem_filter.mpr ⟨ha,not_or.mpr ⟨g.1,g.2.1⟩⟩
    have hit := gap_bound (D := D) z hz (T := right D S b) (L := left D S b)
      (filter_subset _ _) (filter_subset _ _) bb at' (D.flip g)
    have empty := (eq_empty_or_nonempty (D.paths S a b)).resolve_right none
    unfold OneArc.cost at best ⊢
    rw [pivot_price h z hb ha (D.flip g),middleMass,empty,sum_empty,mul_zero] at best
    linarith only [best,hit]
  have free : D.prodEdges z (T.erase b) (insert b L) = 0 := by
    refine sum_eq_zero fun j hj ↦ sum_eq_zero fun k hk ↦ ite_eq_right ?_
    obtain ⟨ne,tj⟩ := mem_erase.mp hj
    obtain ⟨sj,nj⟩ := mem_filter.mp tj
    have aj : D.edge a j := by
      by_contra e
      exact ne (h ha sj hb ⟨fun p ↦ nj (Or.inl p.symm),e,fun p ↦ nj (Or.inr p)⟩ g)
    rcases mem_insert.mp hk with rfl | lk
    · exact fun jb ↦ none ⟨j,mem_filter.mpr ⟨sj,aj,jb⟩⟩
    rcases (mem_filter.mp lk).2 with rfl | ka
    · exact D.asymm aj
    exact D.triangle ka aj
  have loss : D.prodHoles z T L = z a*z b + D.prodHoles z (T.erase b) L := by
    unfold prodHoles
    rw [← add_sum_erase T _ bt,sum_eq_single_of_mem a al,ite_eq_left (D.flip g),mul_comm (z b)]
    intro k hk ne
    exact ite_eq_right fun bk ↦ ne (h hb (mem_filter.mp hk).1 ha bk (D.flip g))
  have same : D.prodHoles z (T.erase b) (insert b L) = D.prodHoles z (T.erase b) L := by
    refine sum_congr rfl fun j hj ↦ ?_
    have tj := (mem_erase.mp hj).2
    have no : ¬ D.gap j b := by
      intro jb
      have ja := h hb (mem_filter.mp tj).1 ha (D.flip jb) (D.flip g)
      exact (mem_filter.mp tj).2 (Or.inl ja)
    rw [sum_insert bl,ite_eq_right no,zero_add]
  have keep : -OneArc.cost D S z a ≤ D.prodHoles z (T.erase b) (insert b L) := by
    rw [same]
    change D.prodHoles z T L / 2 < D.prodEdges z T L at bad
    change z a*z b ≤ -(D.prodEdges z T L - D.prodHoles z T L) at old
    change -(D.prodEdges z T L - D.prodHoles z T L) ≤ _
    linarith only [loss,bad,old]
  have nonempty : (T.erase b).Nonempty := by
    apply nonempty_iff_ne_empty.mpr
    intro e
    simp [e,prodHoles] at keep
    linarith only [save,keep]
  refine ⟨insert b L,T.erase b,⟨⟨b,mem_insert_self _ _⟩,nonempty,?_,?_⟩,free,keep⟩
  · exact disjoint_insert_left.mpr ⟨notMem_erase _ _,
      disjoint_left.mpr fun _ v w ↦ disjoint_left.mp hd v (mem_erase.mp w).2⟩
  rw [insert_union,union_comm L,← insert_union,insert_erase bt,union_comm]
  exact hu

include h hz in
private lemma weighted_endpoints (n : 2 ≤ S.card) :
    ∃ L T, Proper S L T ∧ D.prodEdges z T L ≤ D.prodHoles z T L / 2 ∧
      vertexMass S z*D.prodEdges z T L + D.holeMoment S z ≤
        vertexMass S z*D.prodHoles z T L := by
  rcases (D.moment_nn S z hz).eq_or_lt with zero | pos
  · obtain ⟨L,T,pr,c⟩ := D.zero_cut S z .primary hz n zero.symm
    have sl : L ⊆ S := subset_union_left.trans pr.2.2.2.subset
    have st : T ⊆ S := subset_union_right.trans pr.2.2.2.subset
    have u : D.prodHoles z T L = 0 := by
      refine sum_eq_zero fun j hj ↦ sum_eq_zero fun k hk ↦ ?_
      rcases (hz j (st hj)).eq_or_lt with e | pj
      · simp [← e]
      rcases (hz k (sl hk)).eq_or_lt with e | pk
      · simp [← e]
      exact ite_eq_right fun g ↦ ((D.moment_pos_iff S z hz).mpr
        ⟨j,st hj,k,sl hk,g,pj,pk⟩).ne zero
    have e : D.prodEdges z T L = 0 := by
      simp only [outerCost,Scale.lam,Scale.q,Scale.p,u] at c
      linarith only [c]
    exact ⟨L,T,pr,by simp [e,u],by simp [e,u,← zero]⟩
  obtain ⟨a,ha,minimal⟩ := S.exists_min_image (OneArc.cost D S z) (card_pos.mp (by omega))
  have avg := sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (minimal j hj) (hz j hj)
  rw [← sum_mul] at avg
  have bound : vertexMass S z*OneArc.cost D S z a + D.holeMoment S z ≤ 0 := by
    unfold vertexMass
    linarith only [avg,D.slope_one_identity S z,D.oneArcMass_nonneg S z hz]
  have nn : 0 ≤ vertexMass S z := sum_nonneg hz
  have save : OneArc.cost D S z a < 0 := by
    by_contra! e
    linarith only [mul_nonneg nn e,bound,pos]
  by_cases half : D.prodEdges z (right D S a) (left D S a) ≤
      D.prodHoles z (right D S a) (left D S a) / 2
  · have nt : (right D S a).Nonempty := by
      apply nonempty_iff_ne_empty.mpr
      intro e
      simp [OneArc.cost,e,prodEdges,prodHoles] at save
    refine ⟨left D S a,right D S a,
      ⟨⟨a,mem_filter.mpr ⟨ha,Or.inl rfl⟩⟩,nt,OneArc.partition D S a⟩,half,?_⟩
    unfold OneArc.cost at bound
    linarith only [bound]
  have bad := lt_of_not_ge half
  have rev : ∃ b ∈ S, D.gap a b ∧ (D.paths S b a).Nonempty := by
    by_contra none
    have free : D.prodEdges z (right D S a) (left D S a) = 0 := by
      rw [prodEdges,← OneArc.row D S z D.edge a,plane]
      refine sum_eq_zero fun j hj ↦ sum_eq_zero fun k hk ↦ ?_
      have no : ¬ (D.gap a j ∧ D.edge j k ∧ D.edge k a) := by
        rintro ⟨g,jk,ka⟩
        exact none ⟨j,hj,g,k,mem_filter.mpr ⟨hk,jk,ka⟩⟩
      rw [OneArc.backward,ite_eq_right no,mul_zero]
    unfold OneArc.cost at save
    linarith only [free,bad,save]
  obtain ⟨b,hb,g,y,r⟩ := rev
  by_cases path : (D.paths S a b).Nonempty
  · obtain ⟨x,f⟩ := path
    exact (half (cycle_half h z hz ha hb g f r (minimal b hb))).elim
  obtain ⟨L,T,pr,e,u⟩ := move_partner h z hz ha hb g path (minimal b hb) bad save
  refine ⟨L,T,pr,by linarith only [e,u,save],?_⟩
  rw [e,mul_zero]
  linarith only [mul_le_mul_of_nonneg_left u nn,bound]

include h hz in
private lemma half_rank :
    ∃ p : V → ℚ, (∀ x, CycleBound.UnitFrac (p x)) ∧ D.prodLoss z p S S ≤ D.weightedGamma S z / 2 := by
  revert h hz
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro h hz
    by_cases n : 2 ≤ S.card
    · obtain ⟨L,T,⟨⟨a,ha⟩,⟨b,hb⟩,hd,hu⟩,half,_⟩ := weighted_endpoints h z hz n
      have l : L ⊂ S := by
        rw [← hu]
        exact ⟨subset_union_left,fun sub ↦ disjoint_left.mp hd (sub (mem_union_right _ hb)) hb⟩
      have r : T ⊂ S := by
        rw [← hu]
        exact ⟨subset_union_right,fun sub ↦ disjoint_left.mp hd ha (sub (mem_union_left _ ha))⟩
      obtain ⟨p,hp,u⟩ := ih L l (h.mono l.1) (fun x hx ↦ hz x (l.1 hx))
      obtain ⟨q,hq,v⟩ := ih T r (h.mono r.1) (fun x hx ↦ hz x (r.1 hx))
      have e := D.prod_concat z L T hd p q hp hq
      have count := D.weightedGamma_split z L T hd
      rw [hu] at e count
      refine ⟨joinRank L p q,?_,by linarith only [count,e,u,v,half]⟩
      intro x
      unfold joinRank
      split
      · constructor <;> linarith only [(hp x).lo,(hp x).hi]
      constructor <;> linarith only [(hq x).lo,(hq x).hi]
    have zero : D.prodLoss z (fun _ ↦ 0) S S = 0 := by
      have small : S.card ≤ 1 := by omega
      refine sum_eq_zero fun a ha ↦ sum_eq_zero fun b hb ↦ ?_
      simp [card_le_one.mp small a ha b hb]
    exact ⟨fun _ ↦ 0,fun _ ↦ ⟨le_rfl,zero_le_one⟩,
      zero.le.trans (div_nonneg (Interpolation.gamma_nonneg D S z hz) (by norm_num))⟩

include h hz in
/-- With matching holes the minimum product deletion price is at most
half the total hole price, including on empty and singleton induced sets. -/
theorem weighted_feedback : D.weightedBeta S z ≤ D.weightedGamma S z / 2 := by
  obtain ⟨p,_,bound⟩ := half_rank h z hz
  have le := D.weightedBeta_le S z _ (D.is_feedback S p)
  rw [← D.prodLoss_back] at le
  exact le.trans bound

include h hz in
/-- For fixed nonnegative masses, Appendix E.1 gives one proper cut that saves at least (2t−1)H
from the allowance tW u_z for W e_z at every slope 1/2 ≤ t ≤ 1 and satisfies the product price
version of (27). -/
theorem weighted_joint_cut (n : 2 ≤ S.card) :
    ∃ L T, Proper S L T ∧
      (∀ t : ℝ, 1/2 ≤ t → t ≤ 1 →
        vertexMass S z*D.prodEdges z T L + (2*t-1)*D.holeMoment S z ≤
          t*vertexMass S z*D.prodHoles z T L) ∧
      D.prodEdges z T L - D.prodHoles z T L / 2 ≤
        (D.weightedGamma L z / 2 - D.weightedBeta L z) +
        (D.weightedGamma T z / 2 - D.weightedBeta T z) := by
  obtain ⟨L,T,pr,half,one⟩ := weighted_endpoints h z hz n
  refine ⟨L,T,pr,?_,?_⟩
  · intro t lo hi
    have nn : 0 ≤ vertexMass S z := sum_nonneg hz
    linarith only [mul_le_mul_of_nonneg_left one (show 0 ≤ 2*t-1 by linarith),
      mul_le_mul_of_nonneg_left half (mul_nonneg nn (show 0 ≤ 2-2*t by linarith))]
  have l : L ⊆ S := subset_union_left.trans pr.2.2.2.subset
  have r : T ⊆ S := subset_union_right.trans pr.2.2.2.subset
  have pl := (h.mono l).weighted_feedback z (fun x hx ↦ hz x (l hx))
  have pt := (h.mono r).weighted_feedback z (fun x hx ↦ hz x (r hx))
  linarith only [half,pl,pt]

end MatchingHoles

namespace OrderedCycles

/-- The only holes in an ordered join of directed four-cycles are the diagonals within the
copies, so the join meets the matching hypothesis of Proposition 15. -/
theorem matching (m : ℕ) : graph.MatchingHoles (vertices m) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ ⟨k,c⟩ ha hb hc ab ac
  obtain ⟨rfl,g⟩ := (gaps i a j b).mp ab
  obtain ⟨rfl,f⟩ := (gaps i a k c).mp ac
  have unique : b = c := by
    have aa := (mem_product.mp ha).2
    have bb := (mem_product.mp hb).2
    have cc := (mem_product.mp hc).2
    simp only [FourCycle.vertices,mem_insert,mem_singleton] at aa bb cc
    rcases aa with rfl | rfl | rfl | rfl <;>
      norm_num [gap,FourCycle.four,FourCycle.E] at g f <;> omega
  rw [unique]

/-- The ordered join in Proposition 15 needs exactly one deletion per directed four-cycle, so
its minimum of m deletions attains half the number of holes. -/
theorem beta_join (m : ℕ) : graph.beta (vertices m) = m := by
  have upper := (matching m).feedback
  rw [holes] at upper
  obtain ⟨p,_,he⟩ := graph.beta_rank (vertices m)
  rw [losses,blocks] at he
  have lower : (m:ℚ) ≤ graph.beta (vertices m) := by
    rw [← he]
    calc
      _ = ∑ _i ∈ range m, (1:ℚ) := by simp
      _ ≤ _ := by
        refine sum_le_sum fun i hi ↦ ?_
        refine le_trans ?_ (single_le_sum (fun j _ ↦
          sum_nonneg fun a _ ↦ sum_nonneg fun b _ ↦ ?_) hi)
        · have le := FourCycle.four.beta_le_losses FourCycle.vertices (fun a ↦ p (i,a))
          rw [FourCycle.beta_eq,Nat.cast_one] at le
          simp only [same]
          exact le
        split <;> norm_num
  exact_mod_cast (show (graph.beta (vertices m) : ℚ) = m by linarith only [upper,lower])

/-- On every nonempty ordered join of directed four-cycles, one proper cut attains equality both
in the cut bound of Proposition 15 for all slopes from 1/2 to 1 and in the child inequality
(27). -/
theorem joint_sharp (m : ℕ) (hm : 0 < m) :
    ∃ L T, Proper (vertices m) L T ∧
      (∀ t : ℝ, 1/2 ≤ t → t ≤ 1 →
        (graph.edges T L : ℝ) = t * graph.missing T L -
          (4*t-2) * graph.gamma (vertices m) / (vertices m).card) ∧
      graph.edges T L - graph.missing T L / 2 =
        (graph.gamma L / 2 - graph.beta L) + (graph.gamma T / 2 - graph.beta T) := by
  obtain ⟨L,T,hp,all,comp⟩ := (matching m).joint_cut (by rw [order]; omega)
  refine ⟨L,T,hp,fun t lo hi ↦ le_antisymm (all t lo hi) ?_,le_antisymm comp ?_⟩
  · rw [holes,order]
    push_cast
    have pos : 0 < (m:ℝ) := by exact_mod_cast hm
    have eq : (4*t-2)*(2*(m:ℝ))/(4*m) = (4*t-2)/2 := by field_simp; ring
    rw [eq]
    linarith only [lower m t lo hi hp]
  have cost := graph.beta_le_cut (vertices m) hp
  have split := graph.gamma_split L T hp.2.2.1
  rw [hp.2.2.2,holes] at split
  rw [beta_join] at cost
  linarith only [split,cost]

/-- The ordered join from Proposition 8 forces the coefficient of γ/n in the unit cut bound to
be at most 4t−2 even for matching holes at a single order 4m with m ≥ 1 and 1/2 ≤ t ≤ 1. -/
theorem matching_ceiling (m : ℕ) (hm : 0 < m) (t c : ℝ)
    (lo : 1/2 ≤ t) (hi : t ≤ 1)
    (bound : ∀ (G : Graph Vertex) (A : Finset Vertex), G.MatchingHoles A → A.card = 4*m →
      ∃ L T, Proper A L T ∧ (G.edges T L : ℝ) ≤
        t * G.missing T L - c * G.gamma A / A.card) :
    c ≤ 4*t-2 := by
  obtain ⟨L,T,hp,hc⟩ := bound graph (vertices m) (matching m) (order m)
  rw [holes,order] at hc
  push_cast at hc
  have pos : 0 < (m:ℝ) := by exact_mod_cast hm
  have eq : c*(2*(m:ℝ))/(4*m) = c/2 := by field_simp; ring
  rw [eq] at hc
  linarith only [hc,lower m t lo hi hp]

end OrderedCycles
end CycleBound.Graph
