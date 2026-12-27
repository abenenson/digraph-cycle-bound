module

public import DigraphCycleBound.Transfer
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Card

@[expose] public section

/-! This file defines the graph and the unit counts for the path rectangles of Section 3.1, then
proves overlap and three-hole bounds for a separate rational calculation. Read Foundation.lean
next for cuts and feedback arc sets, or Proof/FlankSpread.lean for the weighted overlap
argument. -/

open Finset CycleBound.Internal.RationalTransfer
open scoped Classical
noncomputable section
namespace CycleBound

/-- Simple oriented graph without a directed triangle. -/
structure Graph (V : Type*) where
  edge : V → V → Prop
  asymm : ∀ {i j}, edge i j → ¬ edge j i
  triangle : ∀ {i j k}, edge i j → edge j k → ¬ edge k i

namespace Graph
variable {V : Type*} (D : Graph V) (S : Finset V) (i j k : V)

/-- The ordered pair (i, j) represents a hole when i and j are distinct and neither sends an arc
to the other. -/
def gap (i j : V) := i ≠ j ∧ ¬D.edge i j ∧ ¬D.edge j i

/-- Reversing the order of the endpoints preserves a hole. -/
lemma flip {i j : V} (e : D.gap i j) : D.gap j i := ⟨e.1.symm,e.2.2,e.2.1⟩

/-- Asymmetry rules out loops, so a vertex contributes no arc to itself. -/
@[simp] lemma loop : ¬ D.edge i i := fun e ↦ D.asymm e e
/-- A vertex is never its own missing neighbor, so the diagonal contributes no holes. -/
@[simp] lemma self : ¬ D.gap i i := fun e ↦ e.1 rfl

/-- The set 𝒫ᵢⱼ of Section 3.1 consists of the vertices in S that can serve as the middle of a
directed two-step path from i to j. -/
def paths := S.filter fun v ↦ D.edge i v ∧ D.edge v j
/-- The unit count mᵢⱼ counts the possible middle vertices in 𝒫ᵢⱼ, while middleMass sums their
masses. -/
def m : ℚ := (D.paths S i j).card
/-- Here q is the unit path bias xᵢⱼ of (9), the excess of paths from i to j over paths from j
to i divided by their total, with value zero when both counts vanish. -/
def q := bias (D.m S i j) (D.m S j i)
/-- The unit weight wᵢⱼ of (9) is the harmonic mean of the opposite path counts, with value zero
if either direction is absent. -/
def w := weight (D.m S i j) (D.m S j i)
/-- The sample set 𝒢ᵢ of Section 3.1 consists of ordered nonadjacent ends in S of two-step paths
through i, with the incoming end first. -/
def holes := (S ×ˢ S).filter fun p ↦ D.gap p.1 p.2 ∧ D.edge p.1 i ∧ D.edge i p.2
/-- The unit count gᵢ counts samples in 𝒢ᵢ, while sampleMass sums the products of their endpoint
masses. -/
def g : ℚ := (D.holes S i).card
/-- The rectangle ℛᵢⱼ pairs a middle vertex on a path from j to i with one on a path from i to
j, giving the samples that hit j at pivot i. -/
def rect := D.paths S j i ×ˢ D.paths S i j
/-- At unit masses the area of ℛᵢⱼ counts the samples at i that hit j. -/
def area : ℚ := (D.rect S i j).card
/-- The unit intersection count Ξᵢ of Section 4.2 counts samples at i that hit both j and k
before division by gᵢ. -/
def common : ℚ := (D.rect S i j ∩ D.rect S i k).card
/-- The hit rate rᵢⱼ of (9) is the fraction of samples at i that hit j under uniform sampling,
with value zero for an empty sample set. -/
def r := D.area S i j / D.g S i
/-- The unit double-hit probability Jᵢ of Section 3.2 is the fraction of samples at i that hit
both j and k, with value zero when gᵢ vanishes. -/
def joint := D.common S i j k / D.g S i
/-- The factor X in (17) combines the two harmonic weights at i per sample and is the unit-count
counterpart of harmonicCross. -/
def cross := D.w S i j * D.w S i k / D.g S i

/-- The opposite path counts are nonnegative, as required for the bias and weight identities. -/
lemma mn : 0 ≤ D.m S i j := by unfold m; positivity
/-- Nonnegativity of the sample count lets the rate bounds treat empty and positive sample sets
separately. -/
lemma gn : 0 ≤ D.g S i := by unfold g; positivity
/-- Nonnegativity of the rectangle count gives the lower bound on the hit rate. -/
lemma an : 0 ≤ D.area S i j := by unfold area; positivity
/-- Nonnegativity of the intersection count gives the lower bound on the double-hit probability. -/
lemma cn : 0 ≤ D.common S i j k := by unfold common; positivity

/-- Reversing the endpoints negates the path bias as in (10), allowing the three pivots to use
one cyclic choice of signs. -/
lemma qrev : D.q S j i = -D.q S i j := by
  unfold q bias
  rw [add_comm (D.m S j i),← neg_div,neg_sub]

/-- The harmonic weight in (10) is the same at both ends of a hole, so the two directions carry
the same weight before transfer. -/
lemma wrev : D.w S j i = D.w S i j := by unfold w weight; ring

/-- Swapping the two tested vertices preserves the intersection count and lets either rectangle
supply an upper bound. -/
lemma crev : D.common S i k j = D.common S i j k := by unfold common; rw [inter_comm]

/-- Every pair in ℛᵢⱼ is a valid sample at i because either arc between its ends would close a
directed triangle. -/
lemma rect_sub : D.rect S i j ⊆ D.holes S i := by
  rintro ⟨x,y⟩ hx
  simp only [rect,paths,mem_product,mem_filter] at hx
  obtain ⟨⟨xs,jx,xi⟩,ys,iy,yj⟩ := hx
  have ne : x ≠ y := by rintro rfl; exact D.asymm xi iy
  exact mem_filter.mpr ⟨mem_product.mpr ⟨xs,ys⟩,
    ⟨ne,D.triangle yj jx,D.triangle xi iy⟩,xi,iy⟩

/-- Counting the rows and columns of ℛᵢⱼ gives the product of the two opposite path counts in
(9). -/
lemma area_eq : D.area S i j = D.m S i j*D.m S j i := by
  simp [area,rect,m,card_product,mul_comm]

/-- A rectangle fits inside the sample set at i, so its size cannot exceed the denominator of
its hit rate. -/
lemma ag : D.area S i j ≤ D.g S i :=
  Nat.cast_le.mpr (card_le_card (D.rect_sub S i j))

/-- Every double hit is a hit on j, which bounds the intersection count by the first rectangle
size. -/
lemma ca : D.common S i j k ≤ D.area S i j :=
  Nat.cast_le.mpr (card_le_card inter_subset_left)

/-- Counting the union inside 𝒢ᵢ bounds the sum of the two rectangle sizes by the sample count
plus their overlap. -/
lemma union : D.area S i j+D.area S i k ≤ D.g S i+D.common S i j k := by
  have h₁ := card_le_card (union_subset (D.rect_sub S i j) (D.rect_sub S i k))
  have h₂ := card_union_add_card_inter (D.rect S i j) (D.rect S i k)
  unfold area common g
  exact_mod_cast (show (D.rect S i j).card + (D.rect S i k).card ≤
    (D.holes S i).card + (D.rect S i j ∩ D.rect S i k).card by omega)

/-- The unit hit rate lies between zero and one even when the pivot has no sample. -/
lemma rf : UnitFrac (D.r S i j) := by
  unfold r
  rcases (D.gn S i).eq_or_lt with h | h
  · rw [← h,div_zero]; exact ⟨le_rfl,zero_le_one⟩
  exact ⟨div_nonneg (D.an S i j) h.le,(div_le_one h).mpr (D.ag S i j)⟩

/-- Multiplying Jᵢ by gᵢ recovers the intersection count Ξᵢ even for an empty sample set. -/
lemma joint_eq : D.joint S i j k*D.g S i = D.common S i j k := by
  unfold joint
  by_cases he : D.g S i = 0
  · rw [he,mul_zero]
    linarith [D.cn S i j k,D.ca S i j k,D.ag S i j]
  exact div_mul_cancel₀ _ he

/-- The two hit rates and their double-hit probability give nonnegative probabilities for each
of the four hit and miss outcomes. -/
lemma joint_ok : Joint (D.r S i j) (D.r S i k) (D.joint S i j k) := by
  unfold r joint
  have hg := D.gn S i
  refine ⟨div_nonneg (D.cn S i j k) hg,div_le_div_of_nonneg_right (D.ca S i j k) hg,
    div_le_div_of_nonneg_right (by rw [D.crev S i k j]; exact D.ca S i k j) hg,?_⟩
  rcases hg.eq_or_lt with h | h
  · simp [← h]
  rw [← add_div,div_le_iff₀ h,add_mul,one_mul,div_mul_cancel₀ _ h.ne']
  exact D.union S i j k

/-- The squared path bias is at most one, which also controls the bias difference when there are
no double hits. -/
lemma q2 : D.q S i j ^ 2 ≤ 1 := (path_id (D.mn S i j) (D.mn S j i)).1

/-- Identity (10) expresses the squared harmonic weight as the rectangle size discounted by the
squared bias. -/
lemma w2 : D.w S i j ^ 2 = D.area S i j*(1-D.q S i j ^ 2) := by
  rw [D.area_eq]
  exact (path_id (D.mn S i j) (D.mn S j i)).2.1

/-- The rate and bias bounds together with the square identity for X in (17) supply the inputs
for the rational three-hole estimate. -/
lemma pair : Pair (D.r S i j) (D.r S i k) (D.r S j i) (D.r S k i)
    (D.q S i j) (D.q S i k) (D.cross S i j k) := by
  refine ⟨D.rf S i j,D.rf S i k,D.rf S j i,D.rf S k i,D.q2 S i j,D.q2 S i k,?_⟩
  unfold cross r
  rw [div_pow,mul_pow,D.w2,D.w2]
  ring

/-- Factoring the rectangle intersection into shared rows and shared columns makes it possible
to count the overlap on each axis separately. -/
lemma cprod : D.common S i j k =
    ((D.paths S j i ∩ D.paths S k i).card : ℚ) *
      (D.paths S i j ∩ D.paths S i k).card := by
  simp [common,rect,product_inter_product,card_product]

/-- A double hit uses a column from ℛᵢⱼ and a row from ℛᵢₖ, giving one of the two mixed products
in the overlap argument. -/
lemma c_bound : D.common S i j k ≤ D.m S i j * D.m S k i := by
  rw [D.cprod,mul_comm]
  unfold m
  exact mul_le_mul (Nat.cast_le.mpr (card_le_card inter_subset_left))
    (Nat.cast_le.mpr (card_le_card inter_subset_right)) (by positivity) (by positivity)

/-- In the unit-count overlap argument corresponding to Lemma 5, frequent double hits force the
two path biases to be close. -/
lemma spread : Spread (D.q S i j) (D.q S i k) (D.joint S i j k) := by
  have jn := (D.joint_ok S i j k).both
  have jf := UnitFrac.mk jn ((D.joint_ok S i j k).onlyL.trans (D.rf S i j).hi)
  have m1 := D.mn S i j
  have m2 := D.mn S j i
  have m3 := D.mn S i k
  have m4 := D.mn S k i
  by_cases hz : D.joint S i j k = 0
  · have q1 := abs_le_of_sq_le_sq' (a := D.q S i j) (b := (1:ℚ)) (by simpa using D.q2 S i j) zero_le_one
    have q2 := abs_le_of_sq_le_sq' (a := D.q S i k) (b := (1:ℚ))
      (by simpa using D.q2 S i k) zero_le_one
    have he : |D.q S i j-D.q S i k| ≤ 2 := abs_le.mpr ⟨by linarith,by linarith⟩
    unfold Spread
    rw [hz]
    linarith
  have gp : 0 < D.g S i := (D.gn S i).lt_of_ne (by
    intro e; exact hz (by simp [joint,← e]))
  have cp : 0 < D.common S i j k := by
    rw [← D.joint_eq]
    exact mul_pos (lt_of_le_of_ne jn (Ne.symm hz)) gp
  have ap := cp.trans_le (D.ca S i j k)
  have ak := cp.trans_le (show D.common S i j k ≤ D.area S i k by
    rw [D.crev S i k j]; exact D.ca S i k j)
  rw [D.area_eq] at ap ak
  have sp : 0 < D.m S i j+D.m S j i := by nlinarith
  have sk : 0 < D.m S i k+D.m S k i := by nlinarith
  apply overlap (A := D.m S i j * D.m S k i) (B := D.m S i k * D.m S j i)
    (D := D.m S i j * D.m S i k + D.m S j i * D.m S k i) jf gp
    (by positivity) (by positivity) (by positivity)
  · rw [D.joint_eq,D.crev S i k j]; exact D.c_bound S i k j
  · rw [D.joint_eq]; exact D.c_bound S i j k
  · have h1 : D.area S i j+D.area S i k ≤ (1+D.joint S i j k)*D.g S i := by
      rw [add_mul,one_mul,D.joint_eq]; exact D.union S i j k
    have hh := pow_le_pow_left₀ (add_nonneg (D.an S i j) (D.an S i k)) h1 2
    have hh' := sq_nonneg (D.area S i j-D.area S i k)
    simp only [area_eq] at hh hh'
    linarith only [hh,hh']
  · linarith only [sq_nonneg (D.m S i j*D.m S i k-D.m S j i*D.m S k i)]
  · linarith only [mul_pos sp sk]
  · unfold q bias
    field_simp
    ring

private lemma boxes {p q r s m n : ℚ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hm : p+s ≤ m) (hn : q+r ≤ n) :
    p*q+r*s+min (p*q) (r*s) ≤ n*m := by
  have ht := mul_le_mul hn hm (add_nonneg hp hs) ((add_nonneg hq hr).trans hn)
  have he : min (p*q) (r*s) ≤ q*s+r*p := by
    apply le_of_sq_le_sq _ (by positivity)
    have ha := mul_le_mul (min_le_left (p*q) (r*s)) (min_le_right (p*q) (r*s))
      (le_min (by positivity) (by positivity)) (by positivity)
    linarith only [ha,sq_nonneg (q*s),sq_nonneg (r*p),show 0 ≤ p*q*r*s by positivity]
  linarith only [ht,he]

/-- The two opposite intersection blocks in ℛᵢⱼ leave room for cross blocks whose combined size
is at least the smaller intersection count. -/
lemma extra : D.common S i j k+D.common S j i k+
    min (D.common S i j k) (D.common S j i k) ≤ D.area S i j := by
  rw [D.cprod,D.cprod,D.area_eq]
  apply boxes (by positivity) (by positivity) (by positivity) (by positivity)
  · have hd : Disjoint (D.paths S j i ∩ D.paths S k i)
        (D.paths S j i ∩ D.paths S j k) := by
      apply disjoint_left.mpr
      intro x hx hy
      exact D.asymm (mem_filter.mp (mem_inter.mp hx).2).2.1
        (mem_filter.mp (mem_inter.mp hy).2).2.2
    unfold m
    rw [← Nat.cast_add,← card_union_of_disjoint hd]
    exact Nat.cast_le.mpr (card_le_card (union_subset inter_subset_left inter_subset_left))
  · have hd : Disjoint (D.paths S i j ∩ D.paths S i k)
        (D.paths S i j ∩ D.paths S k j) := by
      apply disjoint_left.mpr
      intro x hx hy
      exact D.asymm (mem_filter.mp (mem_inter.mp hx).2).2.2
        (mem_filter.mp (mem_inter.mp hy).2).2.1
    unfold m
    rw [← Nat.cast_add,← card_union_of_disjoint hd]
    exact Nat.cast_le.mpr (card_le_card (union_subset inter_subset_left inter_subset_left))

/-- Combining the cross blocks from both rectangles at i strengthens the bound on the three
intersection counts by two additional minima. -/
lemma space : D.common S i j k+D.common S j k i+D.common S k i j +
    (min (D.common S i j k) (D.common S j k i)+
    min (D.common S i j k) (D.common S k i j)) ≤ D.g S i := by
  have h1 := D.extra S i j k
  have h2 := D.extra S i k j
  rw [D.crev S j k i] at h1
  rw [D.crev S i j k] at h2
  linarith only [h1,h2,D.union S i j k]

/-- As in Section 4.2, the sample count at any pivot is at least the sum of all three
intersection counts. -/
lemma room : D.common S i j k+D.common S j k i+D.common S k i j ≤ D.g S i :=
  le_trans (le_add_of_nonneg_right (add_nonneg
    (le_min (D.cn S i j k) (D.cn S j k i)) (le_min (D.cn S i j k) (D.cn S k i j))))
    (D.space S i j k)

/-- A vanishing intersection count gives zero double-hit probability, including when the
denominator also vanishes. -/
lemma joint_zero (e : D.common S i j k = 0) : D.joint S i j k = 0 := by simp [joint,e]

/-- In the separate rational calculation, ind is the contribution at i to the cyclic three-hole
sum corresponding to (20), evaluated with unit counts. -/
def ind := independent (D.r S i j) (D.r S i k) (D.r S j i) (D.r S k i)
  (D.cross S i j k) (D.joint S i j k) (D.q S i j) (D.q S i k)

/-- Choosing i with the largest raw intersection count lets the concentration estimate bound the
rational three-hole sum by zero. -/
lemma ind_max (h1 : D.common S j k i ≤ D.common S i j k)
    (h2 : D.common S k i j ≤ D.common S i j k) :
    D.ind S i j k+D.ind S j k i+D.ind S k i j ≤ 0 := by
  have hg := D.space S i j k
  rw [min_eq_right h1,min_eq_right h2] at hg
  have hi := D.joint_ok S i j k
  have hj := D.joint_ok S j k i
  have hk := D.joint_ok S k i j
  have hh := concentration (D.cn S i j k) (D.cn S j k i) (D.cn S k i j)
    h1 h2 hi.both hj.both hk.both (D.joint_eq S i j k) (D.joint_eq S j k i)
    (D.joint_eq S k i j) hg (by linarith only [D.room S j k i])
    (by linarith only [D.room S k i j]) (D.joint_zero S i j k) (D.joint_zero S j k i)
    (D.joint_zero S k i j)
  have A := D.pair S i j k
  have B := D.pair S j k i
  have C := D.pair S k i j
  unfold ind
  rw [D.qrev S k i] at A ⊢
  rw [D.qrev S i j] at B ⊢
  rw [D.qrev S j k] at C ⊢
  exact independent_sum A B C hi hj hk hh.1 hh.2

/-- Rotating a largest intersection count into the first position proves that the rational
three-hole sum is nonpositive in any cyclic order. -/
lemma ind_sum : D.ind S i j k+D.ind S j k i+D.ind S k i j ≤ 0 := by
  rcases le_total (D.common S j k i) (D.common S i j k) with h1 | h1
  · rcases le_total (D.common S k i j) (D.common S i j k) with h2 | h2
    · exact D.ind_max S i j k h1 h2
    linarith only [D.ind_max S k i j h2 (h1.trans h2)]
  rcases le_total (D.common S k i j) (D.common S j k i) with h2 | h2
  · linarith only [D.ind_max S j k i h2 h1]
  linarith only [D.ind_max S k i j (h1.trans h2) h2]
