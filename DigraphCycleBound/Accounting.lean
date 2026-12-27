module

public import DigraphCycleBound.Triples
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! This separate unit-count calculation sums the path costs of Section 3.3 and the three pivot
positions of Section 3.4 using its own rational constants. Here mid, m and g are the unit
versions of middleEntry, middleMass and sampleMass. Read Proof/PathLedger.lean next for the
product-weighted calculation used in the bounds. -/

open Finset CycleBound.Internal.RationalTransfer
open scoped Classical
noncomputable section
namespace CycleBound.Graph
variable {V : Type*} (D : Graph V) (S : Finset V) (i j k : V)

/-- Counting two-step paths through i whose two ends are not adjacent gives the pivot count gᵢ
of Section 3.1. -/
lemma sum_mid : (∑ j ∈ S, ∑ k ∈ S, D.mid i j k) = D.g S i := by
  unfold g holes
  rw [← sum_boole, sum_product]
  rfl

/-- An ordered hole ij contributes the count mᵢⱼ of two-step paths from i to j in Section 3.1,
and all other pairs contribute zero. -/
def out := if D.gap i j then D.m S i j else 0
/-- The unit version of Vᵢ in Section 3.3 sums the transferred path terms fᵢⱼwᵢⱼ over the
nonneighbors of i before squaring. -/
def volume := ∑ x ∈ S, D.part S i x
/-- The number sᵢ of holes incident to i in S is the unit version of the incident price Iᵢ in
Section 2.1. -/
def count := ∑ x ∈ S, if D.gap i x then (1:ℚ) else 0

/-- Counting open two-step paths by ordered endpoints gives the same total as counting by the
middle vertex, so the endpoint bills can use the pivot counts gᵢ. -/
lemma sum_out : (∑ i ∈ S, ∑ j ∈ S, D.out S i j) = ∑ i ∈ S, D.g S i := by
  have he (i j : V) : D.out S i j = ∑ k ∈ S, D.mid k i j := by
    unfold out m paths mid
    by_cases h : D.gap i j
    · simp [h]
    simp [h]
  simp only [he,← sum_mid]
  conv_lhs => arg 2; ext; rw [sum_comm]
  rw [sum_comm]

/-- Combining both orders of a hole cancels the transfer between endpoints and recovers the path
cost in (15) summed over both orders. -/
lemma sum_bill : (∑ k ∈ S, D.bill S i j k) + (∑ k ∈ S, D.bill S j i k) =
    (1-μ)*(D.out S i j+D.out S j i)+2*μ*(D.part S i j+D.part S j i) := by
  by_cases e : D.gap i j
  · have h (x y : V) (p : D.gap x y) : (∑ k ∈ S, D.bill S x y k) =
        lam*((1-P (D.q S x y))*D.m S x y+P (D.q S x y)*D.m S y x) := by
      simp only [bill,ite_eq_left p,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,m,paths]
      ring
    rw [h i j e,h j i (D.flip e)]
    simp only [out,part,ite_eq_left e,ite_eq_left (D.flip e)]
    have h1 := (path_id (D.mn S i j) (D.mn S j i)).2.2
    have h2 := (path_id (D.mn S j i) (D.mn S i j)).2.2
    change _ = _ + 2*μ*D.w S i j at h1
    change _ = _ + 2*μ*D.w S j i at h2
    rw [D.wrev S i j] at h2 ⊢
    unfold q f
    rw [h1,h2]
    ring
  have e' : ¬ D.gap j i := fun x ↦ e (D.flip x)
  simp [bill,part,out,e,e']

/-- Summing the paired bills expresses the whole endpoint cost in terms of the middle counts gᵢ
and the transferred sums Vᵢ. -/
lemma bills : (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, D.bill S i j k) =
    (1-μ)*(∑ i ∈ S, D.g S i)+2*μ*(∑ i ∈ S, D.volume S i) := by
  have hh := sum_congr (s₁ := S) rfl (fun i _ ↦
    sum_congr (s₁ := S) rfl (fun j _ ↦ D.sum_bill S i j))
  simp only [sum_add_distrib,← mul_sum] at hh
  have rev (v : V → V → ℚ) : (∑ i ∈ S, ∑ j ∈ S, v j i) =
      ∑ i ∈ S, ∑ j ∈ S, v i j := sum_comm
  rw [rev (fun i j ↦ ∑ k ∈ S, D.bill S i j k),rev (D.out S),rev (D.part S),
    D.sum_out S] at hh
  unfold volume
  linarith only [hh]

/-- The square in Section 3.3 bounds the remaining path cost at i by the sum of the quadratic
terms, with both sides zero when gᵢ vanishes. -/
lemma square : μ*(2*D.volume S i-D.g S i) ≤
    ∑ j ∈ S, ∑ k ∈ S, D.quad S i j k := by
  have e : (∑ j ∈ S, ∑ k ∈ S, D.quad S i j k) =
      μ*(D.volume S i*D.volume S i)/D.g S i := by
    simp only [quad,volume,← sum_div,← mul_sum,← sum_mul]
  rw [e]
  rcases (D.gn S i).eq_or_lt with h | h
  · have ez : D.volume S i = 0 := by
      apply sum_eq_zero
      intro j _
      have ha : D.area S i j = 0 := by linarith [D.ag S i j,D.an S i j]
      have hw := D.w2 S i j
      rw [ha,zero_mul] at hw
      simp [part,sq_eq_zero_iff.mp hw]
    simp [← h,ez]
  rw [le_div_iff₀ h]
  unfold μ
  linarith only [sq_nonneg (D.volume S i-D.g S i)]

/-- Summing the incident terms gives the fair pivot’s credit of half the sᵢ holes at i. -/
lemma sum_incident (hi : i ∈ S) :
    (∑ j ∈ S, ∑ k ∈ S, D.incident i j k) = D.count S i / 2 := by
  rw [sum_comm]
  unfold incident count
  rw [sum_div]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [sum_ite_eq_of_mem S i _ hi]
  split <;> simp

/-- Rotating an ordered triple preserves the full sum, so each of the three pivot positions
contributes the same total. -/
lemma sum_rot (p : V → V → V → ℚ) :
    (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, p j k i) = ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, p i j k := by
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_comm

/-- Summing the nonpositive triple bounds and undoing both the pivot rotations and the two
orders of the opposite pair gives a nonpositive sum of individual entries. -/
lemma entries :
    (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, D.entry S i j k) ≤ 0 := by
  have h : (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, D.total S i j k) ≤ 0 :=
    sum_nonpos fun i _ ↦ sum_nonpos fun j _ ↦ sum_nonpos fun k _ ↦ D.total_nonpos S i j k
  simp only [total,sum_add_distrib] at h
  rw [sum_rot S (D.row S),sum_rot S (fun i j k ↦ D.row S j k i),sum_rot S (D.row S)] at h
  have he (i : V) : (∑ j ∈ S, ∑ k ∈ S, D.row S i j k) =
      2*(∑ j ∈ S, ∑ k ∈ S, D.entry S i j k) := by
    simp only [row,sum_add_distrib,two_mul]
    congr 1
    exact sum_comm
  simp only [he,← mul_sum] at h
  linarith only [h]
