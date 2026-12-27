module

public import DigraphCycleBound.Proof.PathLedger

@[expose] public section

/-! This file defines the shared draw of Section 3.2 and proves the single and double hit
formulas. For the paths of Section 3.1, mid is the unit version of middleEntry, m counts the
path middles weighed by middleMass, and g counts the paths with missing ends weighed by
sampleMass. Read FlankMass.lean next for the mass of an intersection of hit rectangles. -/

open Finset
open scoped Classical
noncomputable section
namespace CycleBound.Graph
open CycleBound.Internal

variable {V K : Type*} [Field K]
variable (D : Graph V) (S : Finset V) (z : V → K) (τ : Scale) (i j k : V)

/-- This weighted version of the uniform mean avg gives each pair in 𝒢ᵢ weight proportional to
the product of its endpoint masses and evaluates f at the dummy pair (i,i) when gᵢ is zero. -/
def flankMean (f : V × V → K) :=
  if D.sampleMass S z i = 0 then f (i,i)
  else (∑ e ∈ D.holes S i, z e.1*z e.2*f e) / D.sampleMass S z i

/-- The indicator of the rectangle ℛᵢⱼ records whether the sampled path through i has a reverse
path through j as in Section 3.1. -/
def flankHit (F : Type*) [Field F] (e : V × V) : F := if e ∈ D.rect S i j then 1 else 0

/-- The double-hit probability Jᵢ in Section 3.2 measures how often the same draw hits the
rectangles for j and k, and is zero for the dummy draw. -/
def flankJoint :=
  (∑ e ∈ D.rect S i j ∩ D.rect S i k, z e.1*z e.2) / D.sampleMass S z i

/-- Interchanging the two tested vertices leaves the double-hit probability unchanged because
both tests use the same draw. -/
lemma flankJoint_swap : D.flankJoint S z i k j = D.flankJoint S z i j k := by
  unfold flankJoint
  rw [inter_comm]

/-- A constant has the same mean even on a dummy draw, so constants such as zero and one can be
compared directly with hit indicators under the mean. -/
lemma flankMean_const (c : K) : D.flankMean S z i (fun _ ↦ c) = c := by
  unfold flankMean
  split
  · rfl
  next h =>
    rw [← sum_mul,div_eq_iff h,mul_comm c]
    rfl

/-- Averaging a sum term by term lets the joint law compare the two hit indicators with one plus
their product. -/
lemma flankMean_add (f g : V × V → K) :
    D.flankMean S z i (fun e ↦ f e + g e) = D.flankMean S z i f + D.flankMean S z i g := by
  unfold flankMean
  split <;> simp [mul_add,sum_add_distrib,add_div]

/-- The mean of a cost less a credit can be computed by averaging the cost and credit separately
over the shared draw. -/
lemma flankMean_sub (f g : V × V → K) :
    D.flankMean S z i (fun e ↦ f e - g e) = D.flankMean S z i f - D.flankMean S z i g := by
  unfold flankMean
  split <;> simp [mul_sub,sum_sub_distrib,sub_div]

/-- A coefficient independent of the sampled pair can be taken outside the mean. -/
lemma flankMean_scale (f : V × V → K) (c : K) :
    D.flankMean S z i (fun e ↦ c*f e) = c*D.flankMean S z i f := by
  unfold flankMean
  split
  · rfl
  rw [← mul_div_assoc,mul_sum]
  exact congrArg (· / D.sampleMass S z i) (sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _)

/-- A total over the vertices of S can be averaged one vertex at a time even though all vertices
use the same sample. -/
lemma flankMean_sum (f : V × V → V → K) :
    D.flankMean S z i (fun e ↦ ∑ x ∈ S, f e x) = ∑ x ∈ S, D.flankMean S z i (fun e ↦ f e x) := by
  unfold flankMean
  split
  · rfl
  · simp only [mul_sum]
    rw [sum_comm,sum_div]

/-- An event inside 𝒢ᵢ has mean indicator equal to its share of the product mass because the
dummy belongs to no such event. -/
lemma flankMean_event (A : Finset (V × V)) (ha : A ⊆ D.holes S i) :
    D.flankMean S z i (fun e ↦ if e ∈ A then 1 else 0) =
      (∑ e ∈ A, z e.1*z e.2) / D.sampleMass S z i := by
  unfold flankMean
  split
  next h =>
    have hn : (i,i) ∉ A := fun e ↦ D.self i (mem_filter.mp (ha e)).2.1
    simp [hn,h]
  have hf : (D.holes S i).filter (· ∈ A) = A := by
    ext x
    simp only [mem_filter,and_iff_right_iff_imp]
    exact fun h ↦ ha h
  simp only [mul_ite,mul_one,mul_zero,← sum_filter,hf]

/-- Averaging one hit indicator gives the rate rᵢⱼ in (9) because the rectangle has mass equal
to the product of the two opposite path masses. -/
lemma flankMean_hit :
    D.flankMean S z i (D.flankHit S i j K) = D.hitRate S z i j := by
  unfold flankHit
  rw [D.flankMean_event S z i _ (D.rect_sub S i j),hitRate]
  rw [mul_comm (D.middleMass S z i j)]
  simp only [rect,middleMass,sum_product,sum_mul,mul_sum]
  rw [sum_comm]

/-- The mean of the product of two hit indicators is Jᵢ because a simultaneous hit places the
shared pair in the intersection of the two rectangles. -/
lemma flankMean_joint :
    D.flankMean S z i (fun e ↦ D.flankHit S i j K e * D.flankHit S i k K e) =
      D.flankJoint S z i j k := by
  have h := D.flankMean_event S z i (D.rect S i j ∩ D.rect S i k)
    (Subset.trans inter_subset_left (D.rect_sub S i j))
  refine Eq.trans (congrArg (D.flankMean S z i) ?_) h
  funext e
  by_cases hj : e ∈ D.rect S i j <;> simp [flankHit,hj]

variable [LinearOrder K] [IsStrictOrderedRing K] (hz : ∀ x ∈ S, 0 ≤ z x)
include hz

/-- With nonnegative vertex masses, averaging preserves the pointwise comparisons of hit
indicators used to prove the joint law. -/
lemma flankMean_mono (f g : V × V → K) (h : ∀ e, f e ≤ g e) :
    D.flankMean S z i f ≤ D.flankMean S z i g := by
  unfold flankMean
  split
  · exact h _
  apply div_le_div_of_nonneg_right _ (D.sample_nn S z i hz)
  apply sum_le_sum
  intro e he
  obtain ⟨a,b⟩ := mem_product.mp (mem_filter.mp he).1
  exact mul_le_mul_of_nonneg_left (h e) (mul_nonneg (hz _ a) (hz _ b))

/-- With nonnegative vertex masses, a strict lower bound valid for every pair also holds for the
mean, even when the draw is the dummy. -/
lemma flankMean_gt (f : V × V → K) {c : K} (h : ∀ e, c < f e) :
    c < D.flankMean S z i f := by
  unfold flankMean
  split
  · exact h _
  next he =>
    have hp := (D.sample_nn S z i hz).lt_of_ne (Ne.symm he)
    have hn (e : V × V) (hx : e ∈ D.holes S i) : 0 ≤ z e.1*z e.2 := by
      obtain ⟨a,b⟩ := mem_product.mp (mem_filter.mp hx).1
      exact mul_nonneg (hz _ a) (hz _ b)
    obtain ⟨e,hm,pos⟩ := (sum_pos_iff_of_nonneg hn).mp hp
    rw [lt_div_iff₀ hp,mul_comm c,sampleMass,sum_mul]
    exact sum_lt_sum (fun x hx ↦ mul_le_mul_of_nonneg_left (h x).le (hn x hx))
      ⟨e,hm,mul_lt_mul_of_pos_left (h e) pos⟩

/-- For nonnegative masses, the two hit rates and Jᵢ give nonnegative probabilities for all four
combinations of hits and misses in Section 3.2. -/
lemma flankJoint_law :
    Internal.Joint (D.hitRate S z i j) (D.hitRate S z i k) (D.flankJoint S z i j k) := by
  rw [← D.flankMean_hit,← D.flankMean_hit,← D.flankMean_joint]
  have mono := D.flankMean_mono S z i hz
  constructor
  · rw [← D.flankMean_const S z i 0]
    apply mono
    intro e
    unfold flankHit
    split_ifs <;> norm_num
  · apply mono
    intro e
    unfold flankHit
    split_ifs <;> norm_num
  · apply mono
    intro e
    unfold flankHit
    split_ifs <;> norm_num
  · rw [← D.flankMean_const S z i 1,← D.flankMean_add,← D.flankMean_add]
    apply mono
    intro e
    unfold flankHit
    split_ifs <;> norm_num
