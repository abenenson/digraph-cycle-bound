module

public import DigraphCycleBound.WeightedCube
public import DigraphCycleBound.Proof.WeightedPivot

@[expose] public section

/-! Sections 3.1 and 3.3 count open two-step paths by their middles and by their ends. This file
proves that transferring cost between the two ends preserves the total before squaring and gives
the pivot sums Vᵢ. Read Proof/OuterAccounting.lean next to see how the path terms enter the
averaged cost. -/

open Finset
open scoped Classical
noncomputable section
namespace CycleBound.Graph
open CycleBound.Internal

variable {V K : Type*} [Field K]
variable (D : Graph V) (S : Finset V) (z : V → K) (τ : Scale) (i j k : V)

/-- The mass mᵢⱼ in Section 3.1 sums z over the middle vertices of paths i → v → j in S, while m
counts those vertices at unit mass. -/
def middleMass := ∑ x ∈ D.paths S i j, z x

/-- The sample mass gᵢ in Section 3.1 sums endpoint prices over paths v → i → w with nonadjacent
ends, while g counts those paths at unit mass. -/
def sampleMass := ∑ e ∈ D.holes S i, z e.1*z e.2

/-- The path bias xᵢⱼ in (9) compares the two middle masses by (m − ℓ)/(m + ℓ), with zero for a
zero denominator, while Tuning.bias denotes the fixed coefficient b in P(x) = (1 + bx)/2. -/
def pathBias := Internal.bias (D.middleMass S z i j) (D.middleMass S z j i)

/-- The harmonic mean wᵢⱼ in (9) combines the two directions of a path into a common weight for
its endpoints and vanishes when either middle mass is zero. -/
def harmonic := Internal.weight (D.middleMass S z i j) (D.middleMass S z j i)

/-- The hit rate rᵢⱼ in (9) is the probability that the sample through i admits the reverse path
through j, with the dummy sample always missing when gᵢ is zero. -/
def hitRate := D.middleMass S z i j * D.middleMass S z j i / D.sampleMass S z i

/-- For a hole ij the term fᵢⱼwᵢⱼ in Section 3.3 adjusts the harmonic weight using the
difference of the two hit rates before multiplying by zⱼ. -/
def weightedPart := if D.gap i j then
  D.harmonic S z i j * factor τ (D.hitRate S z i j) (D.hitRate S z j i) else 0

/-- The pivot sum Vᵢ in Section 3.3 weights each transferred term fᵢⱼwᵢⱼ by the mass of the
nonneighbor j before completing the square. -/
def rowVolume := ∑ j ∈ S, z j * D.weightedPart S z τ i j

/-- Restricting mᵢⱼ to ordered holes lets Section 3.3 count each open path by its two ends
before summing with endpoint prices. -/
def pathCharge := if D.gap i j then D.middleMass S z i j else 0

/-- This indicator selects paths j → i → k with nonadjacent ends for the weighted sum gᵢ in
Section 3.1, while mid supplies the same test for unit counts. -/
def middleEntry (K : Type*) [Field K] : K :=
  if D.gap j k ∧ D.edge j i ∧ D.edge i k then 1 else 0

/-- For an open path with ends i, j and middle k, this is the expected cost at pivot i of the
opposite arc before restoring the three masses in Section 3.3. -/
def endpointBill := if D.gap i j then
    (if D.edge i k ∧ D.edge k j then τ.lam K*(1-Internal.P τ (D.pathBias S z i j)) else 0) +
    (if D.edge j k ∧ D.edge k i then τ.lam K*Internal.P τ (D.pathBias S z i j) else 0)
  else 0

/-- Reversing the ends preserves wᵢⱼ by (10), so the two transfer factors can be combined
against the same weight. -/
lemma harmonic_rev : D.harmonic S z j i = D.harmonic S z i j := by
  unfold harmonic Internal.weight
  ring

/-- Summing the open-path indicator through i with endpoint prices recovers the sample mass gᵢ
used in the total over middle pivots. -/
lemma middle_row :
    plane S z (fun j k ↦ D.middleEntry i j k K) = D.sampleMass S z i := by
  simp only [sampleMass,holes,sum_filter,sum_product,plane,middleEntry,mul_ite,mul_zero,mul_one]

/-- Grouping all open paths by their middle vertex gives the total mass that Section 3.3 credits
to the middle pivots. -/
lemma paths_total :
    cube S z (fun i j k ↦ D.middleEntry i j k K) = ∑ i ∈ S, z i * D.sampleMass S z i := by
  rw [cube_rows]
  simp only [D.middle_row]

/-- Counting the same paths by ordered ends instead of middles converts the sum of endpoint
prices times mᵢⱼ over holes into the sum of zᵢgᵢ. -/
lemma charge_total :
    plane S z (D.pathCharge S z) = ∑ i ∈ S, z i * D.sampleMass S z i := by
  have e (i j : V) : D.pathCharge S z i j = ∑ k ∈ S, z k * D.middleEntry k i j K := by
    by_cases h : D.gap i j <;>
      simp [pathCharge,middleMass,paths,sum_filter,middleEntry,h,mul_ite]
  rw [← D.paths_total,← cube_rot S z (fun i j k ↦ D.middleEntry i j k K),
    ← cube_rot S z (fun i j k ↦ D.middleEntry j k i K),cube_plane]
  simp only [plane,e]

/-- Summing over the middle vertex k collects both path directions at endpoint i into the left
side of (15), with middle masses m and ℓ. -/
lemma bill_sum (h : D.gap i j) :
    (∑ k ∈ S, z k * D.endpointBill S z τ i j k) =
    τ.lam K*((1-Internal.P τ (D.pathBias S z i j))*D.middleMass S z i j+
      Internal.P τ (D.pathBias S z i j)*D.middleMass S z j i) := by
  simp only [endpointBill,ite_eq_left h,mul_add,mul_ite,mul_zero,sum_add_distrib,
    middleMass,paths,sum_filter,mul_sum]
  congr 1 <;> refine sum_congr rfl fun x _ ↦ ?_ <;> split <;> ring

/-- Grouping the transferred weights by their first endpoint gives the sum of zᵢVᵢ used in the
total endpoint cost. -/
lemma part_total :
    plane S z (D.weightedPart S z τ) = ∑ i ∈ S, z i * D.rowVolume S z τ i := by
  simp only [plane,rowVolume,mul_sum,mul_assoc]

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- Nonnegative vertex masses make both middle masses nonnegative, as needed for the bias and
harmonic weight identities. -/
lemma middle_nn (hz : ∀ x ∈ S, 0 ≤ z x) : 0 ≤ D.middleMass S z i j :=
  sum_nonneg fun x hx ↦ hz x (mem_filter.mp hx).1

/-- Nonnegative endpoint prices let the hit-rate proof split into the dummy case gᵢ = 0 and
ordinary sampling with gᵢ positive. -/
lemma sample_nn (hz : ∀ x ∈ S, 0 ≤ z x) : 0 ≤ D.sampleMass S z i := by
  apply sum_nonneg
  intro e he
  obtain ⟨a,b⟩ := mem_product.mp (mem_filter.mp he).1
  exact mul_nonneg (hz _ a) (hz _ b)

/-- The rectangle of reverse paths lies inside the sample space at i, so its mass mℓ cannot
exceed gᵢ. -/
lemma middle_product_le (hz : ∀ x ∈ S, 0 ≤ z x) :
    D.middleMass S z i j * D.middleMass S z j i ≤ D.sampleMass S z i := by
  have eq : D.middleMass S z i j * D.middleMass S z j i =
      ∑ e ∈ D.rect S i j, z e.1*z e.2 := by
    rw [mul_comm]
    simp only [rect,middleMass,sum_product,sum_mul,mul_sum]
    rw [sum_comm]
  rw [eq]
  apply sum_le_sum_of_subset_of_nonneg (D.rect_sub S i j)
  intro e he _
  obtain ⟨a,b⟩ := mem_product.mp (mem_filter.mp he).1
  exact mul_nonneg (hz _ a) (hz _ b)

/-- The hit rate lies between zero and one even for a dummy sample, allowing the paired estimate
to use both directions of a hole. -/
lemma hitRate_bounds (hz : ∀ x ∈ S, 0 ≤ z x) :
    Internal.UnitFrac (D.hitRate S z i j) := by
  unfold hitRate
  rcases (D.sample_nn S z i hz).eq_or_lt with e | e
  · rw [← e,div_zero]
    exact ⟨le_rfl,zero_le_one⟩
  exact ⟨div_nonneg (mul_nonneg (D.middle_nn S z i j hz) (D.middle_nn S z j i hz)) e.le,
    (div_le_one e).mpr (D.middle_product_le S z i j hz)⟩

/-- Equation (10) expresses the square of the harmonic weight through the rectangle mass and
path bias, so a rectangle of zero mass contributes no weight. -/
lemma harmonic_sq (hz : ∀ x ∈ S, 0 ≤ z x) :
    D.harmonic S z i j ^ 2 = D.middleMass S z i j * D.middleMass S z j i *
      (1-D.pathBias S z i j ^ 2) :=
  (Internal.path_id .primary (D.middle_nn S z i j hz) (D.middle_nn S z j i hz)).2.1

/-- When gᵢ vanishes every harmonic weight at i vanishes too, justifying the zero quotients when
Section 3.3 completes the square in Vᵢ. -/
lemma volume_at_zero (hz : ∀ x ∈ S, 0 ≤ z x) (e : D.sampleMass S z i = 0) :
    D.rowVolume S z τ i = 0 := by
  refine sum_eq_zero fun j _ ↦ ?_
  have a := (D.middle_product_le S z i j hz).trans_eq e
  have p := le_antisymm a (mul_nonneg (D.middle_nn S z i j hz) (D.middle_nn S z j i hz))
  have b := D.harmonic_sq S z i j hz
  rw [p,zero_mul] at b
  simp [weightedPart,sq_eq_zero_iff.mp b]

/-- Combining (15) at opposite ends of a hole permits transfer between them because their
factors sum to two and their harmonic weights agree. -/
lemma bill_pair (hz : ∀ x ∈ S, 0 ≤ z x) :
    (∑ k ∈ S, z k * D.endpointBill S z τ i j k) +
      (∑ k ∈ S, z k * D.endpointBill S z τ j i k) =
    (1-τ.mu K)*(D.pathCharge S z i j+D.pathCharge S z j i)+
      2*τ.mu K*(D.weightedPart S z τ i j+D.weightedPart S z τ j i) := by
  by_cases h : D.gap i j
  · rw [D.bill_sum S z τ i j h,D.bill_sum S z τ j i (D.flip h)]
    have a := D.middle_nn S z i j hz
    have b := D.middle_nn S z j i hz
    have e := (Internal.path_id τ a b).2.2
    have f := (Internal.path_id τ b a).2.2
    change _ = _ + 2*τ.mu K*D.harmonic S z i j at e
    change _ = _ + 2*τ.mu K*D.harmonic S z j i at f
    simp only [weightedPart,pathCharge,ite_eq_left h,ite_eq_left (D.flip h),pathBias]
    rw [e,f,D.harmonic_rev S z i j]
    unfold factor
    ring
  simp [endpointBill,pathCharge,weightedPart,h,show ¬D.gap j i from fun a ↦ h (D.flip a)]

/-- Summing the paired endpoint costs gives the gᵢ and Vᵢ terms of Section 3.3 before
subtracting the credit for middle pivots. -/
lemma bill_total (hz : ∀ x ∈ S, 0 ≤ z x) :
    cube S z (D.endpointBill S z τ) =
      (1-τ.mu K)*(∑ i ∈ S, z i*D.sampleMass S z i) +
        2*τ.mu K*(∑ i ∈ S, z i*D.rowVolume S z τ i) := by
  let b := fun i j ↦ ∑ k ∈ S, z k * D.endpointBill S z τ i j k
  have h : plane S z b + plane S z (fun i j ↦ b j i) =
      (1-τ.mu K)*(plane S z (D.pathCharge S z)+plane S z (fun i j ↦ D.pathCharge S z j i)) +
      2*τ.mu K*(plane S z (D.weightedPart S z τ)+
        plane S z (fun i j ↦ D.weightedPart S z τ j i)) := by
    simp only [plane,mul_add,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
    exact (by unfold b; linarith only [congrArg (fun x ↦ z i*z j*x) (D.bill_pair S z τ i j hz)])
  rw [plane_flip S z b,plane_flip S z (D.pathCharge S z),
    plane_flip S z (D.weightedPart S z τ),D.charge_total,D.part_total] at h
  rw [cube_plane]
  change plane S z b = _
  linarith only [h]
