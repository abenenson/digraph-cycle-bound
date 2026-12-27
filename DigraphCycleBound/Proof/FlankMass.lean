module

public import DigraphCycleBound.Proof.FlankSample

@[expose] public section

/-! This file measures the intersection of the hit rectangles of Section 3.1 and proves the
bounds on its mass Ξᵢ used in Sections 4.1 and 4.2, including Ξᵢ = gᵢJᵢ at zero sample mass.
Read FlankSpread.lean next for the overlap bound of Lemma 5. -/

open Finset
open scoped Classical
noncomputable section
namespace CycleBound.Graph
open CycleBound.Internal

variable {V K : Type*} [Field K]
variable (D : Graph V) (S : Finset V) (z : V → K) (i j k : V)

/-- The mass Ξᵢ of Section 4.2 sums the product of the endpoint masses over pairs that hit both
j and k at pivot i, before division by the sample mass gᵢ. -/
def flankMass := ∑ e ∈ D.rect S i j ∩ D.rect S i k, z e.1*z e.2

/-- Exchanging the two vertices tested at the same pivot leaves the double-hit mass Ξᵢ
unchanged. -/
lemma flankMass_swap : D.flankMass S z i k j = D.flankMass S z i j k := by
  unfold flankMass
  rw [inter_comm]

/-- The intersection is a rectangle, so its mass is the mass of the rows common to both tests
times the mass of their common columns. -/
lemma flankMass_product :
    D.flankMass S z i j k =
      (∑ x ∈ D.paths S j i ∩ D.paths S k i, z x) *
      (∑ y ∈ D.paths S i j ∩ D.paths S i k, z y) := by
  simp only [flankMass,rect,product_inter_product,sum_product,sum_mul,mul_sum]
  rw [sum_comm]

/-- Zero intersection mass forces the double-hit probability Jᵢ to vanish even when the sample
mass is zero. -/
lemma flankMass_zero (h : D.flankMass S z i j k = 0) : D.flankJoint S z i j k = 0 := by
  change D.flankMass S z i j k / D.sampleMass S z i = 0
  rw [h,zero_div]

/-- The hit rectangle for j at i has mass mᵢⱼmⱼᵢ, the numerator of the hit rate rᵢⱼ in (9). -/
lemma flankArea :
    D.middleMass S z i j * D.middleMass S z j i =
      ∑ e ∈ D.rect S i j, z e.1*z e.2 := by
  rw [mul_comm]
  simp only [rect,middleMass,sum_product,sum_mul,mul_sum]
  rw [sum_comm]

variable [LinearOrder K] [IsStrictOrderedRing K] (hz : ∀ x ∈ S, 0 ≤ z x)
include hz

/-- Bounding the mass of a subset of the middles of two-step paths from i to j between zero and
mᵢⱼ lets us bound the common rows and columns separately. -/
lemma path_subset_mass {A : Finset V} (h : A ⊆ D.paths S i j) :
    0 ≤ ∑ x ∈ A, z x ∧ (∑ x ∈ A, z x) ≤ D.middleMass S z i j :=
  ⟨sum_nonneg fun x hx ↦ hz x (mem_filter.mp (h hx)).1,
    sum_le_sum_of_subset_of_nonneg h fun x hx _ ↦ hz x (mem_filter.mp hx).1⟩

/-- The common row and column masses are nonnegative, giving the lower bound on Ξᵢ needed when
gᵢ vanishes. -/
lemma flankMass_nn : 0 ≤ D.flankMass S z i j k := by
  rw [D.flankMass_product]
  exact mul_nonneg (D.path_subset_mass S z j i hz inter_subset_left).1
    (D.path_subset_mass S z i j hz inter_subset_left).1

/-- The double-hit mass fits inside the hit rectangle for j, so it vanishes when that rectangle
has zero mass. -/
lemma flankMass_le :
    D.flankMass S z i j k ≤ D.middleMass S z i j * D.middleMass S z j i := by
  rw [D.flankArea]
  apply sum_le_sum_of_subset_of_nonneg inter_subset_left
  intro e he _
  obtain ⟨x,y⟩ := mem_product.mp (mem_filter.mp (D.rect_sub S i j he)).1
  exact mul_nonneg (hz _ x) (hz _ y)

/-- Using the rows for k and the columns for j bounds Ξᵢ by mₖᵢmᵢⱼ, one of the two cross
products in Lemma 5. -/
lemma flankMass_cross :
    D.flankMass S z i j k ≤ D.middleMass S z i j * D.middleMass S z k i := by
  rw [D.flankMass_product,mul_comm]
  exact mul_le_mul (D.path_subset_mass S z i j hz inter_subset_left).2
    (D.path_subset_mass S z k i hz inter_subset_right).2
    (D.path_subset_mass S z k i hz inter_subset_right).1 (D.middle_nn S z i j hz)

/-- Multiplying the double-hit probability Jᵢ by the sample mass gᵢ recovers Ξᵢ even when the
sample has zero mass. -/
lemma flankMass_eq :
    D.flankJoint S z i j k * D.sampleMass S z i = D.flankMass S z i j k := by
  by_cases h : D.sampleMass S z i = 0
  · rw [h,mul_zero]
    exact le_antisymm (D.flankMass_nn S z i j k hz)
      ((D.flankMass_le S z i j k hz).trans ((D.middle_product_le S z i j hz).trans_eq h))
  exact div_mul_cancel₀ _ h

/-- Subtracting the overlap Ξᵢ once from the sum of the two rectangle masses gives the mass of
their union, which is at most gᵢ. -/
lemma flankMass_union :
    D.middleMass S z i j * D.middleMass S z j i +
      D.middleMass S z i k * D.middleMass S z k i ≤
      D.sampleMass S z i + D.flankMass S z i j k := by
  rw [D.flankArea,D.flankArea,← sum_union_inter]
  apply add_le_add_left
  apply sum_le_sum_of_subset_of_nonneg
    (union_subset (D.rect_sub S i j) (D.rect_sub S i k))
  intro e he _
  obtain ⟨x,y⟩ := mem_product.mp (mem_filter.mp he).1
  exact mul_nonneg (hz _ x) (hz _ y)
