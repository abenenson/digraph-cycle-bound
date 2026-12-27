module

public import DigraphCycleBound.Proof.FlankMass

@[expose] public section

/-! This file proves the cross-block bounds behind Figure 2 and Lemma 7 in Section 5.2 by
measuring the rows and columns that opposite double hits occupy. Read FlankConcentration.lean
next for the resulting bound on the double-hit probabilities. -/

open Finset
open scoped Classical
noncomputable section
namespace CycleBound.Graph
open CycleBound.Internal

variable {V K : Type*} [Field K]
variable (D : Graph V) (S : Finset V) (z : V → K) (i j k : V)

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- When two opposite blocks fit on disjoint rows and columns, the product of their areas is
also the product of the two cross areas, so the latter sum to at least 2t whenever t² is at most
that product. -/
lemma cross_blocks {p q r s m n t : K} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hm : p+s ≤ m) (hn : q+r ≤ n)
    (ht : t^2 ≤ (p*q)*(r*s)) : p*q+r*s+2*t ≤ n*m := by
  have h := mul_le_mul hn hm (add_nonneg hp hs) ((add_nonneg hq hr).trans hn)
  have he : 2*t ≤ q*s+r*p := by
    apply le_of_sq_le_sq _ (add_nonneg (mul_nonneg hq hs) (mul_nonneg hr hp))
    linarith only [ht,sq_nonneg (q*s-r*p)]
  linarith only [h,he]

variable (hz : ∀ x ∈ S, 0 ≤ z x)
include hz

/-- Asymmetry separates the rows and columns for Ξᵢ and the reversed Ξⱼ, leaving room in ℛᵢⱼ for
both cross blocks of Figure 2. -/
lemma flank_blocks {t : K} (ht : t^2 ≤ D.flankMass S z i j k * D.flankMass S z j i k) :
    D.flankMass S z i j k + D.flankMass S z j i k + 2*t ≤
      D.middleMass S z i j * D.middleMass S z j i := by
  rw [D.flankMass_product,D.flankMass_product] at ht ⊢
  apply cross_blocks (D.path_subset_mass S z j i hz inter_subset_left).1
    (D.path_subset_mass S z i j hz inter_subset_left).1
    (D.path_subset_mass S z i j hz inter_subset_left).1
    (D.path_subset_mass S z j i hz inter_subset_left).1 _ _ ht
  · have hd : Disjoint (D.paths S j i ∩ D.paths S k i)
        (D.paths S j i ∩ D.paths S j k) := by
      apply disjoint_left.mpr
      intro x hx hy
      exact D.asymm (mem_filter.mp (mem_inter.mp hx).2).2.1
        (mem_filter.mp (mem_inter.mp hy).2).2.2
    rw [← sum_union hd]
    exact (D.path_subset_mass S z j i hz (union_subset inter_subset_left inter_subset_left)).2
  · have hd : Disjoint (D.paths S i j ∩ D.paths S i k)
        (D.paths S i j ∩ D.paths S k j) := by
      apply disjoint_left.mpr
      intro x hx hy
      exact D.asymm (mem_filter.mp (mem_inter.mp hx).2).2.2
        (mem_filter.mp (mem_inter.mp hy).2).2.1
    rw [← sum_union hd]
    exact (D.path_subset_mass S z i j hz (union_subset inter_subset_left inter_subset_left)).2

/-- Combining the bounds for ℛᵢⱼ and ℛᵢₖ and counting their intersection once shows that gᵢ
covers ΞΣ and both cross-area allowances 2s and 2t in Lemma 7. -/
lemma flank_space {s t : K}
    (hs : s^2 ≤ D.flankMass S z i j k * D.flankMass S z j k i)
    (ht : t^2 ≤ D.flankMass S z i j k * D.flankMass S z k i j) :
    D.flankMass S z i j k + D.flankMass S z j k i + D.flankMass S z k i j +
      2*s + 2*t ≤ D.sampleMass S z i := by
  have h1 := D.flank_blocks S z i j k hz (t := s)
    (by rw [D.flankMass_swap S z j k i]; exact hs)
  have h2 := D.flank_blocks S z i k j hz (t := t)
    (by rw [D.flankMass_swap S z i j k]; exact ht)
  rw [D.flankMass_swap S z j k i] at h1
  rw [D.flankMass_swap S z i j k] at h2
  linarith only [h1,h2,D.flankMass_union S z i j k hz]

/-- Multiplying the lower bound on gᵢ by Jᵢ and using gᵢJᵢ = Ξᵢ bounds the double-hit
probability without dividing by a possibly zero sample mass. -/
lemma flank_rate_space {s t : K}
    (hs : s^2 ≤ D.flankMass S z i j k * D.flankMass S z j k i)
    (ht : t^2 ≤ D.flankMass S z i j k * D.flankMass S z k i j) :
    D.flankJoint S z i j k *
      (D.flankMass S z i j k + D.flankMass S z j k i + D.flankMass S z k i j +
        2*s + 2*t) ≤ D.flankMass S z i j k := by
  exact (mul_le_mul_of_nonneg_left (D.flank_space S z i j k hz hs ht)
    (D.flankJoint_law S z i j k hz).both).trans_eq (D.flankMass_eq S z i j k hz)
