module

public import DigraphCycleBound.Proof.SharedSlope
import Mathlib.Data.Rat.BigOperators

@[expose] public section

/-! Appendix B.1, Theorem 10. After fixing t and evaluating the same placement law at λ = 1/t,
this file selects a proper cut for product prices and then specializes to unit masses. The cut
may depend on t. Read DigraphCycleBound/Interpolation.lean next for feedback throughout the
interval. -/

open Finset CycleBound.Internal
open scoped Classical
noncomputable section
namespace CycleBound.Graph

variable {V : Type*} (D : Graph V) (S : Finset V) (z : V → ℝ)

namespace Interpolation

/-- If a pivot’s mean cost at multiplier a = λ is at most c < 0, choosing the sample and sign
and rounding gives a cut meeting c, and the negative cost rules out an empty side. -/
lemma select_cut (hz : ∀ x ∈ S, 0 ≤ z x) (a c : ℝ) (neg : c < 0)
    (i : V) (h : plane S z (score D (cross D S z) a i) ≤ c) :
    ∃ L T, Proper S L T ∧ a*D.prodEdges z T L - D.prodHoles z T L ≤ c := by
  by_contra! bad
  have gt (e : V × V) (s : ℝ) (hs : s = 1 ∨ s = -1) :
      c < cost D S z a (D.flankProb S z .primary i e s) := by
    obtain ⟨L,T,hd,hu,_,_,b⟩ := rounded D S z a (D.flankProb S z .primary i e s)
      (fun x ↦ D.flankProb_ok S z .primary i x hz e s hs)
    apply lt_of_lt_of_le _ b
    rcases eq_empty_or_nonempty L with rfl | hl
    · simpa [prodEdges,prodHoles] using neg
    rcases eq_empty_or_nonempty T with rfl | ht
    · simpa [prodEdges,prodHoles] using neg
    exact bad L T ⟨hl,ht,hd,hu⟩
  rw [← cost_mean] at h
  exact (not_lt.mpr h) (D.flankMean_gt S z i hz _ (fun e ↦ by
    linarith only [gt e 1 (Or.inl rfl),gt e (-1) (Or.inr rfl)]))

/-- When H > 0, averaging over pivots after placing each pivot fairly gives a negative threshold
(λ − 3/2)H/W that some proper cut meets at the chosen multiplier a = λ. -/
lemma positive_cut (hz : ∀ x ∈ S, 0 ≤ z x) (hm : 0 < D.holeMoment S z)
    (a : ℝ) (lo : 1 ≤ a) (hi : a ≤ 246/173) :
    ∃ L T, Proper S L T ∧
      vertexMass S z * (a*D.prodEdges z T L - D.prodHoles z T L) ≤
        (a-3/2)*D.holeMoment S z := by
  obtain ⟨x,hx,_,_,_,hp,_⟩ := (D.moment_pos_iff S z hz).mp hm
  have hw : 0 < vertexMass S z := sum_pos' hz ⟨x,hx,hp⟩
  let c := (a-3/2)*D.holeMoment S z/vertexMass S z
  have neg : c < 0 := div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (by linarith only [hi]) hm) hw
  let f := fun i ↦ plane S z (score D (cross D S z) a i)
  have ex : ∃ i ∈ S, f i ≤ c := by
    by_contra! bad
    have strict : (∑ i ∈ S, z i*c) < ∑ i ∈ S, z i*f i :=
      sum_lt_sum (fun i hi ↦ mul_le_mul_of_nonneg_left (bad i hi).le (hz i hi))
        ⟨x,hx,mul_lt_mul_of_pos_left (bad x hx) hp⟩
    have u := shared_mean D S z a hz lo hi
    rw [cube_rows] at u
    rw [← sum_mul] at strict
    have eq : vertexMass S z*c = (a-3/2)*D.holeMoment S z := mul_div_cancel₀ _ hw.ne'
    exact (not_lt.mpr (u.trans_eq eq.symm)) strict
  obtain ⟨i,_,h⟩ := ex
  obtain ⟨L,T,pr,b⟩ := select_cut D S z hz a c neg i h
  exact ⟨L,T,pr,by rw [mul_comm]; exact (le_div_iff₀ hw).mp b⟩

end Interpolation

/-- For each 173/246 ≤ t ≤ 1 and n ≥ 2, Theorem 10 gives a proper cut with a saving of (3t − 2)H
in the bound on 2W e_z, allowing zero masses throughout. -/
theorem weighted_cut_at (hz : ∀ x ∈ S, 0 ≤ z x) (n : 2 ≤ S.card)
    (t : ℝ) (lo : 173/246 ≤ t) (hi : t ≤ 1) :
    ∃ L T, Proper S L T ∧
      2*vertexMass S z*D.prodEdges z T L + (3*t-2)*D.holeMoment S z ≤
        2*t*vertexMass S z*D.prodHoles z T L := by
  rcases (D.moment_nn S z hz).eq_or_lt with hm | hm
  · obtain ⟨L,T,pr,h⟩ := D.primary_weighted_cut S z hz n
    have hu : 0 ≤ D.prodHoles z T L := by
      have sub : L ∪ T ⊆ S := pr.2.2.2.subset
      exact sum_nonneg fun i hi ↦ sum_nonneg fun j hj ↦ by
        split
        · exact mul_nonneg (hz i (sub (mem_union_right L hi))) (hz j (sub (mem_union_left T hj)))
        exact le_rfl
    have u := mul_le_mul_of_nonneg_right lo (mul_nonneg (sum_nonneg hz) hu)
    rw [← hm] at h ⊢
    refine ⟨L,T,pr,?_⟩
    unfold vertexMass at h ⊢
    linarith only [h,u]
  have ht : 0 < t := by linarith only [lo]
  obtain ⟨L,T,pr,h⟩ := Interpolation.positive_cut D S z hz hm (1/t)
    ((le_div_iff₀ ht).mpr (by linarith only [hi]))
    ((div_le_iff₀ ht).mpr (by linarith only [lo]))
  refine ⟨L,T,pr,?_⟩
  field_simp at h
  linarith only [h]

/-- With unit masses W = n and H = 2γ, Theorem 10 gives a proper cut for n ≥ 2 saving (3t −
2)γ/n below tu at each requested slope 173/246 ≤ t ≤ 1. -/
theorem unit_cut_at (n : 2 ≤ S.card) (t : ℝ) (lo : 173/246 ≤ t) (hi : t ≤ 1) :
    ∃ L T, Proper S L T ∧ (D.edges T L : ℝ) ≤
      t*(D.missing T L : ℝ)-(3*t-2)*(D.gamma S : ℝ)/S.card := by
  obtain ⟨L,T,pr,h⟩ := D.weighted_cut_at S (fun _ ↦ 1) (by simp) n t lo hi
  rw [D.holeMoment_unit,D.weightedGamma_unit] at h
  simp only [vertexMass,sum_const,nsmul_eq_mul,mul_one,prodEdges,prodHoles] at h
  refine ⟨L,T,pr,?_⟩
  have hn : 0 < (S.card : ℝ) := by exact_mod_cast (show 0 < S.card by omega)
  apply le_of_mul_le_mul_left _ hn
  rw [mul_sub,mul_div_cancel₀ _ hn.ne']
  simp only [edges,missing,Rat.cast_sum,apply_ite (Rat.cast : ℚ → ℝ),Rat.cast_zero,Rat.cast_one]
  linarith only [h]

end CycleBound.Graph
