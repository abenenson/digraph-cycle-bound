module

public import DigraphCycleBound.Proof.MajorityRounding
import Mathlib.Data.Rat.BigOperators
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.DenselyOrdered

@[expose] public section

/-! This file proves Proposition 13 in Appendix C.1 for unit masses on at least two vertices.
For each starting slope the same placement law interpolates the saving on γ/n up to 8/5 at slope
one, and the selected proper cut may depend on the slope. Read
scripts/Checks/MajorityInterval.lean next for both plans and an irrational slope. -/

open Finset CycleBound.Internal CycleBound.Internal.Majority
open scoped Classical
noncomputable section
namespace CycleBound.Graph

variable {V : Type*} (D : Graph V) (S : Finset V)

namespace Placement

variable (π : Plan)

/-- The scaled bound at any real slope between the starting slope and one. Rational
slopes come from the joint experiment. The finitely many proper partitions give a
closed set of slopes, which contains both ends. -/
theorem interval_cut (hn : 2 ≤ S.card) (t : ℝ) (lo : 1/(π.scale.lam ℚ : ℝ) ≤ t) (hi : t ≤ 1) :
    ∃ L T, Proper S L T ∧
      (π.scale.mu ℚ : ℝ)*(S.card : ℝ)*(D.edges T L : ℝ) +
        ((1-t)*(π.target : ℝ)+(t*(π.scale.lam ℚ : ℝ)-1)*(8/5))*(D.gamma S : ℝ) ≤
          (π.scale.mu ℚ : ℝ)*t*(S.card : ℝ)*(D.missing T L : ℝ) := by
  let good (x : ℝ) (q : Finset V × Finset V) :=
    (π.scale.mu ℚ : ℝ)*(S.card : ℝ)*(D.edges q.2 q.1 : ℝ) +
      ((1-x)*(π.target : ℝ)+(x*(π.scale.lam ℚ : ℝ)-1)*(8/5))*(D.gamma S : ℝ) ≤
        (π.scale.mu ℚ : ℝ)*x*(S.card : ℝ)*(D.missing q.2 q.1 : ℝ)
  let cuts := (S.powerset ×ˢ S.powerset).filter fun q ↦ Proper S q.1 q.2
  let A : Set ℝ := ⋃ q ∈ cuts, {x | good x q}
  have closed : IsClosed A :=
    isClosed_biUnion_finset fun q _ ↦ isClosed_le (by fun_prop) (by fun_prop)
  have hm := (π.scale.positive (K := ℚ)).1
  have hl : 0 < (π.scale.lam ℚ : ℝ) := by exact_mod_cast (π.scale.positive (K := ℚ)).2.2.1
  have rational (x : ℚ) (a : 1/(π.scale.lam ℚ : ℝ) < x) (b : (x : ℝ) < 1) : (x : ℝ) ∈ A := by
    have a' : 1 < x*π.scale.lam ℚ := by exact_mod_cast (div_lt_iff₀ hl).mp a
    have b' : 0 < 1-x := sub_pos.mpr (by exact_mod_cast b)
    obtain ⟨L,T,pr,h⟩ := joint_cut π D S hn ((x*π.scale.lam ℚ-1)/(1-x))
      (div_nonneg (sub_nonneg.mpr a'.le) b'.le)
    have h' : π.scale.mu ℚ*(S.card : ℚ)*D.edges T L +
        ((1-x)*π.target+(x*π.scale.lam ℚ-1)*(8/5))*D.gamma S ≤
          π.scale.mu ℚ*x*(S.card : ℚ)*D.missing T L := by
      have u := mul_le_mul_of_nonneg_left h b'.le
      have e := div_mul_cancel₀ (x*π.scale.lam ℚ-1) b'.ne'
      unfold Scale.mu
      linear_combination u - (S.card*D.edges T L+8/5*D.gamma S-S.card*D.missing T L)*e
    refine Set.mem_iUnion₂.mpr ⟨(L,T),mem_filter.mpr ⟨mem_product.mpr ⟨?_,?_⟩,pr⟩,?_⟩
    · exact mem_powerset.mpr (pr.2.2.2 ▸ subset_union_left)
    · exact mem_powerset.mpr (pr.2.2.2 ▸ subset_union_right)
    have cast := (Rat.cast_le (K := ℝ)).mpr h'
    push_cast at cast
    exact cast
  have ne : 1/(π.scale.lam ℚ : ℝ) ≠ 1 := by
    have h : (1:ℝ) < (π.scale.lam ℚ : ℝ) := by
      have : 1 < π.scale.lam ℚ := by unfold Scale.mu at hm; linarith only [hm]
      exact_mod_cast this
    exact ((div_lt_one hl).mpr h).ne
  have dense : Set.Ioo (1/(π.scale.lam ℚ : ℝ)) 1 ⊆ A :=
    ((Rat.denseRange_cast (𝕜 := ℝ)).open_subset_closure_inter isOpen_Ioo).trans
      (closure_minimal (by rintro _ ⟨⟨a,b⟩,x,rfl⟩; exact rational x a b) closed)
  have all := closure_minimal dense closed
  rw [closure_Ioo ne] at all
  obtain ⟨⟨L,T⟩,hq,h⟩ := Set.mem_iUnion₂.mp (all ⟨lo,hi⟩)
  exact ⟨L,T,(mem_filter.mp hq).2,h⟩

end Placement

/-- In the first row of Proposition 13, each slope from 173/246 to one admits a proper cut with
at least c(t)γ/n fewer backward arcs than tu, where c(t) rises linearly from 109/246 to 8/5. -/
theorem primary_majority_cut_at (n : 2 ≤ S.card) (t : ℝ) (lo : 173/246 ≤ t) (hi : t ≤ 1) :
    ∃ L T, Proper S L T ∧ (D.edges T L : ℝ) ≤
      t*(D.missing T L : ℝ)-((1423*t-839)/365)*(D.gamma S : ℝ)/S.card := by
  obtain ⟨L,T,pr,h⟩ := Placement.interval_cut D S .primary n t
    (by norm_num [Plan.scale,Scale.lam,Scale.p,Scale.q]; exact lo) hi
  refine ⟨L,T,pr,?_⟩
  have hn : 0 < (S.card : ℝ) := by exact_mod_cast (show 0 < S.card by omega)
  norm_num [Plan.scale,Plan.target,Scale.mu,Scale.lam,Scale.p,Scale.q] at h
  apply le_of_mul_le_mul_left _ hn
  rw [mul_sub,mul_div_cancel₀ _ hn.ne']
  linarith only [h]

/-- In the second row of Proposition 13, each slope from 83/118 to one admits a proper cut with
at least c(t)γ/n fewer backward arcs than tu, where c(t) rises linearly from 53/118 to 8/5. -/
theorem comparison_majority_cut_at (n : 2 ≤ S.card) (t : ℝ) (lo : 83/118 ≤ t) (hi : t ≤ 1) :
    ∃ L T, Proper S L T ∧ (D.edges T L : ℝ) ≤
      t*(D.missing T L : ℝ)-((97*t-57)/25)*(D.gamma S : ℝ)/S.card := by
  obtain ⟨L,T,pr,h⟩ := Placement.interval_cut D S .comparison n t
    (by norm_num [Plan.scale,Scale.lam,Scale.p,Scale.q]; exact lo) hi
  refine ⟨L,T,pr,?_⟩
  have hn : 0 < (S.card : ℝ) := by exact_mod_cast (show 0 < S.card by omega)
  norm_num [Plan.scale,Plan.target,Scale.mu,Scale.lam,Scale.p,Scale.q] at h
  apply le_of_mul_le_mul_left _ hn
  rw [mul_sub,mul_div_cancel₀ _ hn.ne']
  linarith only [h]

/-- A smaller coefficient is weaker because the total hole count is nonnegative. -/
lemma saving_mono {c d x y : ℝ} (cd : c ≤ d)
    (h : x ≤ y-d*(D.gamma S : ℝ)/S.card) : x ≤ y-c*(D.gamma S : ℝ)/S.card := by
  have g : 0 ≤ (D.gamma S : ℝ) := by
    exact_mod_cast div_nonneg (D.missing_nn S S) (by norm_num : (0:ℚ) ≤ 2)
  exact h.trans (sub_le_sub_left
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right cd g) (Nat.cast_nonneg _)) _)

/-- The same proper cut in the first row of Proposition 13 also gives the weaker saving c₁(t)
times γ/n, with c₁(t) rising linearly from 109/246 at slope 173/246 to one at slope one. -/
theorem primary_majority_cut_at_unit (n : 2 ≤ S.card) (t : ℝ) (lo : 173/246 ≤ t) (hi : t ≤ 1) :
    ∃ L T, Proper S L T ∧ (D.edges T L : ℝ) ≤
      t*(D.missing T L : ℝ)-((137*t-64)/73)*(D.gamma S : ℝ)/S.card := by
  obtain ⟨L,T,pr,h⟩ := D.primary_majority_cut_at S n t lo hi
  exact ⟨L,T,pr,D.saving_mono S (by linarith only [lo]) h⟩

/-- The same proper cut in the second row of Proposition 13 also gives the weaker saving c₁(t)
times γ/n, with c₁(t) rising linearly from 53/118 at slope 83/118 to one at slope one. -/
theorem comparison_majority_cut_at_unit (n : 2 ≤ S.card) (t : ℝ) (lo : 83/118 ≤ t) (hi : t ≤ 1) :
    ∃ L T, Proper S L T ∧ (D.edges T L : ℝ) ≤
      t*(D.missing T L : ℝ)-((13*t-6)/7)*(D.gamma S : ℝ)/S.card := by
  obtain ⟨L,T,pr,h⟩ := D.comparison_majority_cut_at S n t lo hi
  exact ⟨L,T,pr,D.saving_mono S (by linarith only [lo]) h⟩

end CycleBound.Graph
