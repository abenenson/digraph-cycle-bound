module

public import DigraphCycleBound.BetaRecursion
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Rat.BigOperators

@[expose] public section

/-! Peng and Wu prove the pivot sum (31) in their proof of the uniform feedback bound.
Appendix F.1 derives finite unit cut and feedback bounds at c₀ from it.
Theorem 10 also gives both bounds directly. Read PengWuSum.lean next for the
proof of the sum in Appendix F.2. -/

open Finset
open scoped Classical
noncomputable section
namespace CycleBound.Graph.PengWu

/-- Appendix F.1 uses μ₀, the excess of the backward arc multiplier over one, to set the target
in (31). -/
def mu : ℝ := (Real.sqrt 22-4)/2
/-- The multiplier λ₀ = 1 + μ₀ prices each backward arc in the three-block score of Appendix
F.1. -/
def lam : ℝ := 1+mu
/-- The comparison slope c₀ = (2 + √22)/9 is the coefficient on holes in the uniform feedback
bound of Appendix F.1. -/
def slope : ℝ := (2+Real.sqrt 22)/9

/-- Multiplying the score by c₀ cancels λ₀ on the backward arc count. -/
lemma inverse : slope*lam = 1 := by
  unfold slope lam mu
  linarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 22)]

/-- The comparison slope is positive, so scaling a cost bound by it preserves the inequality. -/
lemma positive : 0 < slope := by
  unfold slope
  positivity

/-- The main slope 173/246 lies below c₀, so the uniform bound in Theorem 1 suffices for each
child. -/
lemma slope_gt : 173/246 < slope := by
  have e : 9/2 < Real.sqrt 22 := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 9/2+Real.sqrt 22 by positivity)
    linarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 22)]
  unfold slope
  linarith only [e]

/-- At fixed counts, the factors 1 − 4/n and u − 3γ/n determine how the feedback coefficient and
the cut allowance change between 173/246 and c₀. -/
lemma differences (n u g : ℝ) :
    (slope-(4*slope-2)/n)-(173/246-(4*(173/246)-2)/n) =
      (slope-173/246)*(1-4/n) ∧
    (slope*u-(3*slope-2)*g/n)-(173/246*u-(3*(173/246)-2)*g/n) =
      (slope-173/246)*(u-3*g/n) := by
  constructor <;> simp only [div_eq_mul_inv] <;> ring

/-- The feedback coefficients agree at n = 4, while for u = γ = 1 the cut allowances agree at n
= 3 and c₀ allows less at n = 2. -/
lemma crossovers :
    slope-(4*slope-2)/4 = 173/246-(4*(173/246)-2)/4 ∧
    slope-(3*slope-2)/3 = 173/246-(3*(173/246)-2)/3 ∧
    slope-(3*slope-2)/2 < 173/246-(3*(173/246)-2)/2 := by
  refine ⟨by ring,by ring,?_⟩
  linarith only [slope_gt]

/-- Rescaling a score bound by c₀ gives the backward arc allowance for a separate pivot at r = 0
and for a fair merge at r = 1/2. -/
lemma convert_cost (x y r g : ℝ) (h : lam*x-y ≤ -(2*(1-mu-r))*g) :
    x ≤ slope*y-((4-2*r)*slope-2)*g := by
  have a := inverse
  unfold lam at a
  have e := mul_le_mul_of_nonneg_left h positive.le
  rw [mul_sub,← mul_assoc,inverse,one_mul] at e
  linarith only [e,congrArg (fun v : ℝ ↦ v*g) a]

variable {V : Type*} (D : Graph V) (S : Finset V)

/-- Distributions on actual outer blocks. The support can vary with the pivot. -/
structure Law where
  outcomes : V → Finset (Finset V × Finset V)
  weight : V → Finset V × Finset V → ℝ
  valid : ∀ i ∈ S, ∀ o ∈ outcomes i, D.Flanks S i o.1 o.2
  nn : ∀ i ∈ S, ∀ o ∈ outcomes i, 0 ≤ weight i o
  total : ∀ i ∈ S, (∑ o ∈ outcomes i, weight i o) = 1

/-- The score λ₀Bᵢ − Uᵢ in (31) charges arcs from T to L and credits every hole across the three
blocks, including all sᵢ holes at the pivot. -/
def score (i : V) (L T : Finset V) : ℝ :=
  lam*(D.edges T L : ℝ)-((D.missing T L : ℝ)+(D.count S i : ℝ))

/-- Equation (31) asks for a family of finite laws, one per pivot, whose expected scores sum to
at most −(1 − μ₀) times the total incident hole count. -/
def Summed : Prop :=
  ∃ P : Law D S, (∑ i ∈ S, ∑ o ∈ P.outcomes i, P.weight i o * score D S i o.1 o.2)
    ≤ -(1-mu)*(∑ i ∈ S, (D.count S i : ℝ))

/-- The feedback deduction in Appendix F.1 assumes β(A) ≤ c₀γ(A) on every proper subset A of S. -/
def Uniform : Prop :=
  ∀ A ⊂ S, (D.beta A : ℝ) ≤ slope*(D.gamma A : ℝ)

/-- Each hole contributes at both ends, so the sum of the pivot counts sᵢ is twice γ. -/
lemma incidents : (∑ i ∈ S, (D.count S i : ℝ)) = 2*(D.gamma S : ℝ) := by
  have h : D.gamma S = (∑ i ∈ S, D.count S i)/2 := rfl
  rw [h]
  push_cast
  ring

/-- Adding r per incident hole before averaging gives a pivot and outer blocks that meet the
resulting mean bound for either use of (31). -/
lemma select (n : 2 ≤ S.card) (h : Summed D S) (r : ℝ) :
    ∃ i ∈ S, ∃ L T, D.Flanks S i L T ∧
      score D S i L T+r*(D.count S i : ℝ) ≤
        -(2*(1-mu-r))*((D.gamma S : ℝ)/S.card) := by
  obtain ⟨P,hs⟩ := h
  have hn : 0 < (S.card : ℝ) := by exact_mod_cast (show 0 < S.card by omega)
  let z := -(2*(1-mu-r))*((D.gamma S : ℝ)/S.card)
  by_contra! bad
  have row (i : V) (hi : i ∈ S) :
      z-r*(D.count S i : ℝ) < ∑ o ∈ P.outcomes i, P.weight i o * score D S i o.1 o.2 := by
    have gt (o) (ho : o ∈ P.outcomes i) :
        z-r*(D.count S i : ℝ) < score D S i o.1 o.2 := by
      unfold z
      linarith only [bad i hi o.1 o.2 (P.valid i hi o ho)]
    have p : 0 < ∑ o ∈ P.outcomes i, P.weight i o := by rw [P.total i hi]; norm_num
    obtain ⟨o,ho,hp⟩ := (sum_pos_iff_of_nonneg (P.nn i hi)).mp p
    have e : (∑ u ∈ P.outcomes i, P.weight i u * (z-r*(D.count S i : ℝ))) <
        ∑ u ∈ P.outcomes i, P.weight i u * score D S i u.1 u.2 :=
      sum_lt_sum (fun u hu ↦ mul_le_mul_of_nonneg_left (gt u hu).le (P.nn i hi u hu))
        ⟨o,ho,mul_lt_mul_of_pos_left (gt o ho) hp⟩
    rw [← sum_mul,P.total i hi,one_mul] at e
    exact e
  have e := (sum_lt_sum_of_nonempty (card_pos.mp (show 0 < S.card by omega)) row).trans_le hs
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,incidents] at e
  have ez : (S.card : ℝ)*z = -(2*(1-mu-r))*(D.gamma S : ℝ) := by
    unfold z
    rw [mul_left_comm,mul_div_cancel₀ _ hn.ne']
  linarith only [e,ez]

/-- After the pivot joins a side, the cut cost λ₀e − u credits only the holes that still cross. -/
def cost (L T : Finset V) : ℝ := lam*(D.edges T L : ℝ)-(D.missing T L : ℝ)

/-- The fair average at fixed outer blocks is the three-block score plus sᵢ/2. -/
lemma merge {i : V} (hi : i ∈ S) {L T : Finset V} (hf : D.Flanks S i L T) :
    (cost D (insert i L) T + cost D L (insert i T))/2 =
      score D S i L T+1/2*(D.count S i : ℝ) := by
  obtain ⟨hd,hu,hl,hr⟩ := hf
  have ne : i ∉ L ∪ T := by simp [hu]
  rw [mem_union,not_or] at ne
  have el : D.edges T (insert i L) = D.edges T L := by
    refine sum_congr rfl fun j hj ↦ ?_
    rw [sum_insert ne.1,ite_eq_right (hr j hj),zero_add]
  have er : D.edges (insert i T) L = D.edges T L := by
    rw [edges,sum_insert ne.2,sum_eq_zero (fun j hj ↦ ite_eq_right (hl j hj)),zero_add]
    rfl
  have inc : D.count S i = D.count L i + D.count T i := by
    unfold count
    rw [← sum_union hd,hu]
    simpa using (sum_erase_add S (fun j ↦ if D.gap i j then (1:ℚ) else 0) hi).symm
  have ml : D.missing T (insert i L) = D.count T i+D.missing T L := by
    rw [D.missing_comm T (insert i L),D.missing_comm T L]
    simp only [missing,count,sum_insert ne.1]
  have mr : D.missing (insert i T) L = D.count L i+D.missing T L := by
    simp only [missing,count,sum_insert ne.2]
  unfold cost score
  rw [el,er,ml,mr,inc]
  push_cast
  ring

/-- If the mean cost of the two merges meets a negative bound, one merge meets it and has two
nonempty sides. -/
lemma choose_side {i : V} (hi : i ∈ S) {L T : Finset V} (hf : D.Flanks S i L T)
    {z : ℝ} (hz : z < 0) (h : score D S i L T+1/2*(D.count S i : ℝ) ≤ z) :
    ∃ A B, Proper S A B ∧ cost D A B ≤ z := by
  have ne : i ∉ L ∪ T := by simp [hf.2.1]
  rw [mem_union,not_or] at ne
  by_cases a : cost D (insert i L) T ≤ z
  · refine ⟨insert i L,T,⟨insert_nonempty _ _,?_,?_,?_⟩,a⟩
    · apply nonempty_iff_ne_empty.mpr
      intro e
      have b := a.trans_lt hz
      simp [e,cost,edges,missing] at b
    · exact disjoint_insert_left.mpr ⟨ne.2,hf.1⟩
    rw [insert_union,hf.2.1,insert_erase hi]
  have b : cost D L (insert i T) ≤ z := by
    linarith only [merge D S hi hf,h,lt_of_not_ge a]
  refine ⟨L,insert i T,⟨?_,insert_nonempty _ _,?_,?_⟩,b⟩
  · apply nonempty_iff_ne_empty.mpr
    intro e
    have q := b.trans_lt hz
    simp [e,cost,edges,missing] at q
  · exact disjoint_insert_right.mpr ⟨ne.1,hf.1⟩
  rw [union_comm,insert_union,union_comm T,hf.2.1,insert_erase hi]

/-- For n ≥ 2, a fair merge in (31) gives the proper cut of Appendix F.1 with a saving of (3c₀ −
2)γ/n from c₀u. -/
theorem binary (n : 2 ≤ S.card) (h : Summed D S) :
    ∃ L T, Proper S L T ∧ (D.edges T L : ℝ) ≤
      slope*(D.missing T L : ℝ)-(3*slope-2)*(D.gamma S : ℝ)/S.card := by
  by_cases hg : 0 < D.gamma S
  · have hn : 0 < (S.card : ℝ) := by exact_mod_cast (show 0 < S.card by omega)
    have hp : 0 < (D.gamma S : ℝ) := by exact_mod_cast hg
    have e : Real.sqrt 22 < 5 := by
      apply lt_of_mul_lt_mul_left _ (show 0 ≤ 5+Real.sqrt 22 by positivity)
      linarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 22)]
    have hm : 0 < 2*(1-mu-1/2) := by unfold mu; linarith only [e]
    have hz := mul_neg_of_neg_of_pos (neg_neg_of_pos hm) (div_pos hp hn)
    obtain ⟨i,hi,L,T,hf,hs⟩ := select D S n h (1/2)
    obtain ⟨A,B,p,b⟩ := choose_side D S hi hf hz hs
    refine ⟨A,B,p,?_⟩
    rw [mul_div_assoc]
    linarith only [convert_cost (D.edges B A) (D.missing B A) (1/2)
      ((D.gamma S : ℝ)/S.card) b]
  have e : D.gamma S = 0 :=
    le_antisymm (le_of_not_gt hg) (div_nonneg (D.missing_nn S S) (by norm_num))
  obtain ⟨L,T,p,he,hu⟩ := D.cut_zero S n e
  exact ⟨L,T,p,by simp [he,hu,e]⟩

/-- A minimum deletion admits a rank with no extra losses. Count strict
predecessors in the surviving graph and normalize into the unit interval. -/
lemma rank_of_minimum :
    ∃ p : V → ℚ, (∀ x, UnitFrac (p x)) ∧ D.losses p S S ≤ (D.beta S : ℚ) := by
  obtain ⟨p,hp,e⟩ := D.beta_rank S
  exact ⟨p,hp,e.le⟩

/-- Placing the pivot between the two child orders leaves only Bᵢ backward arcs across blocks
and at most c₀(γ − Uᵢ) deletions inside them. -/
lemma child_cost {i : V} (hi : i ∈ S) {L T : Finset V} (hf : D.Flanks S i L T)
    (u : Uniform D S) :
    (D.beta S : ℝ) ≤ slope*((D.gamma S : ℝ)-
      ((D.missing T L : ℝ)+(D.count S i : ℝ)))+(D.edges T L : ℝ) := by
  have strict (A : Finset V) (h : A ⊆ L ∪ T) : A ⊂ S := by
    rw [hf.2.1] at h
    exact ⟨Subset.trans h (erase_subset _ _),fun e ↦ (mem_erase.mp (h (e hi))).1 rfl⟩
  obtain ⟨p,hp,a⟩ := rank_of_minimum D L
  obtain ⟨q,hq,b⟩ := rank_of_minimum D T
  obtain ⟨r,hr⟩ := D.flank_losses S i hi L T hf p q hp hq
  have hb : D.beta S ≤ (D.back S r).card := Nat.sInf_le ⟨_,D.is_feedback S r,rfl⟩
  have e : (D.beta S : ℚ) ≤ D.losses r S S := by
    rw [D.loss_card]
    exact_mod_cast hb
  have hq' : (D.beta S : ℚ) ≤ (D.beta L : ℚ)+(D.beta T : ℚ)+D.edges T L := by
    linarith only [e,hr,a,b]
  have hR := (Rat.cast_le (K := ℝ)).mpr hq'
  push_cast at hR
  have hg := D.gamma_erase S i hi
  rw [← hf.2.1,D.gamma_split L T hf.1] at hg
  have g : (D.gamma S : ℝ) = (D.gamma L : ℝ)+(D.gamma T : ℝ)+
      (D.missing T L : ℝ)+(D.count S i : ℝ) := by exact_mod_cast hg
  rw [g]
  linarith only [hR,u L (strict L subset_union_left),u T (strict T subset_union_right)]

/-- For n ≥ 2, combining (31) with the uniform bound on proper subsets saves (4c₀ − 2)γ/n from
c₀γ in the feedback bound of Appendix F.1. -/
theorem feedback (n : 2 ≤ S.card) (h : Summed D S) (u : Uniform D S) :
    (D.beta S : ℝ) ≤ (slope-(4*slope-2)/(S.card : ℝ))*(D.gamma S : ℝ) := by
  obtain ⟨i,hi,L,T,hf,e⟩ := select D S n h 0
  rw [zero_mul,add_zero] at e
  have b := convert_cost (D.edges T L) ((D.missing T L : ℝ)+(D.count S i : ℝ))
    0 ((D.gamma S : ℝ)/S.card) e
  rw [sub_mul,div_mul_eq_mul_div,mul_div_assoc]
  linarith only [child_cost D S hi hf u,b]

/-- The comparison slope meets the upper endpoint condition of Theorem 10. -/
lemma slope_le_one : slope ≤ 1 := by
  have h : Real.sqrt 22 < 5 := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 5+Real.sqrt 22 by positivity)
    linarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 22)]
  unfold slope
  linarith only [h]

/-- Theorem 1 gives the required feedback bound at c₀ on every proper subset of S. -/
theorem uniform : Uniform D S := by
  intro A _
  have u := (Rat.cast_le (K := ℝ)).mpr (D.primary_unit_feedback A).1
  push_cast at u
  have hg : 0 ≤ D.gamma A := div_nonneg (D.missing_nn A A) (by norm_num)
  have g : 0 ≤ (D.gamma A : ℝ) := by exact_mod_cast hg
  linarith only [u,mul_le_mul_of_nonneg_right slope_gt.le g]

/-- For n ≥ 2, equation (31) alone suffices for the finite feedback bound of Appendix F.1
because Theorem 1 supplies the child estimates. -/
theorem feedback_of_summed (n : 2 ≤ S.card) (h : Summed D S) :
    (D.beta S : ℝ) ≤ (slope-(4*slope-2)/(S.card : ℝ))*(D.gamma S : ℝ) :=
  feedback D S n h (uniform D S)

/-- For n ≥ 2, Theorem 10 at c₀ gives a proper cut saving (3c₀ − 2)γ/n from c₀u without assuming
(31). -/
theorem binary_unconditional (n : 2 ≤ S.card) :
    ∃ L T, Proper S L T ∧ (D.edges T L : ℝ) ≤
      slope*(D.missing T L : ℝ)-(3*slope-2)*(D.gamma S : ℝ)/S.card :=
  D.unit_cut_at S n slope slope_gt.le slope_le_one

/-- For n ≥ 2, Theorem 10 at c₀ bounds β by c₀γ less (4c₀ − 2)γ/n without assuming (31). -/
theorem feedback_unconditional (n : 2 ≤ S.card) :
    (D.beta S : ℝ) ≤ (slope-(4*slope-2)/(S.card : ℝ))*(D.gamma S : ℝ) :=
  D.feedback_rate_at S n slope slope_gt.le slope_le_one

end CycleBound.Graph.PengWu
