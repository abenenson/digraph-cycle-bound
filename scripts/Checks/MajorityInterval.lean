module

import DigraphCycleBound
import DigraphCycleBound.OneArcSharpness
import DigraphCycleBound.MajorityInterval
import Mathlib.Analysis.Real.Sqrt

/-! # Clients of the majority interval, both ends, small orders and failed variants -/

open Finset CycleBound CycleBound.Graph CycleBound.Internal CycleBound.Internal.Majority
open scoped Classical
noncomputable section
namespace IntervalChecks

variable {V : Type*} (D : Graph V) (S : Finset V)

/-- The bound tested below, for a slope and a coefficient on the total hole count. -/
def Saves (t c : ℝ) := ∃ L T, Proper S L T ∧
  (D.edges T L : ℝ) ≤ t*(D.missing T L : ℝ)-c*(D.gamma S : ℝ)/S.card

theorem primary (n : 2 ≤ S.card) (t : ℝ) (lo : 173/246 ≤ t) (hi : t ≤ 1) :
    ∃ L T, Proper S L T ∧ (D.edges T L : ℝ) ≤
      t*(D.missing T L : ℝ)-((1423*t-839)/365)*(D.gamma S : ℝ)/S.card :=
  D.primary_majority_cut_at S n t lo hi

theorem comparison (n : 2 ≤ S.card) (t : ℝ) (lo : 83/118 ≤ t) (hi : t ≤ 1) :
    ∃ L T, Proper S L T ∧ (D.edges T L : ℝ) ≤
      t*(D.missing T L : ℝ)-((97*t-57)/25)*(D.gamma S : ℝ)/S.card :=
  D.comparison_majority_cut_at S n t lo hi

theorem primary_one (n : 2 ≤ S.card) (t : ℝ) (lo : 173/246 ≤ t) (hi : t ≤ 1) :
    ∃ L T, Proper S L T ∧ (D.edges T L : ℝ) ≤
      t*(D.missing T L : ℝ)-((137*t-64)/73)*(D.gamma S : ℝ)/S.card :=
  D.primary_majority_cut_at_unit S n t lo hi

theorem comparison_one (n : 2 ≤ S.card) (t : ℝ) (lo : 83/118 ≤ t) (hi : t ≤ 1) :
    ∃ L T, Proper S L T ∧ (D.edges T L : ℝ) ≤
      t*(D.missing T L : ℝ)-((13*t-6)/7)*(D.gamma S : ℝ)/S.card :=
  D.comparison_majority_cut_at_unit S n t lo hi

/-- Both closed left ends return the original integer inequalities. -/
theorem left_ends (n : 2 ≤ S.card) :
    (∃ L T, Proper S L T ∧ 246*(S.card : ℚ)*D.edges T L + 109*D.gamma S ≤
      173*(S.card : ℚ)*D.missing T L) ∧
    ∃ L T, Proper S L T ∧ 118*(S.card : ℚ)*D.edges T L + 53*D.gamma S ≤
      83*(S.card : ℚ)*D.missing T L := by
  have hn : 0 < (S.card : ℝ) := by exact_mod_cast (show 0 < S.card by omega)
  constructor
  · obtain ⟨L,T,pr,h⟩ := D.primary_majority_cut_at S n (173/246) le_rfl (by norm_num)
    refine ⟨L,T,pr,?_⟩
    have u := mul_le_mul_of_nonneg_left h hn.le
    rw [mul_sub,mul_div_cancel₀ _ hn.ne'] at u
    rw [← Rat.cast_le (K := ℝ)]
    push_cast
    linarith only [u]
  obtain ⟨L,T,pr,h⟩ := D.comparison_majority_cut_at S n (83/118) le_rfl (by norm_num)
  refine ⟨L,T,pr,?_⟩
  have u := mul_le_mul_of_nonneg_left h hn.le
  rw [mul_sub,mul_div_cancel₀ _ hn.ne'] at u
  rw [← Rat.cast_le (K := ℝ)]
  push_cast
  linarith only [u]

/-- All four lines can be evaluated at the closed right end. -/
theorem right_ends (n : 2 ≤ S.card) :
    Saves D S 1 ((1423*1-839)/365) ∧ Saves D S 1 ((97*1-57)/25) ∧
      Saves D S 1 ((137*1-64)/73) ∧ Saves D S 1 ((13*1-6)/7) :=
  ⟨D.primary_majority_cut_at S n 1 (by norm_num) le_rfl,
    D.comparison_majority_cut_at S n 1 (by norm_num) le_rfl,
    D.primary_majority_cut_at_unit S n 1 (by norm_num) le_rfl,
    D.comparison_majority_cut_at_unit S n 1 (by norm_num) le_rfl⟩

theorem right_value (n : 2 ≤ S.card) : Saves D S 1 (8/5) ∧ Saves D S 1 1 := by
  obtain ⟨a,_,_,b⟩ := right_ends D S n
  norm_num at a b
  exact ⟨a,b⟩

/-- An irrational slope, where no single rational experiment applies. -/
theorem irrational (n : 2 ≤ S.card) :
    Saves D S ((2+√22)/9) ((97*((2+√22)/9)-57)/25) := by
  have sq := Real.sq_sqrt (show (0:ℝ) ≤ 22 by norm_num)
  have nn := Real.sqrt_nonneg 22
  exact D.comparison_majority_cut_at S n _ (by nlinarith only [sq,nn]) (by nlinarith only [sq,nn])

/-- For Mathlib digraphs the conversion supplies the same statement. -/
theorem digraph (G : Digraph V) (asym : ∀ {x y}, G.Adj x y → ¬G.Adj y x)
    (noTri : ∀ {x y z}, G.Adj x y → G.Adj y z → ¬G.Adj z x) (n : 2 ≤ S.card) (t : ℝ)
    (lo : 173/246 ≤ t) (hi : t ≤ 1) :
    Saves (ofDigraph G asym noTri) S t ((1423*t-839)/365) :=
  (ofDigraph G asym noTri).primary_majority_cut_at S n t lo hi

/-- One pair of parts serves the whole weighted sum of the two costs. -/
theorem joint (π : Plan) (n : 2 ≤ S.card) (ρ : ℚ) (hρ : 0 ≤ ρ) :
    ∃ L T, Proper S L T ∧ (π.scale.lam ℚ+ρ)*(S.card : ℚ)*D.edges T L +
      (π.target+8/5*ρ)*D.gamma S ≤ (1+ρ)*(S.card : ℚ)*D.missing T L :=
  Placement.joint_cut π D S n ρ hρ

/-- The starting row and the endpoint row average the same experiment. -/
theorem rows (π : Plan) :
    (∑ i ∈ S, Placement.row D S π i) ≤ -π.target*D.gamma S ∧
    (∑ i ∈ S, Placement.unitRow π D S i) ≤ -(8/5)*D.gamma S :=
  ⟨Placement.aggregate D S π,Placement.unit_aggregate π D S⟩

/-- Values at the ends, the order of the lines and the distance to the four-cycle limit. -/
theorem lines (t : ℝ) :
    (1423*(173/246)-839)/365 = (109/246 : ℝ) ∧ (97*(83/118)-57)/25 = (53/118 : ℝ) ∧
    (137*(173/246)-64)/73 = (109/246 : ℝ) ∧ (13*(83/118)-6)/7 = (53/118 : ℝ) ∧
    (97*t-57)/25-(1423*t-839)/365 = 34*(1-t)/1825 ∧
    (1423*t-839)/365-(3*t-2) = (328*t-109)/365 ∧ (97*t-57)/25-(3*t-2) = (22*t-7)/25 ∧
    4*t-2-(1423*t-839)/365 = (37*t+109)/365 ∧ 4*t-2-(97*t-57)/25 = (3*t+7)/25 := by
  refine ⟨by norm_num,by norm_num,by norm_num,by norm_num,?_,?_,?_,?_,?_⟩ <;> ring

/-- At two free vertices the rounded allowance is attained exactly. -/
theorem tie : Placement.halfUp 0 = 0 ∧ Placement.halfUp 1 = 1 ∧ Placement.halfUp 2 = 1 ∧
    (147/200)/Placement.halfUp 2-(1-133/200) = 2/(5*((2 : ℚ)-1)) := by
  norm_num [Placement.halfUp]

/-- Each part of a proper cut has a vertex, so neither trivial coloring occurs. -/
lemma parts {S L T : Finset V} (pr : Proper S L T) :
    (∃ x ∈ S, x ∈ T) ∧ ∃ x ∈ S, x ∉ T := by
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩,d,h⟩ := pr
  exact ⟨⟨y,h.subset (mem_union_right L hy),hy⟩,
    x,h.subset (mem_union_left T hx),disjoint_left.mp d hx⟩

def blank : Graph ℕ where
  edge _ _ := False
  asymm := by simp
  triangle := by simp

/-- Two isolated vertices have just one crossing hole, for either order of the parts. -/
theorem pair_limit (t c : ℝ) : Saves blank {0,1} t c ↔ c ≤ 2*t := by
  have g : blank.gamma {0,1} = 1 := by
    norm_num [gamma,missing,gap,blank,sum_insert,-sum_boole]
  have count (L T : Finset ℕ) (pr : Proper {0,1} L T) :
      blank.edges T L = 0 ∧ blank.missing T L = 1 := by
    obtain ⟨a,b⟩ := parts pr
    rw [edges,missing,OneArc.crossing_sum _ L T pr,OneArc.crossing_sum _ L T pr]
    norm_num at a b
    norm_num [sum_insert,blank,gap,-sum_boole]
    by_cases h₀ : 0 ∈ T <;> by_cases h₁ : 1 ∈ T <;> simp_all
  constructor
  · rintro ⟨L,T,pr,h⟩
    rw [(count L T pr).1,(count L T pr).2,g] at h
    norm_num at h
    linarith only [h]
  intro h
  have pr : Proper ({0,1} : Finset ℕ) {0} {1} := ⟨by simp,by simp,by simp,by ext; simp⟩
  refine ⟨{0},{1},pr,?_⟩
  rw [(count _ _ pr).1,(count _ _ pr).2,g]
  norm_num
  linarith only [h]

/-- Every proper cut of the directed four-cycle has a backward arc and at most two holes. -/
lemma cycle_cut (L T : Finset ℕ) (pr : Proper FourCycle.vertices L T) :
    1 ≤ FourCycle.four.edges T L ∧ FourCycle.four.missing T L ≤ 2 := by
  obtain ⟨a,b⟩ := parts pr
  rw [edges,missing,OneArc.crossing_sum _ L T pr,OneArc.crossing_sum _ L T pr]
  norm_num [FourCycle.vertices] at a b
  have a' : ¬(0 ∉ T ∧ 1 ∉ T ∧ 2 ∉ T ∧ 3 ∉ T) := by tauto
  have b' : ¬(0 ∈ T ∧ 1 ∈ T ∧ 2 ∈ T ∧ 3 ∈ T) := by tauto
  norm_num [FourCycle.vertices,sum_insert,FourCycle.four,FourCycle.E,gap,-sum_boole]
  by_cases h₀ : 0 ∈ T <;> by_cases h₁ : 1 ∈ T <;>
    by_cases h₂ : 2 ∈ T <;> by_cases h₃ : 3 ∈ T <;>
    first
      | exact (a' ⟨h₀,h₁,h₂,h₃⟩).elim
      | exact (b' ⟨h₀,h₁,h₂,h₃⟩).elim
      | norm_num [h₀,h₁,h₂,h₃]

/-- At order four the largest coefficient is exactly `4t-2`, so it is two at slope one. -/
theorem cycle_limit (t c : ℝ) (ht : 0 ≤ t) :
    Saves FourCycle.four FourCycle.vertices t c ↔ c ≤ 4*t-2 := by
  unfold Saves
  rw [FourCycle.size,FourCycle.holes]
  constructor
  · rintro ⟨L,T,pr,h⟩
    have e : (1:ℝ) ≤ FourCycle.four.edges T L := by exact_mod_cast (cycle_cut L T pr).1
    have u : (FourCycle.four.missing T L : ℝ) ≤ 2 := by exact_mod_cast (cycle_cut L T pr).2
    norm_num at h
    linarith only [h,e,mul_le_mul_of_nonneg_left u ht]
  intro h
  refine ⟨{0,1},{2,3},⟨by simp,by simp,by simp,by ext; simp [FourCycle.vertices,or_assoc]⟩,?_⟩
  have e : FourCycle.four.edges {2,3} {0,1} = 1 := by
    norm_num [edges,sum_insert,FourCycle.four,FourCycle.E,-sum_boole]
  have u : FourCycle.four.missing {2,3} {0,1} = 2 := by
    norm_num [missing,sum_insert,FourCycle.four,gap,FourCycle.E,-sum_boole]
  rw [e,u]
  norm_num
  linarith only [h]

/-- Raising the right coefficient above two fails at order two and at order four. -/
theorem larger_fails (c : ℝ) (h : 2 < c) :
    ¬Saves blank {0,1} 1 c ∧ ¬Saves FourCycle.four FourCycle.vertices 1 c := by
  rw [pair_limit,cycle_limit _ _ zero_le_one]
  constructor <;> linarith only [h]

/-- The upper limit on the slope cannot be dropped from either line. -/
theorem beyond_one :
    ¬Saves blank {0,1} (5/4) ((1423*(5/4)-839)/365) ∧
      ¬Saves blank {0,1} (5/4) ((97*(5/4)-57)/25) := by
  rw [pair_limit,pair_limit]
  norm_num

/-- Orders zero and one have no proper cut, whatever the coefficient. -/
theorem small_fails (t c : ℝ) : ¬Saves blank ∅ t c ∧ ¬Saves blank {0} t c := by
  constructor
  · rintro ⟨L,T,pr,_⟩
    simpa using (parts pr).1
  rintro ⟨L,T,pr,_⟩
  have h := parts pr
  simp at h

def arrow : Graph ℕ where
  edge i j := i = 0 ∧ j = 1
  asymm := by rintro _ _ ⟨rfl,rfl⟩; simp
  triangle := by rintro _ _ _ ⟨rfl,rfl⟩; simp

/-- The first part precedes the second. Exchanging the parts of a valid cut can fail. -/
theorem orientation (t c : ℝ) :
    (arrow.edges {1} {0} : ℝ) ≤
      t*(arrow.missing {1} {0} : ℝ)-c*(arrow.gamma {0,1} : ℝ)/({0,1} : Finset ℕ).card ∧
    ¬(arrow.edges {0} {1} : ℝ) ≤
      t*(arrow.missing {0} {1} : ℝ)-c*(arrow.gamma {0,1} : ℝ)/({0,1} : Finset ℕ).card := by
  norm_num [edges,missing,gamma,gap,arrow,sum_insert,-sum_boole]

end IntervalChecks
