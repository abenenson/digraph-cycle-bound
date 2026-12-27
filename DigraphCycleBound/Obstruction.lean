module

public import DigraphCycleBound
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

/-! Section 4.3, Proposition 6. Three unit-mass graphs show that without transfer a fixed shared
hit and miss law cannot make every triple residual nonpositive for μ ≥ 35/83. Read Tuning.lean
next for the separate limits on the scalar inequalities in Appendix D. -/

open Finset
open scoped Classical
noncomputable section
namespace CycleBound.Graph.Obstruction

/-- Vertices 0,1,2 are the tested triple, 3 and 4 its common path
endpoints. Order 5 adds an arc, order 7 a square, order 260 only sources. -/
def arc (n x y : ℕ) : Prop :=
  (x = 3 ∧ y = 0) ∨ (x = 0 ∧ y = 4) ∨
  (x = 4 ∧ (y = 1 ∨ y = 2)) ∨ ((x = 1 ∨ x = 2) ∧ y = 3) ∨
  (n = 5 ∧ x = 1 ∧ y = 2) ∨
  (n = 7 ∧ ((x = 5 ∧ y = 1) ∨ (x = 1 ∧ y = 6) ∨ (x = 6 ∧ y = 2) ∨
    (x = 2 ∧ y = 5) ∨ (x = 4 ∧ (y = 5 ∨ y = 6)) ∨ ((x = 5 ∨ x = 6) ∧ y = 3))) ∨
  (n = 260 ∧ 5 ≤ x ∧ x < n ∧ (y = 1 ∨ y = 2))

/-- The graph on natural numbers with arcs given by arc n realizes the three tests of
Proposition 6 on the first 5, 7 or 260 vertices, with 0, 1, 2 playing i, j, k and 3, 4 playing
v, w. -/
def test (n : ℕ) : Graph ℕ where
  edge := arc n
  asymm := by intro x y; unfold arc; omega
  triangle := by intro x y z; unfold arc; omega

/-- For unit masses this records the two path biases x and y (called q here), the hit rates r
and s, the double-hit probability Jᵢ and the factor X in the untransferred charge 2μX of (17). -/
def dataAt (G : Graph ℕ) (S : Finset ℕ) (i j k : ℕ) :=
  (G.q S i j, G.q S i k, G.r S i j, G.r S i k, G.joint S i j k, G.cross S i j k)

/-- At pivot 0 all three tests have balanced paths and the sole sample (3,4) hits both
rectangles, giving the common charge 2μ. -/
theorem at_start (n : ℕ) (hn : 5 ≤ n) :
    dataAt (test n) (range n) 0 1 2 = (0,0,1,1,1,1) := by
  have a : (test n).paths (range n) 0 1 = {4} := by
    ext x
    simp [paths,test,arc]; omega
  have b : (test n).paths (range n) 1 0 = {3} := by
    ext x
    simp [paths,test,arc]; omega
  have c : (test n).paths (range n) 0 2 = {4} := by
    ext x
    simp [paths,test,arc]; omega
  have d : (test n).paths (range n) 2 0 = {3} := by
    ext x
    simp [paths,test,arc]; omega
  have h : (test n).holes (range n) 0 = {(3,4)} := by
    ext ⟨x,y⟩
    simp [holes,gap,test,arc]; omega
  norm_num [dataAt,q,bias,w,weight,m,r,area,g,joint,common,cross,rect,a,b,c,d,h,Finset.inter_self]

/-- In the seven-vertex test at pivot 1, the samples (4,3) and (5,6) hit 0 and 2 respectively,
so exactly one vertex hits and the charge is μ. -/
theorem square_1 :
    dataAt (test 7) (range 7) 1 0 2 = (0,0,1/2,1/2,0,1/2) := by
  have a : (test 7).paths (range 7) 1 0 = {3} := by
    ext x
    simp [paths,test,arc]; omega
  have b : (test 7).paths (range 7) 0 1 = {4} := by
    ext x
    simp [paths,test,arc]; omega
  have c : (test 7).paths (range 7) 1 2 = {6} := by
    ext x
    simp [paths,test,arc]; omega
  have d : (test 7).paths (range 7) 2 1 = {5} := by
    ext x
    simp [paths,test,arc]; omega
  have h : (test 7).holes (range 7) 1 = {(4,3),(5,6)} := by
    ext ⟨x,y⟩
    simp [holes,gap,test,arc]; omega
  norm_num [dataAt,q,bias,w,weight,m,r,area,g,joint,common,cross,rect,a,b,c,d,h]

/-- In the seven-vertex test at pivot 2, the samples (4,3) and (6,5) hit 0 and 1 respectively,
giving the other single-hit term and charge μ. -/
theorem square_2 :
    dataAt (test 7) (range 7) 2 0 1 = (0,0,1/2,1/2,0,1/2) := by
  have a : (test 7).paths (range 7) 2 0 = {3} := by
    ext x
    simp [paths,test,arc]; omega
  have b : (test 7).paths (range 7) 0 2 = {4} := by
    ext x
    simp [paths,test,arc]; omega
  have c : (test 7).paths (range 7) 2 1 = {5} := by
    ext x
    simp [paths,test,arc]; omega
  have d : (test 7).paths (range 7) 1 2 = {6} := by
    ext x
    simp [paths,test,arc]; omega
  have h : (test 7).holes (range 7) 2 = {(4,3),(6,5)} := by
    ext ⟨x,y⟩
    simp [holes,gap,test,arc]; omega
  norm_num [dataAt,q,bias,w,weight,m,r,area,g,joint,common,cross,rect,a,b,c,d,h]

/-- At pivot 1 the 255 added sources leave just one of 256 samples hitting 0 and none hitting 2,
so the path charge vanishes. -/
theorem sources_1 :
    dataAt (test 260) (range 260) 1 0 2 = (0,0,1/256,0,0,0) := by
  have a : (test 260).paths (range 260) 1 0 = {3} := by
    ext x
    simp [paths,test,arc]
  have b : (test 260).paths (range 260) 0 1 = {4} := by
    ext x
    simp [paths,test,arc]; omega
  have c : (test 260).paths (range 260) 1 2 = ∅ := by
    ext x
    simp [paths,test,arc]; omega
  have d : (test 260).paths (range 260) 2 1 = ∅ := by
    ext x
    simp [paths,test,arc]; omega
  have h : (test 260).holes (range 260) 1 =
      (Ico 4 260).image (fun x : ℕ ↦ (x,(3:ℕ))) := by
    ext ⟨x,y⟩
    simp [holes,gap,test,arc]; omega
  have size : (test 260).g (range 260) 1 = 256 := by
    rw [g,h,card_image_of_injective _ (by intro x y e; exact congrArg Prod.fst e),Nat.card_Ico]
    norm_num
  norm_num [dataAt,q,bias,w,weight,m,r,area,joint,common,cross,rect,a,b,c,d,size]

/-- At pivot 2 the 255 added sources leave just one of 256 samples hitting 0 and none hitting 1,
so this pivot also contributes no path charge. -/
theorem sources_2 :
    dataAt (test 260) (range 260) 2 0 1 = (0,0,1/256,0,0,0) := by
  have a : (test 260).paths (range 260) 2 0 = {3} := by
    ext x
    simp [paths,test,arc]
  have b : (test 260).paths (range 260) 0 2 = {4} := by
    ext x
    simp [paths,test,arc]; omega
  have c : (test 260).paths (range 260) 2 1 = ∅ := by
    ext x
    simp [paths,test,arc]; omega
  have d : (test 260).paths (range 260) 1 2 = ∅ := by
    ext x
    simp [paths,test,arc]; omega
  have h : (test 260).holes (range 260) 2 =
      (Ico 4 260).image (fun x : ℕ ↦ (x,(3:ℕ))) := by
    ext ⟨x,y⟩
    simp [holes,gap,test,arc]; omega
  have size : (test 260).g (range 260) 2 = 256 := by
    rw [g,h,card_image_of_injective _ (by intro x y e; exact congrArg Prod.fst e),Nat.card_Ico]
    norm_num
  norm_num [dataAt,q,bias,w,weight,m,r,area,joint,common,cross,rect,a,b,c,d,size]

/-- At zero path bias and without transfer, the moments A, C and D (m₁₁, m₁₀ and m₀₀ in Section
4.3) weight two, one and zero hits to give the one-arc residual (19) or one pivot’s summand in
(20). -/
def residual (μ A C D : ℝ) (oneArc : Bool)
    (row : ℚ × ℚ × ℚ × ℚ × ℚ × ℚ) : ℝ :=
  let (_,_,r,s,j,x) := row
  let cov := (j:ℝ)*A + ((r:ℝ)+s-2*j)*C + (1+(j:ℝ)-r-s)*D
  2*μ*x + if oneArc then (1+μ)*(1-cov)/4-1 else (cov-1)/2

/-- Both path biases in the row vanish, so the test can use the shared hit and miss moments of
Section 4.3. -/
def unbiased (row : ℚ × ℚ × ℚ × ℚ × ℚ × ℚ) := row.1 = 0 ∧ row.2.1 = 0

/-- On the triple 0, 1, 2 with the required zero biases, the test asks for a nonpositive
residual at 0 for the sole arc 1 → 2 in (19), or a nonpositive sum over all three pivots for an
independent triple in (20). -/
def Passes (μ A C D : ℝ) (G : Graph ℕ) (S : Finset ℕ) : Prop :=
  0 ∈ S → 1 ∈ S → 2 ∈ S → G.gap 0 1 → G.gap 0 2 →
  unbiased (dataAt G S 0 1 2) →
    (G.edge 1 2 → residual μ A C D true (dataAt G S 0 1 2) ≤ 0) ∧
    (G.gap 1 2 → unbiased (dataAt G S 1 0 2) → unbiased (dataAt G S 2 0 1) →
      residual μ A C D false (dataAt G S 0 1 2) +
      residual μ A C D false (dataAt G S 1 0 2) +
      residual μ A C D false (dataAt G S 2 0 1) ≤ 0)

variable {μ A C D : ℝ}

/-- The three tests in Proposition 6 force one inequality on the double-hit moment alone, a
second involving the mixed moment and a third involving the double-miss moment as well. -/
theorem constraints
    (p : Passes μ A C D (test 5) (range 5))
    (q : Passes μ A C D (test 7) (range 7))
    (r : Passes μ A C D (test 260) (range 260)) :
    2*μ+(1+μ)*(1-A)/4 ≤ 1 ∧ 4*μ+A/2+C ≤ 3/2 ∧
      2*μ+A/2+(C+255*D)/256 ≤ 3/2 := by
  have base (n : ℕ) (hn : 5 ≤ n) (ok : Passes μ A C D (test n) (range n)) :=
    ok (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) (mem_range.mpr (by omega))
      (by unfold gap; simp only [test,arc]; omega)
      (by unfold gap; simp only [test,arc]; omega)
      (by rw [at_start n hn]; exact ⟨rfl,rfl⟩)
  have a := (base 5 (by decide) p).1 (by norm_num [test,arc])
  have b := (base 7 (by decide) q).2 (by norm_num [gap,test,arc])
    (by rw [square_1]; exact ⟨rfl,rfl⟩) (by rw [square_2]; exact ⟨rfl,rfl⟩)
  have c := (base 260 (by decide) r).2 (by norm_num [gap,test,arc])
    (by rw [sources_1]; exact ⟨rfl,rfl⟩) (by rw [sources_2]; exact ⟨rfl,rfl⟩)
  rw [at_start 5 (by decide)] at a
  rw [at_start 7 (by decide),square_1,square_2] at b
  rw [at_start 260 (by decide),sources_1,sources_2] at c
  norm_num [residual] at a b c
  exact ⟨by linarith only [a],by linarith only [b],by linarith only [c]⟩

/-- For μ ≥ 35/83 the three moment inequalities of Proposition 6 contradict nonnegativity of the
expected square of 5X₁ + 6X₀. -/
theorem incompatible (hm : 35/83 ≤ μ) (hs : 0 ≤ 25*A+60*C+36*D)
    (p : Passes μ A C D (test 5) (range 5))
    (q : Passes μ A C D (test 7) (range 7))
    (r : Passes μ A C D (test 260) (range 260)) : False := by
  obtain ⟨a,b,c⟩ := constraints p q r
  have ha : 33/59 ≤ A := by
    by_contra! e
    have h := mul_pos (show 0 < 1+μ by linarith only [hm]) (sub_pos.mpr e)
    linarith only [h,a,hm]
  linarith only [hs,ha,b,c,hm]

/-- Proposition 6 uses the nonnegative expectation of (5X + 6Y)² and its expansion in moments to
show that each fixed hit and miss law for X and Y (X₁ and X₀ in the paper) fails a test without
transfer when μ ≥ 35/83. -/
theorem no_shared_law {Ω : Type*} (E : (Ω → ℝ) → ℝ) (X Y : Ω → ℝ)
    (pos : 0 ≤ E (fun ω ↦ (5*X ω + 6*Y ω)^2))
    (linear : E (fun ω ↦ 25*X ω^2 + 60*(X ω*Y ω) + 36*Y ω^2) =
      25*E (fun ω ↦ X ω^2) + 60*E (fun ω ↦ X ω*Y ω) + 36*E (fun ω ↦ Y ω^2))
    (hm : 35/83 ≤ μ) :
    ∃ n ∈ ({5,7,260} : Finset ℕ), ¬Passes μ (E fun ω ↦ X ω ^ 2)
      (E fun ω ↦ X ω * Y ω) (E fun ω ↦ Y ω ^ 2) (test n) (range n) := by
  by_contra! ok
  refine incompatible hm ?_ (ok 5 (by simp)) (ok 7 (by simp)) (ok 260 (by simp))
  have e : (fun ω ↦ (5*X ω + 6*Y ω)^2) =
      (fun ω ↦ 25*X ω^2 + 60*(X ω*Y ω) + 36*Y ω^2) := by funext ω; ring
  rw [e,linear] at pos
  exact pos

/-- For any slope 0 < t ≤ 83/118, Proposition 6 rules out passing all three tests without
transfer using a fixed finite hit and miss law with nonnegative masses. -/
theorem finite_law {Ω : Type*} (S : Finset Ω) (p X Y : Ω → ℝ)
    (hp : ∀ ω ∈ S, 0 ≤ p ω) {t : ℝ} (ht : 0 < t) (upper : t ≤ 83/118) :
    ∃ n ∈ ({5,7,260} : Finset ℕ), ¬Passes (1/t-1) (∑ ω ∈ S, p ω * X ω^2)
      (∑ ω ∈ S, p ω * (X ω*Y ω)) (∑ ω ∈ S, p ω * Y ω^2) (test n) (range n) := by
  apply no_shared_law (fun f ↦ ∑ ω ∈ S, p ω*f ω) X Y
  · exact sum_nonneg fun i hi ↦ mul_nonneg (hp i hi) (sq_nonneg _)
  · simp only [mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun _ _ ↦ by ring
  rw [le_sub_iff_add_le,le_div_iff₀ ht]
  linarith only [upper]
