module

public import DigraphCycleBound.Headline

@[expose] public section

/-! Appendix B.1 proves F(1) ≤ 0 for Theorem 10 by grouping the three pivots of each ordered
triple and pairing paths with opposite directions. Read DigraphCycleBound/Proof/SharedSlope.lean
next for cuts or DigraphCycleBound/Interpolation.lean for feedback. -/

open Finset CycleBound.Internal
open scoped Classical
noncomputable section
namespace CycleBound.Graph.Interpolation

variable {V : Type*} (D : Graph V) (S : Finset V) (z : V → ℝ)
variable (p : V → V → ℝ) (r : V → V → V → ℝ)

/-- At pivot i, p i j is the right probability Pᵢⱼ on holes and r i j k is the right-left
probability χᵢ for distinct j, k. The product rule is required when either vertex is forced or
is the independently placed pivot. Diagonal values of r have zero cost. -/
structure Marginals : Prop where
  self : ∀ i, p i i = 1/2
  rev : ∀ i j, p j i = 1-p i j
  out : ∀ i j, D.edge i j → p i j = 1
  low : ∀ i j k, 0 ≤ r i j k
  high : ∀ i j k, r i j k ≤ p i j
  fixed : ∀ i j k, (¬D.gap i j ∨ ¬D.gap i k) → r i j k = p i j*(1-p i k)

/-- Before weighting by zⱼzₖ, the ordered pair (j, k) contributes its right-left probability at
pivot i times the charge a for j → k, −1 for a hole or zero otherwise. Here a is the multiplier
λ in equation (14). -/
def score (a : ℝ) (i j k : V) :=
  ((if D.edge j k then a else 0) - (if D.gap j k then (1:ℝ) else 0))*r i j k

/-- For k → i → j with nonadjacent ends, the two endpoint pivots each pay Pⱼₖ and the middle
pivot earns one hole credit at slope one, leaving 2Pⱼₖ − 1. All other triples contribute zero
here. -/
def excess (i j k : V) :=
  if D.gap j k ∧ D.edge k i ∧ D.edge i j then 2*p j k-1 else 0

/-- The residual removes the pivot’s incident hole credit and sets aside the open path
contribution for pairing in Appendix B.1. -/
def residual (i j k : V) :=
  score D r 1 i j k + D.incidentEntry i j k ℝ - excess D p i j k

/-- This sum takes each vertex of an ordered triple as pivot in turn and preserves the cyclic
order of the other two. -/
def cyclic (f : V → V → V → ℝ) (i j k : V) := f i j k + f j k i + f k i j

/-- Rotating the triple leaves the sum unchanged, so each repeated vertex or arc can be moved
into the position used by its case proof. -/
lemma rotate (f : V → V → V → ℝ) (i j k : V) :
    cyclic f j k i = cyclic f i j k := by unfold cyclic; ring

section
variable {D p r} (h : Marginals D p r)
include h

/-- An in-neighbor of the pivot has right probability zero, fixing its side in the triple
calculation. -/
lemma Marginals.incoming {i j : V} (e : D.edge i j) : p j i = 0 := by
  rw [h.rev,h.out i j e,sub_self]

/-- When a vertex repeats, the incident hole correction cancels any contribution to the cyclic
sum from placing the pivot. -/
lemma diagonal (i k : V) : cyclic (residual D p r) i i k = 0 := by
  have a := h.fixed i i k (Or.inl (D.self i))
  have b := h.fixed i k i (Or.inr (D.self i))
  by_cases g : D.gap i k
  · simp [cyclic,residual,score,excess,incidentEntry,g,D.flip g,g.1,g.1.symm,
      g.2.1,g.2.2,a,b,h.self]
    ring
  have g' : ¬D.gap k i := fun e ↦ g (D.flip e)
  by_cases e : D.edge i k
  · simp [cyclic,residual,score,excess,incidentEntry,g,g',e,D.asymm e,a,h.out i k e]
  by_cases f : D.edge k i
  · simp [cyclic,residual,score,excess,incidentEntry,g,g',e,f,b,h.incoming f]
  simp [cyclic,residual,score,excess,incidentEntry,g,g',e,f]

/-- Along i → j → k the cyclic residual vanishes because the open path cost is set aside if the
ends form a hole and the cost is zero if the forward shortcut exists. -/
lemma path {i j k : V} (e : D.edge i j) (f : D.edge j k) :
    cyclic (residual D p r) i j k = 0 := by
  have a := h.fixed i j k (Or.inl (D.ng e))
  have b := h.fixed j k i (Or.inl (D.ng f))
  have c := h.fixed k i j (Or.inr (D.gn' f))
  have ij : i ≠ j := by rintro rfl; exact D.loop _ e
  have jk : j ≠ k := by rintro rfl; exact D.loop _ f
  have ki : k ≠ i := by rintro rfl; exact D.asymm f e
  have ban := D.triangle e f
  by_cases g : D.gap k i
  · simp [cyclic,residual,score,incidentEntry,excess,ij,jk,ki,e,f,ban,g,D.ng e,D.ng f,
      a,b,c,h.out i j e,h.out j k f,h.incoming e,h.incoming f,h.rev i k]
    ring
  have d : D.edge i k := by by_contra no; exact g ⟨ki,ban,no⟩
  simp [cyclic,residual,score,incidentEntry,excess,ij,jk,ki,e,f,ban,g,D.ng e,D.ng f,
    a,c,h.out i k d,h.incoming d]

/-- If j → k is the only arc in the cyclic direction on three distinct vertices, a hole credit
covers its charge or the forced placement prevents the charge. -/
lemma single {i j k : V} (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (e : D.edge j k) (a : ¬D.edge i j) (b : ¬D.edge k i) :
    cyclic (residual D p r) i j k ≤ 0 := by
  simp only [cyclic,residual,score,incidentEntry,excess,ij,jk,ki,e,a,b,D.ng e,
    ite_false,ite_true,false_and,and_false,add_zero,sub_zero,one_mul]
  by_cases g : D.gap k i
  · have eq := h.fixed j k i (Or.inl (D.ng e))
    rw [h.out j k e,h.rev i j] at eq
    rw [ite_eq_left g]
    split_ifs <;> linarith only [eq,h.high i j k,h.low k i j]
  have d : D.edge i k := by by_contra no; exact g ⟨ki,b,no⟩
  have eq := h.fixed i j k (Or.inr (D.ng d))
  rw [h.out i k d] at eq
  rw [ite_eq_right g]
  split_ifs <;> linarith only [eq,h.low k i j]

/-- After setting aside the open path terms, the three pivot positions of every ordered triple
have nonpositive total residual. -/
lemma local_nonpos (i j k : V) : cyclic (residual D p r) i j k ≤ 0 := by
  by_cases ij : i = j
  · subst j; exact (diagonal h i k).le
  by_cases jk : j = k
  · subst k; rw [← rotate]; exact (diagonal h j i).le
  by_cases ki : k = i
  · subst k; rw [rotate _ i i j]; exact (diagonal h i j).le
  by_cases a : D.edge i j
  · by_cases b : D.edge j k
    · exact (path h a b).le
    rw [rotate _ k i j]
    by_cases c : D.edge k i
    · exact (path h c a).le
    exact single h ki ij jk a c b
  by_cases b : D.edge j k
  · by_cases c : D.edge k i
    · rw [← rotate]; exact (path h b c).le
    exact single h ij jk ki b a c
  by_cases c : D.edge k i
  · rw [← rotate]; exact single h jk ki ij c b a
  simp only [cyclic,residual,score,incidentEntry,excess,ij,jk,ki,a,b,c,
    ite_false,and_false,add_zero,sub_zero]
  split_ifs <;> linarith only [h.low i j k,h.low j k i,h.low k i j]

end

/-- Pairing open paths in opposite directions across a hole leaves −b(m − ℓ)²/(m + ℓ) before
weighting the ends, where m and ℓ are the two middle masses. This is nonpositive for b ≥ 0 and
zero when both masses vanish. -/
lemma paths_nonpos (hz : ∀ i ∈ S, 0 ≤ z i) (b : ℝ) (hb : 0 ≤ b)
    (bias : ∀ i j, D.gap i j → 2*p i j-1 = b*D.pathBias S z i j) :
    cube S z (excess D p) ≤ 0 := by
  let f := fun i j ↦ ∑ k ∈ S, z k*excess D p k i j
  have row (i j) : f i j = if D.gap i j then D.middleMass S z j i*(2*p i j-1) else 0 := by
    by_cases g : D.gap i j <;> simp [f,excess,g,middleMass,paths,sum_filter,sum_mul,mul_ite]
  have pair (i j) : f i j + f j i ≤ 0 := by
    by_cases g : D.gap i j
    · rw [row,row,ite_eq_left g,ite_eq_left (D.flip g),bias _ _ g,bias _ _ (D.flip g),
        D.pathBias_rev S z i j]
      have nn := div_nonneg
        (mul_nonneg hb (sq_nonneg (D.middleMass S z i j-D.middleMass S z j i)))
        (add_nonneg (D.middle_nn S z i j hz) (D.middle_nn S z j i hz))
      unfold pathBias Internal.bias
      simp only [div_eq_mul_inv] at nn ⊢
      linarith only [nn]
    simp [row,g,show ¬D.gap j i from fun e ↦ g (D.flip e)]
  have u : plane S z f + plane S z (fun i j ↦ f j i) ≤ 0 := by
    simp only [plane,← sum_add_distrib,← mul_add]
    exact sum_nonpos fun i hi ↦ sum_nonpos fun j hj ↦
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hz i hi) (hz j hj)) (pair i j)
  rw [plane_flip S z f] at u
  rw [← cube_rot S z (excess D p),← cube_rot S z (fun i j k ↦ excess D p j k i),cube_plane]
  change plane S z f ≤ 0
  linarith only [u]

/-- In the proof of Theorem 10 in Appendix B.1, the marginal conditions and 2Pᵢⱼ − 1 = b xᵢⱼ on
holes with b ≥ 0 give F(1) ≤ 0 for the weighted sum of expected outer costs. Here pathBias is
xᵢⱼ from equation (9) and bias is the hypothesis relating it to Pᵢⱼ. -/
theorem endpoint (hz : ∀ i ∈ S, 0 ≤ z i) (h : Marginals D p r)
    (b : ℝ) (hb : 0 ≤ b)
    (bias : ∀ i j, D.gap i j → 2*p i j-1 = b*D.pathBias S z i j) :
    (∑ i ∈ S, z i * D.outerMean S z i (score D r 1)) ≤ 0 := by
  let f := residual D p r
  have u := cube_nonpos S z (cyclic f) hz (fun i _ j _ k _ ↦ local_nonpos h i j k)
  unfold cyclic at u
  rw [cube_add,cube_add,cube_rot S z f,cube_rot S z (fun i j k ↦ f j k i),
    cube_rot S z f] at u
  have v : cube S z f ≤ 0 := by linarith only [u]
  unfold f residual at v
  rw [cube_sub,cube_add] at v
  rw [D.mean_total]
  linarith only [v,paths_nonpos D S z p hz b hb bias]

/-- The right probability at pivot i is one for out-neighbors, zero for in-neighbors and one
half for the pivot and its nonneighbors, giving the b = 0 law of Appendix B.1. -/
def fair (i j : V) : ℝ := if D.edge i j then 1 else if D.edge j i then 0 else 1/2

/-- Each right probability lies in the unit interval, so products of right and left
probabilities obey the bounds needed for Marginals. -/
lemma fair_ok (i j : V) : Internal.UnitFrac (fair D i j) := by
  unfold fair
  split_ifs <;> constructor <;> norm_num

/-- Independent fair choices at unforced vertices give the right and right-left probabilities
required by the endpoint argument. -/
lemma fair_marginals :
    Marginals D (fair D) (fun i j k ↦ fair D i j*(1-fair D i k)) where
  self i := by simp [fair]
  rev i j := by
    by_cases e : D.edge i j
    · simp [fair,e,D.asymm e]
    by_cases f : D.edge j i <;> norm_num [fair,e,f]
  out i j e := by simp [fair,e]
  low i j k := mul_nonneg (fair_ok D i j).lo (sub_nonneg.mpr (fair_ok D i k).hi)
  high i j k := mul_le_of_le_one_right (fair_ok D i j).lo
    (sub_le_self _ (fair_ok D i k).lo)
  fixed _ _ _ _ := rfl

/-- Setting b = 0 gives F(1) ≤ 0 for the independent fair choices used at the feedback endpoint
of Theorem 10. -/
theorem fair_mean (hz : ∀ i ∈ S, 0 ≤ z i) :
    (∑ i ∈ S, z i * D.outerMean S z i
      (score D (fun i j k ↦ fair D i j*(1-fair D i k)) 1)) ≤ 0 := by
  apply endpoint D S z _ _ hz (fair_marginals D) 0 le_rfl
  intro i j g
  norm_num [fair,g.2.1,g.2.2]

end CycleBound.Graph.Interpolation
