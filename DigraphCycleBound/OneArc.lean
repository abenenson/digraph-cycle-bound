module

public import DigraphCycleBound.Interpolation
import Mathlib.Data.Rat.BigOperators

@[expose] public section

/-! Appendix B.2 proves Proposition 11 by putting the pivot and its in-neighbors on the left and
counting the crossing holes that remain after canceling backward arcs. This gives the saving H +
J for cuts and feedback at slope one and a share of J for feedback throughout the interval. Read
OneArcSharpness.lean next for the four-cycle and five-cycle tests for cuts. -/

open Finset CycleBound.Internal
open scoped Classical
noncomputable section
namespace CycleBound.Graph

variable {V : Type*} (D : Graph V) (S : Finset V) (z : V → ℝ)

/-- Appendix B.2 sums zᵢzⱼzₖ once per triple with exactly one arc to obtain J, using the unique
order of isolated vertex i, tail j and head k. -/
def oneArcMass := cube S z fun i j k ↦
  if D.gap i j ∧ D.gap i k ∧ D.edge j k then 1 else 0

/-- With nonnegative masses each triple contributes a nonnegative amount, so the divided unit
cut bound can drop J. -/
lemma oneArcMass_nonneg (hz : ∀ x ∈ S, 0 ≤ z x) : 0 ≤ D.oneArcMass S z :=
  cube_nonneg S z _ hz fun _ _ _ _ _ _ ↦ by split <;> norm_num

namespace OneArc

/-- The left side Lᵢ* in Appendix B.2 takes x if x is the pivot i or sends an arc to i. -/
def before (i x : V) := x = i ∨ D.edge x i
/-- For a pivot i in S, the first block Lᵢ* consists of i and all its in-neighbors in S. -/
def left (i : V) := S.filter (before D i)
/-- The second block Tᵢ* contains the vertices of S outside Lᵢ*, so every nonneighbor of i in S
lies opposite the pivot. -/
def right (i : V) := S.filter fun x ↦ ¬before D i x

/-- The two blocks cover S without overlap, which lets us join their orders even before checking
that both blocks are nonempty. -/
lemma partition (i : V) :
    Disjoint (left D S i) (right D S i) ∧ left D S i ∪ right D S i = S :=
  ⟨disjoint_filter_filter_not _ _ _,filter_union_filter_not_eq _ _⟩

/-- This indicator selects pairs (j, k) from Tᵢ* to Lᵢ* satisfying R, so choosing the arc or
hole relation counts backward arcs or crossing holes. -/
def crossing (R : V → V → Prop) (i j k : V) : ℝ :=
  if ¬before D i j ∧ before D i k ∧ R j k then 1 else 0

/-- Summing the crossing indicator with pair prices at pivot i gives the price across the two
blocks, yielding eᵢ* for arcs and uᵢ* for holes. -/
lemma row (R : V → V → Prop) (i : V) :
    plane S z (crossing D R i) =
      ∑ j ∈ right D S i, ∑ k ∈ left D S i, if R j k then z j*z k else 0 := by
  simp only [plane,left,right,sum_filter]
  refine sum_congr rfl fun j _ ↦ ?_
  by_cases h : before D i j
  · simp [crossing,h]
  rw [ite_eq_left h]
  refine sum_congr rfl fun k _ ↦ ?_
  by_cases a : before D i k <;> simp [crossing,h,a,mul_ite]

/-- A backward arc is precisely the start of an open path ending at the pivot. -/
lemma backward (i j k : V) : crossing D D.edge i j k =
    if D.gap i j ∧ D.edge j k ∧ D.edge k i then 1 else 0 := by
  apply if_congr _ rfl rfl
  constructor
  · rintro ⟨h,a,b⟩
    rcases a with rfl | a
    · exact (h (Or.inr b)).elim
    exact ⟨⟨fun e ↦ h (Or.inl e.symm),D.triangle b a,fun e ↦ h (Or.inr e)⟩,b,a⟩
  rintro ⟨g,b,a⟩
  exact ⟨fun e ↦ e.elim g.1.symm g.2.2,Or.inr a,b⟩

/-- This indicator picks out the crossing hole whose left endpoint k is the pivot i, so its
triple weight includes the pivot mass twice. -/
def incident (i j k : V) : ℝ := if k = i then (if D.gap i j then 1 else 0) else 0

/-- A crossing hole away from the pivot has an incoming endpoint. The other
endpoint is either outgoing (rotate the path) or isolated (charge one triple). -/
lemma classify (i j k : V) :
    crossing D D.gap i j k = crossing D D.edge j k i +
      (if D.gap j k ∧ D.gap j i ∧ D.edge k i then 1 else 0) + incident D i j k := by
  rw [backward]
  by_cases g : D.gap j k
  · by_cases e : k = i
    · subst k
      simp [crossing,before,incident,g,D.flip g,g.1,g.2.1]
    by_cases a : D.edge k i
    · by_cases b : D.edge i j
      · have ne : j ≠ i := by rintro rfl; exact D.loop _ b
        simp [crossing,before,incident,g,e,a,b,ne,D.asymm b,D.gn' b]
      by_cases c : D.edge j i
      · simp [crossing,before,incident,g,e,a,b,c,D.ng c]
      have ne : j ≠ i := by rintro rfl; exact g.2.2 a
      have d : D.gap j i := ⟨ne,c,b⟩
      simp [crossing,before,incident,g,e,a,b,c,ne,d]
    simp [crossing,before,incident,e,a]
  have h : k = i → ¬D.gap i j := by rintro rfl d; exact g (D.flip d)
  by_cases e : k = i
  · subst k
    simp [crossing,g,incident,h rfl]
  simp [crossing,g,incident,e]

/-- Summing the holes incident to each pivot with the pivot mass as weight gives the hole moment
H in the proof of Proposition 11. -/
lemma incident_total : cube S z (incident D) = D.holeMoment S z := by
  rw [cube_rows,holeMoment]
  refine sum_congr rfl fun i hi ↦ congrArg (z i * ·) ?_
  rw [plane,D.incident_eq]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [sum_eq_single_of_mem i hi]
  · by_cases g : D.gap i j <;> simp [incident,g,mul_comm]
  intro k _ ne
  simp [incident,ne]

/-- The cost eᵢ* − uᵢ* is the price of backward arcs less the price of crossing holes, the
negative of the saving maximized in Appendix B.2. -/
def cost (i : V) :=
  D.prodEdges z (right D S i) (left D S i) - D.prodHoles z (right D S i) (left D S i)

/-- Concatenating the two child orders works even for an empty part. -/
lemma concat (hz : ∀ x ∈ S, 0 ≤ z x) (i : V) :
    D.weightedBeta S z ≤ D.weightedGamma S z + cost D S z i := by
  obtain ⟨hd,hu⟩ := partition D S i
  obtain ⟨p,hp,a⟩ := Interpolation.child D (left D S i) z
    (fun x hx ↦ hz x (mem_filter.mp hx).1)
  obtain ⟨q,hq,b⟩ := Interpolation.child D (right D S i) z
    (fun x hx ↦ hz x (mem_filter.mp hx).1)
  have e := D.prod_concat z _ _ hd p q hp hq
  have g := D.weightedGamma_split z _ _ hd
  rw [hu] at e g
  have u := D.weightedBeta_le S z _ (D.is_feedback S (joinRank (left D S i) p q))
  rw [← D.prodLoss_back,e] at u
  unfold cost
  linarith only [a,b,g,u]

end OneArc
open OneArc

/-- In the proof of Proposition 11, rotating open paths leaves exactly H + J as the sum of the
savings uᵢ* − eᵢ* weighted by pivot mass. -/
theorem slope_one_identity :
    (∑ i ∈ S, z i * OneArc.cost D S z i) + D.holeMoment S z + D.oneArcMass S z = 0 := by
  let f := fun i j k ↦ if D.gap i j ∧ D.gap i k ∧ D.edge j k then (1:ℝ) else 0
  have h : cube S z (crossing D D.gap) =
      cube S z (fun i j k ↦ crossing D D.edge j k i + f j k i + OneArc.incident D i j k) :=
    congrArg (cube S z) (funext fun i ↦ funext fun j ↦ funext fun k ↦ classify D i j k)
  rw [cube_add,cube_add,cube_rot S z (crossing D D.edge),cube_rot S z f,
    incident_total,cube_rows,cube_rows] at h
  simp only [OneArc.row] at h
  change (∑ i ∈ S, z i * OneArc.cost D S z i) + D.holeMoment S z + cube S z f = 0
  simp only [OneArc.cost,prodEdges,prodHoles,mul_sub,sum_sub_distrib]
  linarith only [h]

/-- Proposition 11 gives a proper cut on at least two vertices whose crossing holes cover the
backward arcs and save H + J after scaling prices by W. -/
theorem slope_one_cut (hz : ∀ x ∈ S, 0 ≤ z x) (n : 2 ≤ S.card) :
    ∃ L T, Proper S L T ∧
      vertexMass S z*D.prodEdges z T L + D.holeMoment S z + D.oneArcMass S z ≤
        vertexMass S z*D.prodHoles z T L := by
  by_cases h : D.holeMoment S z + D.oneArcMass S z ≤ 0
  · obtain ⟨L,T,pr,b⟩ := D.primary_weighted_cut S z hz n
    have hu : 0 ≤ D.prodHoles z T L :=
      sum_nonneg fun i hi ↦ sum_nonneg fun j hj ↦ by
        split
        · exact mul_nonneg (hz i (pr.2.2.2.subset (mem_union_right L hi)))
            (hz j (pr.2.2.2.subset (mem_union_left T hj)))
        exact le_rfl
    have hw : 0 ≤ vertexMass S z := sum_nonneg hz
    exact ⟨L,T,pr,by linarith only [b,h,D.moment_nn S z hz,mul_nonneg hw hu]⟩
  obtain ⟨i,hi,hm⟩ := S.exists_min_image (OneArc.cost D S z) (card_pos.mp (by omega))
  have a := sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (hm j hj) (hz j hj)
  rw [← sum_mul] at a
  have b : vertexMass S z * OneArc.cost D S z i + D.holeMoment S z + D.oneArcMass S z ≤ 0 := by
    unfold vertexMass
    linarith only [a,D.slope_one_identity S z]
  obtain ⟨hd,hu⟩ := OneArc.partition D S i
  have ht : (right D S i).Nonempty := by
    apply nonempty_iff_ne_empty.mpr
    intro e
    simp [OneArc.cost,e,prodEdges,prodHoles] at b
    exact h b
  refine ⟨left D S i,right D S i,⟨⟨i,mem_filter.mpr ⟨hi,Or.inl rfl⟩⟩,ht,hd,hu⟩,?_⟩
  unfold OneArc.cost at b
  linarith only [b]

/-- At every order, Proposition 11 shows that the total hole price exceeds the minimum feedback
price by at least H + J after scaling both prices by W. -/
theorem slope_one_feedback (hz : ∀ x ∈ S, 0 ≤ z x) :
    vertexMass S z*D.weightedBeta S z + D.holeMoment S z + D.oneArcMass S z ≤
      vertexMass S z*D.weightedGamma S z := by
  have h := sum_le_sum fun i hi ↦
    mul_le_mul_of_nonneg_left (OneArc.concat D S z hz i) (hz i hi)
  simp only [mul_add,sum_add_distrib,← sum_mul] at h
  unfold vertexMass
  linarith only [h,D.slope_one_identity S z]

/-- Proposition 11 interpolates the same minimum feedback price from slope 173/246 to one,
retaining the fraction (246t − 173)/73 of J alongside the correction (2t − 1)H. -/
theorem weighted_feedback_at_oneArc (hz : ∀ x ∈ S, 0 ≤ z x)
    (t : ℝ) (lo : 173/246 ≤ t) (hi : t ≤ 1) :
    vertexMass S z*D.weightedBeta S z + (2*t-1)*D.holeMoment S z +
      ((246*t-173)/73)*D.oneArcMass S z ≤ t*vertexMass S z*D.weightedGamma S z := by
  have a := mul_le_mul_of_nonneg_left (D.primary_weighted_feedback S z hz).2 (sub_nonneg.mpr hi)
  have b := mul_le_mul_of_nonneg_left (D.slope_one_feedback S z hz) (sub_nonneg.mpr lo)
  linarith only [a,b]

/-- With unit masses and at least two vertices, Proposition 11 gives a proper cut where n times
the excess of crossing holes over backward arcs covers twice the hole count plus one per one-arc
triple. -/
theorem slope_one_unit_cut (n : 2 ≤ S.card) :
    ∃ L T, Proper S L T ∧
      (S.card : ℝ)*(D.edges T L : ℝ) + 2*(D.gamma S : ℝ) + D.oneArcMass S (fun _ ↦ 1) ≤
        (S.card : ℝ)*(D.missing T L : ℝ) := by
  obtain ⟨L,T,pr,h⟩ := D.slope_one_cut S (fun _ ↦ 1) (by simp) n
  rw [D.holeMoment_unit,D.weightedGamma_unit] at h
  refine ⟨L,T,pr,?_⟩
  simpa only [vertexMass,sum_const,nsmul_eq_mul,mul_one,prodEdges,prodHoles,edges,missing,
    Rat.cast_sum,apply_ite (Rat.cast : ℚ → ℝ),Rat.cast_zero,Rat.cast_one] using h

/-- Dropping J from the unit cut in Proposition 11 and dividing by n gives a saving of cγ/n for
any c at most two. -/
theorem slope_one_unit_cut_of_le (n : 2 ≤ S.card) (c : ℝ) (hc : c ≤ 2) :
    ∃ L T, Proper S L T ∧ (D.edges T L : ℝ) ≤
      (D.missing T L : ℝ) - c*(D.gamma S : ℝ)/S.card := by
  obtain ⟨L,T,pr,h⟩ := D.slope_one_unit_cut S n
  have hn : 0 < (S.card : ℝ) := by exact_mod_cast (show 0 < S.card by omega)
  have hg : 0 ≤ (D.gamma S : ℝ) := by
    rw [← D.weightedGamma_unit]
    exact Interpolation.gamma_nonneg D S _ (by simp)
  refine ⟨L,T,pr,le_of_mul_le_mul_left ?_ hn⟩
  rw [mul_sub,mul_div_cancel₀ _ hn.ne']
  linarith only [h,mul_le_mul_of_nonneg_right hc hg,
    D.oneArcMass_nonneg S (fun _ ↦ 1) (by simp)]

/-- At every order, the unit feedback bound of Proposition 11 saves twice the hole count plus
the number of one-arc triples when comparing nβ with nγ. -/
theorem slope_one_unit_feedback :
    (S.card : ℝ)*(D.beta S : ℝ) + 2*(D.gamma S : ℝ) + D.oneArcMass S (fun _ ↦ 1) ≤
      (S.card : ℝ)*(D.gamma S : ℝ) := by
  have h := D.slope_one_feedback S (fun _ ↦ 1) (by simp)
  rw [D.holeMoment_unit,D.weightedGamma_unit,D.weightedBeta_unit] at h
  simpa only [vertexMass,sum_const,nsmul_eq_mul,mul_one] using h

end CycleBound.Graph
