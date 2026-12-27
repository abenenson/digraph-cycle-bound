module

public import DigraphCycleBound.Experiment
public import Mathlib.Tactic.Tauto
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section

/-! This separate rational calculation proves that each triple has nonpositive residual at unit
masses. It follows the accounting in Sections 3.3 and 3.4 with different constants. Here g
counts the samples measured by sampleMass, m counts the path middles measured by middleMass, and
avg is the unit-mass version of flankMean. Read Proof/PivotResiduals.lean next for the triple
argument used in the cut and feedback bounds. -/

open Finset CycleBound.Internal.RationalTransfer
open scoped Classical
noncomputable section
namespace CycleBound.Graph
variable {V : Type*} (D : Graph V) (S : Finset V) (i j k : V)

/-- The unit-count counterpart of middleEntry marks each path j → i → k whose ends form a hole,
so summing over j and k in S gives gᵢ of Section 3.1. -/
def mid : ℚ := if D.gap j k ∧ D.edge j i ∧ D.edge i k then 1 else 0

/-- For a hole ij this is the share of the endpoint cost in (15) due to paths through k in
either direction, with q playing the role of the path bias xᵢⱼ. -/
def bill := if D.gap i j then
    (if D.edge i k ∧ D.edge k j then lam*(1-P (D.q S i j)) else 0) +
    (if D.edge j k ∧ D.edge k i then lam*P (D.q S i j) else 0)
  else 0

/-- For each nonneighbor j of i this is the unit-mass term wᵢⱼ fᵢⱼ in the transferred path sum
Vᵢ of Section 3.3. -/
def part := if D.gap i j then D.w S i j * f (D.r S i j) (D.r S j i) else 0
/-- This is one ordered term from squaring Vᵢ and scaling by μ/gᵢ, so the two orders of distinct
free vertices together give the charge Aᵢ of (17). -/
def quad := μ*(D.part S i j*D.part S i k)/D.g S i
/-- When j is the pivot, this half unit cancels the expected credit for the hole ik in the sum
of the two orders. -/
def incident : ℚ := if i = j then (if D.gap i k then 1/2 else 0) else 0

/-- For the ordered pair j,k at pivot i, this removes the open-path and incident-hole
contributions from the score and adds the off-diagonal term from the transferred square. -/
def entry := D.score S i j k + D.mid i j k - D.bill S i j k +
  (if j = k then 0 else D.quad S i j k) + D.incident i j k

/-- Adding both orders of j and k gives pivot i’s contribution to the triple residual, with a
separated hole counted once. -/
def row := D.entry S i j k + D.entry S i k j
/-- Summing the three pivot contributions gives the analogue of the residual ℰ in (19) and (20)
for this rational calculation. -/
def total := D.row S i j k + D.row S j k i + D.row S k i j

/-- Rotating the three vertices preserves the total, so a known hole or a vertex missing both
others can be brought to the front of the case analysis. -/
lemma rot : D.total S j k i = D.total S i j k := by unfold total; ring
/-- Exchanging the last two vertices preserves the total and lets two_free treat either
direction of the sole arc with the same estimate. -/
lemma swap : D.total S i k j = D.total S i j k := by unfold total row; ring

/-- An arc rules out a hole in the same order, removing the corresponding hole terms in the
one-arc calculation. -/
lemma ng {x y : V} (h : D.edge x y) : ¬ D.gap x y := fun e ↦ e.2.1 h
/-- An arc also rules out a hole in the reverse order, so the opposite ordering contributes no
hole credit in the one-arc calculation. -/
lemma gn' {x y : V} (h : D.edge x y) : ¬ D.gap y x := fun e ↦ e.2.2 h

/-- For two nonneighbors of i, combining both orders of the quadratic term gives the scalar
charge used in row_free. -/
lemma quad_eq (hj : D.gap i j) (hk : D.gap i k) :
    D.quad S i j k + D.quad S i k j =
    charge (D.r S i j) (D.r S i k) (D.r S j i) (D.r S k i) (D.cross S i j k) := by
  simp only [quad,part,hj,hk,ite_true,charge,cross]
  ring

/-- Exchanging j and k leaves the shared-sign correction unchanged, so row_free can use it for
both crossing directions. -/
lemma cov_rev : D.cov S i k j = D.cov S i j k := by
  unfold cov joint
  simp only [and_comm,D.crev S i j k]
  split
  · unfold corr U
    ring
  rfl

/-- When j and k are distinct nonneighbors of i, the row reduces to the two priced crossing
probabilities and the charge from the square. -/
lemma row_free (hj : D.gap i j) (hk : D.gap i k) (hne : j ≠ k) :
    D.row S i j k =
      D.coeff j k * (P (D.q S i j)*(1-P (D.q S i k))-D.cov S i j k/4) +
      D.coeff k j * (P (D.q S i k)*(1-P (D.q S i j))-D.cov S i j k/4) +
      charge (D.r S i j) (D.r S i k) (D.r S j i) (D.r S k i) (D.cross S i j k) := by
  rw [← D.quad_eq S i j k hj hk]
  simp only [row,entry,score,mid,bill,incident,center,hj,hk,hj.1,hk.1,hj.2.1,hj.2.2,hk.2.1,
    hk.2.2,hne,hne.symm,ite_true,ite_false,false_and,and_false,D.cov_rev S i j k]
  ring

/-- When all three pairs are holes, the row becomes the charge less the separation probability,
putting it in the form needed by ind_sum. -/
lemma row_ind (hj : D.gap i j) (hk : D.gap i k) (he : D.gap j k) :
    D.row S i j k = D.ind S i j k := by
  rw [D.row_free S i j k hj hk he.1]
  simp only [ind,independent,coeff,he,D.flip he,he.2.1,he.2.2,ite_true,ite_false,
    cov,hj,hk,and_self,P]
  ring

/-- When j → k is the only arc, the two endpoint hole credits cover the backward-arc cost and
the charge at i by the rational one-arc estimate. -/
lemma one (hj : D.gap i j) (hk : D.gap i k) (e : D.edge j k) :
    D.total S i j k ≤ 0 := by
  have ne : j ≠ k := by rintro rfl; exact D.loop j e
  have h1 : D.row S j k i = -P (D.q S i j) := by
    simp [row,entry,score,coeff,center,cov,mid,bill,incident,quad,part,
      hk,D.flip hj,D.flip hk,hj.1.symm,ne,e,D.asymm e,D.ng e,
      hj.2.1,hj.2.2,hk.2.1,hk.2.2,D.qrev S i j,P]
    ring
  have h2 : D.row S k i j = -(1-P (D.q S i k)) := by
    simp [row,entry,score,coeff,center,cov,mid,bill,incident,quad,part,
      hj,D.flip hj,D.flip hk,hk.1.symm,ne.symm,e,D.asymm e,D.gn' e,
      hj.2.1,hj.2.2,hk.2.1,hk.2.2,D.qrev S i k,P]
    ring
  rw [total,h1,h2,D.row_free S i j k hj hk ne]
  simp only [coeff,e,D.asymm e,D.ng e,D.gn' e,ite_true,ite_false,cov,hj,hk,and_self]
  linarith only [(D.pair S i j k).oneArc (D.joint_ok S i j k) (D.spread S i j k)]

/-- Interchanging the two vertices opposite a pivot only reverses the two summands, so the mixed
and repeated cases need just one order each. -/
lemma row_flip : D.row S i k j = D.row S i j k := add_comm _ _

/-- When neither vertex is free at i, the row vanishes because forced placements avoid backward
arcs and the middle-path term restores any hole credit. -/
lemma row_fixed (hj : ¬D.gap i j) (hk : ¬D.gap i k) :
    D.row S i j k = 0 := by
  have h₁ : ¬D.gap j i := fun e ↦ hj (D.flip e)
  have h₂ : ¬D.gap k i := fun e ↦ hk (D.flip e)
  have h₃ : D.gap j k ↔ D.gap k j := ⟨D.flip,D.flip⟩
  have dirs (x : V) (hx : ¬ D.gap i x) : i = x ∨ D.edge i x ∨ D.edge x i := by
    unfold gap at hx
    tauto
  rcases dirs j hj with rfl | h | h
  · rcases dirs k hk with rfl | g | g
    · simp [row,entry,score,coeff_self,mid,bill,incident]
    · simp [row,entry,score,coeff,center,mid,bill,quad,part,incident, *,
        D.asymm g,cov]
    · simp [row,entry,score,coeff,center,mid,bill,quad,part,incident, *,
        D.asymm g,cov]
  · rcases dirs k hk with rfl | g | g
    · simp [row,entry,score,coeff,center,mid,bill,quad,part,incident, *,D.asymm h,cov]
    · simp [row,entry,score,center,mid,bill,quad,part,incident, *,D.asymm h,D.asymm g,cov]
    · simp [row,entry,score,coeff,center,mid,bill,quad,part,incident, *,D.asymm h,D.asymm g,
        D.triangle g h,cov]
  rcases dirs k hk with rfl | g | g
  · simp [row,entry,score,coeff,center,mid,bill,quad,part,incident, *,D.asymm h,cov]
  · simp [row,entry,score,coeff,center,mid,bill,quad,part,incident, *,D.asymm h,D.asymm g,
      D.triangle h g,cov]
  · simp [row,entry,score,center,mid,bill,quad,part,incident, *,D.asymm h,D.asymm g,cov]

/-- If ij is a hole and k is adjacent to both ends, the row at i vanishes because the endpoint
bill removes any cost of an open path through k. -/
lemma row_mix (hj : D.gap i j) (hk : ¬D.gap i k) (he : ¬ D.gap j k) :
    D.row S i j k = 0 := by
  have hk' : ¬ D.gap k j := fun u ↦ he (D.flip u)
  have ne : i ≠ k := by rintro rfl; exact he (D.flip hj)
  have hc : D.edge i k ∨ D.edge k i := by unfold gap at hk; tauto
  rcases hc with e | e <;>
    simp [row,entry,score,coeff,center,cov,bill,mid,part,quad,incident, *,D.asymm e,
      hj.1,hj.2.1,hj.2.2]

/-- Repeating the vertex opposite the pivot contributes zero because the pair has no cost and
entry omits the diagonal of the square. -/
lemma row_diag : D.row S i j j = 0 := by
  by_cases h : D.gap i j
  · simp [row,entry,score,coeff_self,bill,mid,incident,h.1]
  exact D.row_fixed S i j j h h

/-- When one of the two vertices is the pivot itself, the incident correction cancels any hole
credit and the row is zero. -/
lemma row_same : D.row S i i j = 0 := by
  by_cases h : D.gap i j
  · simp [row,entry,score,coeff,center,cov,bill,mid,incident,quad,part,h,D.flip h,
      h.1.symm,h.2.1,h.2.2]
    ring
  exact D.row_fixed S i i j (D.self _) h

/-- With both vertices free at i, the repeated case vanishes and the two remaining cases use the
one-arc estimate or the sum for three holes. -/
lemma two_free (hj : D.gap i j) (hk : D.gap i k) : D.total S i j k ≤ 0 := by
  by_cases eq : j = k
  · subst k
    rw [total,D.row_diag,D.row_same,D.row_flip S j j i,D.row_same]
    norm_num
  by_cases e : D.edge j k
  · exact D.one S i j k hj hk e
  by_cases f : D.edge k j
  · rw [← D.swap]; exact D.one S i k j hk hj f
  have he : D.gap j k := ⟨eq,e,f⟩
  rw [total,D.row_ind S i j k hj hk he,D.row_ind S j k i he (D.flip hj) (D.flip hk),
    D.row_ind S k i j (D.flip hk) (D.flip he) hj]
  exact D.ind_sum S i j k

/-- Starting from a hole ij, a second hole lets two_free apply at a common endpoint, while a
vertex adjacent to both ends leaves all three rows zero. -/
lemma with_gap (h : D.gap i j) : D.total S i j k ≤ 0 := by
  by_cases hk : D.gap i k
  · exact D.two_free S i j k h hk
  by_cases he : D.gap j k
  · rw [← D.rot]; exact D.two_free S j k i he (D.flip h)
  rw [total,D.row_mix S i j k h hk he,D.row_flip S j i k,D.row_mix S j i k (D.flip h) he hk,
    D.row_fixed S k i j (fun u ↦ hk (D.flip u)) (fun u ↦ he (D.flip u))]
  norm_num

/-- Every triple in this rational calculation has nonpositive residual because a hole reduces it
to with_gap and without holes every pivot row vanishes. -/
lemma total_nonpos : D.total S i j k ≤ 0 := by
  by_cases hj : D.gap i j
  · exact D.with_gap S i j k hj
  by_cases hk : D.gap i k
  · rw [← D.swap]; exact D.with_gap S i k j hk
  by_cases he : D.gap j k
  · rw [← D.rot]; exact D.with_gap S j k i he
  rw [total,D.row_fixed S i j k hj hk,D.row_fixed S j k i he (fun u ↦ hj (D.flip u)),
    D.row_fixed S k i j (fun u ↦ hk (D.flip u)) (fun u ↦ he (D.flip u))]
  norm_num
