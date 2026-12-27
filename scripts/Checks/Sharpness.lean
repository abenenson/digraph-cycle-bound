module

import DigraphCycleBound.Equality
import DigraphCycleBound.Obstruction

/-! # Direct consumers and counterexamples to stronger equality claims -/

open Finset CycleBound CycleBound.Graph
open CycleBound.Internal (Scale)
open scoped Classical
noncomputable section
namespace Sharpness

variable {V : Type*} (D : Graph V) (S : Finset V) (z : V → ℝ)

/-- The comparison row uses the same direct recursion as the primary row. -/
theorem comparison (hz : ∀ i ∈ S, 0 ≤ z i) :
    118*D.weightedBeta S z ≤ 83*D.weightedGamma S z ∧
    118*vertexMass S z*D.weightedBeta S z + 48*D.holeMoment S z ≤
      83*vertexMass S z*D.weightedGamma S z := by
  obtain ⟨a,b⟩ := D.feedback_of_outer S z .comparison hz
    (fun A h ↦ D.outer_estimate A z .comparison (fun x hx ↦ hz x (h hx)))
  simp only [Scale.p,Scale.q] at a b
  exact ⟨a,by linarith only [b]⟩

theorem comparison_cut (hz : ∀ i ∈ S, 0 ≤ z i) (hn : 2 ≤ S.card) :
    ∃ L T, Proper S L T ∧ 236*vertexMass S z*D.prodEdges z T L + 13*D.holeMoment S z ≤
      166*vertexMass S z*D.prodHoles z T L := by
  obtain ⟨L,T,f,h⟩ := D.scaled_cut_of_outer S z .comparison hz hn
    (D.outer_estimate S z .comparison hz)
  simp only [Scale.p,Scale.q] at h
  exact ⟨L,T,f,by linarith only [h]⟩

theorem plain (hz : ∀ i ∈ S, 0 ≤ z i) :
    14207*D.weightedBeta S z ≤ 10000*D.weightedGamma S z ∧
    14207*vertexMass S z*D.weightedBeta S z + 5793*D.holeMoment S z ≤
      10000*vertexMass S z*D.weightedGamma S z :=
  D.plain_weighted_feedback S z hz

theorem plain_cut (hz : ∀ i ∈ S, 0 ≤ z i) (hn : 2 ≤ S.card) :
    ∃ L T, Proper S L T ∧ 28414*vertexMass S z*D.prodEdges z T L + 1586*D.holeMoment S z ≤
      20000*vertexMass S z*D.prodHoles z T L :=
  D.plain_weighted_cut S z hz hn

theorem equality_rows (hz : ∀ i ∈ S, 0 ≤ z i) :
    (246*vertexMass S z*D.weightedBeta S z + 100*D.holeMoment S z =
        173*vertexMass S z*D.weightedGamma S z ↔
      118*vertexMass S z*D.weightedBeta S z + 48*D.holeMoment S z =
        83*vertexMass S z*D.weightedGamma S z) ∧
    (246*vertexMass S z*D.weightedBeta S z + 100*D.holeMoment S z =
        173*vertexMass S z*D.weightedGamma S z ↔ D.weightedGamma S z = 0 ∨ D.EqualCycle S z) :=
  ⟨(D.primary_equality S z hz).trans (D.comparison_equality S z hz).symm,
    D.primary_equality S z hz⟩

/-- Below one the endpoint exceptions disappear, even with zero masses. -/
theorem below_one (hz : ∀ x ∈ S, 0 ≤ z x) (t : ℝ) (lo : 173/246 ≤ t) (hi : t < 1) :
    vertexMass S z*D.weightedBeta S z + (2*t-1)*D.holeMoment S z =
      t*vertexMass S z*D.weightedGamma S z ↔
    D.weightedGamma S z = 0 ∨ D.EqualCycle S z := by
  rw [D.weighted_feedback_equality_at S z hz t lo hi.le]
  simp [hi.ne]

/-- At one a support of two nonadjacent vertices attains the bound. -/
theorem pair_at_one (hz : ∀ x ∈ S, 0 ≤ z x) {i j : V} (hi : i ∈ S) (hj : j ∈ S)
    (g : D.gap i j) (pi : 0 < z i) (pj : 0 < z j)
    (cover : ∀ x ∈ S, 0 < z x → x = i ∨ x = j) :
    vertexMass S z*D.weightedBeta S z + D.holeMoment S z =
      vertexMass S z*D.weightedGamma S z := by
  have e := (D.weighted_feedback_equality_at S z hz 1 (by norm_num) le_rfl).mpr
    (.inr (.inr ⟨rfl,.inl ⟨i,hi,j,hj,g,pi,pj,cover⟩⟩))
  linarith only [e]

open FourCycle

def five : Finset ℕ := {0,1,2,3,4}

def prices (x : ℝ) (i : ℕ) := if i = 4 then 0 else if i = 0 ∨ i = 2 then x else 1

theorem support (x : ℝ) (hx : 0 < x) : four.CycleSupport five (prices x) 0 1 2 3 := by
  constructor <;> norm_num [five,prices,hx,four,E]

/-- A fifth vertex of zero mass is harmless. With alternating positive
masses equality requires a common mass, even though opposite pairs agree. -/
theorem alternating (x : ℝ) (hx : 0 < x) (τ : Scale) :
    four.weightedBeta five (prices x) = x ∧
    (four.TightFeedback five (prices x) τ ↔ x = 1) := by
  have nn : ∀ i ∈ five, 0 ≤ prices x i := by norm_num [five,prices,hx.le]
  have s := support x hx
  have h := four.cycle_minimum five _ nn s (by simp [prices]) (by simp [prices])
  have e := four.cycle_tight_iff five _ τ nn s (by simp [prices]) (by simp [prices])
  simpa [prices] using And.intro h e

/-- At one the opposite masses may agree without all four being equal. -/
theorem alternating_at_one (x : ℝ) (hx : 0 < x) :
    vertexMass five (prices x)*four.weightedBeta five (prices x) +
      four.holeMoment five (prices x) = vertexMass five (prices x)*four.weightedGamma five (prices x) := by
  have nn : ∀ i ∈ five, 0 ≤ prices x i := by norm_num [five,prices,hx.le]
  have e := (four.weighted_feedback_equality_at five _ nn 1 (by norm_num) le_rfl).mpr
    (.inr (.inr ⟨rfl,.inr ⟨0,1,2,3,support x hx,by simp [prices],by simp [prices]⟩⟩))
  linarith only [e]

/-- Concrete plain-row cut and feedback bounds on the five-vertex set with a zero mass. -/
theorem plain_five_cut :
    ∃ L T, Proper five L T ∧
      28414*vertexMass five (prices 1)*four.prodEdges (prices 1) T L +
        1586*four.holeMoment five (prices 1) ≤
      20000*vertexMass five (prices 1)*four.prodHoles (prices 1) T L := by
  have nn : ∀ i ∈ five, 0 ≤ prices 1 i := by norm_num [five,prices]
  have hc : five.card = 5 := by norm_num [five]
  have hn : 2 ≤ five.card := by omega
  exact four.plain_weighted_cut five (prices 1) nn hn

theorem plain_five_feedback :
    14207*four.weightedBeta five (prices 1) ≤ 10000*four.weightedGamma five (prices 1) ∧
    14207*vertexMass five (prices 1)*four.weightedBeta five (prices 1) +
      5793*four.holeMoment five (prices 1) ≤
      10000*vertexMass five (prices 1)*four.weightedGamma five (prices 1) := by
  have nn : ∀ i ∈ five, 0 ≤ prices 1 i := by norm_num [five,prices]
  exact four.plain_weighted_feedback five (prices 1) nn

theorem positive_extra (τ : Scale) : ¬four.TightFeedback five (fun _ ↦ 1) τ := by
  intro h
  have e : (0:ℕ) = 1 := four.tight_matching five _ τ (by simp) h
    (i := 4) (by simp [five]) (by simp [five]) (by simp [five]) (by simp) (by simp) (by simp)
    (by norm_num [gap,four,E]) (by norm_num [gap,four,E])
  exact zero_ne_one e

theorem null_prices (τ : Scale) : D.TightFeedback S (fun _ ↦ 0) τ := by
  apply (D.tight_feedback_iff S _ τ (by simp)).mpr
  exact .inl (by simp [weightedGamma,pairWeight])

open Obstruction

/-- The one-arc test rules out independent fair choices. The second test
rules out one fair sign used identically on every hit and miss. -/
theorem bad_laws :
    ¬Passes (35/83) 0 0 0 (test 5) (range 5) ∧
    ¬Passes (35/83) 1 1 1 (test 7) (range 7) := by
  constructor
  · intro p
    have a := (p (by simp) (by simp) (by simp) (by norm_num [gap,test,arc])
      (by norm_num [gap,test,arc]) (by rw [at_start 5 (by decide)]; exact ⟨rfl,rfl⟩)).1
      (by norm_num [test,arc])
    rw [at_start 5 (by decide)] at a
    norm_num [residual] at a
  intro p
  have b := (p (by simp) (by simp) (by simp) (by norm_num [gap,test,arc])
    (by norm_num [gap,test,arc]) (by rw [at_start 7 (by decide)]; exact ⟨rfl,rfl⟩)).2
    (by norm_num [gap,test,arc]) (by rw [square_1]; exact ⟨rfl,rfl⟩)
    (by rw [square_2]; exact ⟨rfl,rfl⟩)
  rw [at_start 7 (by decide),square_1,square_2] at b
  norm_num [residual] at b

theorem primary_law (A C B : ℝ) (h : 0 ≤ 25*A+60*C+36*B) :
    ¬ ∀ (G : Graph ℕ) (S : Finset ℕ), Passes (73/173) A C B G S := by
  intro ok
  exact incompatible (μ := 73/173) (by norm_num) h (ok _ _) (ok _ _) (ok _ _)

end Sharpness
