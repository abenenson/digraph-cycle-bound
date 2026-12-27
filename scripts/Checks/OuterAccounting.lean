module

import DigraphCycleBound.Proof.PivotResiduals
import DigraphCycleBound.Proof.WeightedRecursion

/-! # Checking the conditional accounting argument and its multiplicities -/

open Finset
open CycleBound (Graph)
open CycleBound.Graph CycleBound.Internal
open scoped Classical
noncomputable section

namespace AccountingChecks

variable {V : Type*} (D : Graph V) (S : Finset V) (z : V → ℝ) (τ : Scale)

/-- Pointwise certificates on this set suffice for the weighted cut. -/
theorem cut (hz : ∀ x ∈ S, 0 ≤ z x) (n : 2 ≤ S.card)
    (J : V → V → V → ℝ) (a : D.PivotInputs S z .primary J)
    (h : ∀ i ∈ S, ∃ L T, D.Flanks S i L T ∧
      D.outerCost z .primary L T ≤ D.outerMean S z i (D.pivotScore S z .primary J)) :
    ∃ L T, Proper S L T ∧
      492*vertexMass S z*D.prodEdges z T L + 27*D.holeMoment S z ≤
        346*vertexMass S z*D.prodHoles z T L := by
  have e := D.outer_of_rates S z .primary J hz a h
  obtain ⟨L,T,hp,hb⟩ := D.scaled_cut_of_outer S z .primary hz n e
  simp only [Scale.p,Scale.q] at hb
  exact ⟨L,T,hp,by linarith only [hb]⟩

/-- Recompute the certificates on each induced subset for the deletion bound. -/
theorem feedback (hz : ∀ x ∈ S, 0 ≤ z x)
    (h : ∀ A ⊆ S, ∃ J, D.PivotInputs A z .primary J ∧
      ∀ i ∈ A, ∃ L T, D.Flanks A i L T ∧
        D.outerCost z .primary L T ≤ D.outerMean A z i (D.pivotScore A z .primary J)) :
    ∃ F, D.Feedback S F ∧
      246*vertexMass S z*(∑ e ∈ F, z e.1*z e.2) + 100*D.holeMoment S z ≤
        173*vertexMass S z*D.weightedGamma S z := by
  have e (A : Finset V) (hs : A ⊆ S) : D.OuterEstimate A z .primary := by
    obtain ⟨J,a,r⟩ := h A hs
    exact D.outer_of_rates A z .primary J (fun x hx ↦ hz x (hs hx)) a r
  obtain ⟨F,hf,he⟩ := D.weighted_minimum S z
  have b := (D.feedback_of_outer S z .primary hz e).2
  rw [← he] at b
  simp only [Scale.p,Scale.q,pairWeight] at b
  exact ⟨F,hf,by linarith only [b]⟩

theorem zero (h : ∀ i ∈ S, ∃ L T, D.Flanks S i L T) :
    D.OuterEstimate S (fun _ ↦ (0:ℚ)) τ := by
  have r (i : V) : ∃ L T, i ∈ S → D.Flanks S i L T := by
    by_cases hi : i ∈ S
    · obtain ⟨L,T,hf⟩ := h i hi
      exact ⟨L,T,fun _ ↦ hf⟩
    exact ⟨∅,∅,fun a ↦ (hi a).elim⟩
  choose l t hf using r
  exact ⟨l,t,hf,by simp [holeMoment]⟩

theorem repeated :
    let f := fun _ _ _ : ℕ ↦ (1:ℚ)
    cube {0} (fun _ ↦ 2) (six f) = 48 ∧
    cube {0} (fun _ ↦ 2) (CycleBound.Internal.offDiag f) = 0 ∧
    cube {0} (fun _ ↦ 2) (six f) ≠ 3*cube {0} (fun _ ↦ 2) f := by
  norm_num [cube,six,bothOrders,CycleBound.Internal.offDiag]

def blank : Graph ℕ where
  edge _ _ := False
  asymm := by simp
  triangle := by simp

theorem fee_guard :
    let z := fun _ : ℕ ↦ (1:ℚ)
    cube {0,1} z (blank.feeEntry {0,1} z .comparison) = 0 ∧
    cube {0,1,2} z (blank.feeEntry {0,1,2} z .comparison) = 3/5000 ∧
    cube {0,1,2} z (blank.feeEntry {0,1,2} z .comparison) ≠ 6/5000 := by
  norm_num [cube,feeEntry,hitRate,middleMass,paths,blank,gap,Scale.fee,sum_insert]

def path : Graph ℕ where
  edge x y := x+1 = y
  asymm := by intros; omega
  triangle := by intros; omega

theorem square_sign :
    let S : Finset ℕ := {0,1,2}
    let z := fun _ : ℕ ↦ (1:ℚ)
    path.sampleMass S z 1 = 1 ∧ path.rowVolume S z .primary 1 = 0 ∧
    path.squareLoss S z .primary = 1 ∧
    path.diagonalTotal S z .primary - Scale.primary.mu ℚ * path.squareLoss S z .primary < 0 := by
  dsimp only
  simp only [squareLoss,diagonalTotal,squareEntry,rowVolume,weightedPart,harmonic,
    middleMass,paths,sampleMass,holes,sum_filter,sum_product]
  norm_num [CycleBound.Internal.weight,gap,path,Scale.mu,Scale.lam,Scale.q,Scale.p,
    sum_insert,-sum_boole]

end AccountingChecks
