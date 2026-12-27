module

import DigraphCycleBound.Proof.FlankWitness

/-! # Checking the sampled flanks, including dummy draws and zero-price vertices -/

open Finset
open CycleBound (Graph)
open CycleBound.Graph CycleBound.Internal
open scoped Classical
noncomputable section

namespace FlankChecks

variable {V : Type*} (D : Graph V) (S : Finset V) (w : V → ℝ) (τ : Scale)

theorem witness (hz : ∀ x ∈ S, 0 ≤ w x) (i : V) (hi : i ∈ S) :
    ∃ L T, Disjoint L T ∧ L ∪ T = S.erase i ∧
      (∀ x ∈ L, ¬D.edge i x) ∧ (∀ x ∈ T, ¬D.edge x i) ∧
      τ.lam ℝ * D.prodEdges w T L - D.prodHoles w T L ≤
        (∑ j ∈ S, ∑ k ∈ S, w j*w k*D.pivotScore S w τ (D.flankJoint S w) i j k) +
          D.incidentMass S w i / 2 := by
  obtain ⟨L,T,⟨hd,hu,hl,ht⟩,he⟩ := D.rounded_flanks S w τ i hz hi
  exact ⟨L,T,hd,hu,hl,ht,he⟩

theorem aggregate (hz : ∀ x ∈ S, 0 ≤ w x) (a : D.PivotInputs S w τ (D.flankJoint S w)) :
    D.OuterEstimate S w τ :=
  D.outer_of_local S w τ (D.pivotScore S w τ (D.flankJoint S w)) hz
    (fun i hi j hj k hk ↦ D.pivot_nonpos S w τ _ i j k hz a hi hj hk)
    (fun i hi ↦ D.rounded_flanks S w τ i hz hi)

theorem conditional_cut (hz : ∀ x ∈ S, 0 ≤ w x) (n : 2 ≤ S.card)
    (b : D.FlankBounds S w .primary) :
    ∃ L T, Proper S L T ∧
      492*vertexMass S w*D.prodEdges w T L + 27*D.holeMoment S w ≤
        346*vertexMass S w*D.prodHoles w T L := by
  obtain ⟨L,T,hp,h⟩ := D.scaled_cut_of_outer S w .primary hz n
    (D.outer_of_flank_bounds S w .primary hz b)
  simp only [Scale.p,Scale.q] at h
  exact ⟨L,T,hp,by linarith only [h]⟩

theorem conditional_feedback (hz : ∀ x ∈ S, 0 ≤ w x)
    (b : ∀ A ⊆ S, D.FlankBounds A w .primary) :
    246*vertexMass S w*D.weightedBeta S w + 100*D.holeMoment S w ≤
      173*vertexMass S w*D.weightedGamma S w := by
  have h := (D.feedback_of_outer S w .primary hz (fun A hs ↦
    D.outer_of_flank_bounds A w .primary (fun x hx ↦ hz x (hs hx)) (b A hs))).2
  simp only [Scale.p,Scale.q] at h
  linarith only [h]

theorem singleton (i : V) :
    D.Flanks {i} i ∅ ∅ ∧
    D.outerCost (fun _ ↦ (0:ℚ)) τ ∅ ∅ ≤ D.outerMean {i} (fun _ ↦ 0) i
      (D.pivotScore {i} (fun _ ↦ 0) τ (D.flankJoint {i} (fun _ ↦ 0))) := by
  obtain ⟨L,T,hf,h⟩ := D.rounded_flanks {i} (fun _ ↦ (0:ℚ)) τ i (by simp) (by simp)
  have e : L = ∅ ∧ T = ∅ := by simpa using hf.2.1
  simpa only [e.1,e.2] using And.intro hf h

theorem zero : D.OuterEstimate S (fun _ ↦ (0:ℚ)) τ := by
  have h (i : V) : ∃ L T, i ∈ S → D.Flanks S i L T := by
    by_cases hi : i ∈ S
    · obtain ⟨L,T,hf,_⟩ := D.rounded_flanks S (fun _ ↦ (0:ℚ)) τ i (by simp) hi
      exact ⟨L,T,fun _ ↦ hf⟩
    exact ⟨∅,∅,fun h ↦ (hi h).elim⟩
  choose l t hf using h
  exact ⟨l,t,hf,by simp [holeMoment]⟩

def blank : Graph ℕ where
  edge _ _ := False
  asymm := by simp
  triangle := by simp

theorem no_sample :
    let A : Finset ℕ := {0,1,2}
    let z := fun _ : ℕ ↦ (1:ℚ)
    blank.sampleMass A z 0 = 0 ∧
    blank.pivotCov A z .primary (blank.flankJoint A z) 0 1 2 = (61757/100000)^2 ∧
    blank.pivotCov A z .primary (blank.flankJoint A z) 0 1 2 ≠ 0 := by
  norm_num [sampleMass,holes,blank,pivotCov,flankJoint,hitRate,pathBias,middleMass,paths,
    gap,CycleBound.Internal.corr,CycleBound.Internal.U,CycleBound.Internal.bias,Scale.d]

theorem pivot_half :
    let A : Finset ℕ := {0,1}
    let z := fun x : ℕ ↦ if x = 0 then (2:ℚ) else 3
    let p := fun _ : ℕ ↦ (1/2:ℚ)
    blank.productCost A z τ p = -3 ∧
    blank.productCost (A.erase 0) z τ p = 0 ∧
    blank.productCost A z τ p ≠ blank.productCost (A.erase 0) z τ p - blank.incidentMass A z 0 := by
  norm_num [productCost,plane,blank,pivotCoeff,gap,incident_eq,sum_insert,-sum_boole]

def twins : Graph ℕ where
  edge x y := (x = 0 ∧ y = 1) ∨ (x = 1 ∧ (y = 2 ∨ y = 3)) ∨
    (x = 3 ∧ (y = 4 ∨ y = 5)) ∨ ((x = 4 ∨ x = 5) ∧ y = 0)
  asymm := by intros; omega
  triangle := by intros; omega

def nodes : Finset ℕ := {0,1,2,3,4,5}

theorem atoms : twins.holes nodes 1 = {(0,2),(0,3)} := by
  ext ⟨x,y⟩
  constructor
  · intro h
    have a := (mem_filter.mp h).2.2
    norm_num [twins] at a
    rcases a with ⟨rfl,rfl | rfl⟩ <;> simp
  · simp only [mem_insert,mem_singleton,Prod.mk.injEq]
    rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;> norm_num [holes,nodes,twins,gap]

theorem twin_rect (j : ℕ) (hj : j = 4 ∨ j = 5) : twins.rect nodes 1 j = {(0,3)} := by
  ext ⟨x,y⟩
  rcases hj with rfl | rfl <;>
    norm_num [rect,paths,nodes,twins] <;> omega

theorem shared :
    let z := fun x : ℕ ↦ if x = 1 then (0:ℚ) else if x = 0 then 2 else if x = 3 then 3 else 1
    twins.sampleMass nodes z 1 = 8 ∧
    twins.flankJoint nodes z 1 4 5 = 3/4 ∧
    twins.flankJoint nodes z 1 4 5 ≠ 1/2 ∧
    twins.flankJoint nodes z 1 4 5 ≠ twins.hitRate nodes z 1 4 * twins.hitRate nodes z 1 5 := by
  dsimp only
  rw [← twins.flankMean_hit,← twins.flankMean_hit]
  norm_num [flankMean,flankHit,sampleMass,atoms,flankJoint,twin_rect 4 (Or.inl rfl),
    twin_rect 5 (Or.inr rfl),Finset.inter_self,sum_insert]

theorem null_atoms :
    let z := fun _ : ℕ ↦ (0:ℚ)
    (twins.holes nodes 1).Nonempty ∧ twins.sampleMass nodes z 1 = 0 ∧
    twins.flankJoint nodes z 1 4 5 = 0 ∧
    twins.flankMean nodes z 1 (fun e ↦ if e = (1,1) then 1 else 0) = 1 := by
  simp [atoms,sampleMass,flankMean,flankJoint]

end FlankChecks
