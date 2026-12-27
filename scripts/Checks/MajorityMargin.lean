module

import DigraphCycleBound

/-! # Unit cut clients and controls for the two placement rules -/

open Finset
open CycleBound (Graph)
open CycleBound.Graph CycleBound.Internal CycleBound.Internal.Majority
open scoped Classical
noncomputable section

namespace MarginChecks

variable {V : Type*} (D : Graph V) (S : Finset V)

theorem cut109 (hn : 2 ≤ S.card) :
    ∃ L T, Proper S L T ∧
      246*(S.card : ℚ)*D.edges T L + 109*D.gamma S ≤ 173*(S.card : ℚ)*D.missing T L :=
  D.primary_majority_cut S hn

theorem cut107 (hn : 2 ≤ S.card) :
    ∃ L T, Proper S L T ∧
      246*(S.card : ℚ)*D.edges T L + 107*D.gamma S ≤ 173*(S.card : ℚ)*D.missing T L :=
  D.primary_opposite_cut S hn

theorem cut6182 (hn : 2 ≤ S.card) :
    ∃ L T, Proper S L T ∧
      14207*(S.card : ℚ)*D.edges T L + 6182*D.gamma S ≤ 10000*(S.card : ℚ)*D.missing T L :=
  D.plain_opposite_cut S hn

theorem cut53 (hn : 2 ≤ S.card) :
    ∃ L T, Proper S L T ∧
      118*(S.card : ℚ)*D.edges T L + 53*D.gamma S ≤ 83*(S.card : ℚ)*D.missing T L :=
  D.majority_cut S hn

theorem cut27 (hn : 2 ≤ S.card) :
    ∃ L T, Proper S L T ∧
      246*(S.card : ℚ)*D.edges T L + 27*D.gamma S ≤ 173*(S.card : ℚ)*D.missing T L :=
  D.primary_unit_cut S hn

theorem weighted (z : V → ℝ) (hz : ∀ i ∈ S, 0 ≤ z i) (hn : 2 ≤ S.card) :
    ∃ L T, Proper S L T ∧
      492*vertexMass S z*D.prodEdges z T L + 27*D.holeMoment S z ≤
        346*vertexMass S z*D.prodHoles z T L :=
  D.primary_weighted_cut S z hz hn

theorem feedback (z : V → ℝ) (hz : ∀ i ∈ S, 0 ≤ z i) :
    246*D.weightedBeta S z ≤ 173*D.weightedGamma S z ∧
    246*vertexMass S z*D.weightedBeta S z + 100*D.holeMoment S z ≤
      173*vertexMass S z*D.weightedGamma S z :=
  D.primary_weighted_feedback S z hz

theorem unit_feedback :
    246*(D.beta S : ℚ) ≤ 173*D.gamma S ∧
    246*(S.card : ℚ)*(D.beta S : ℚ) + 200*D.gamma S ≤ 173*(S.card : ℚ)*D.gamma S :=
  D.primary_unit_feedback S

/-- The old budget cannot pay the new fee. Rounding up breaks the square estimate. -/
theorem slack :
    let τ := Scale.primary
    let room := fun c ↦ τ.mu ℚ*c - (full τ ℚ + 2*CycleBound.Internal.miss τ ℚ - 3/2)
    room (14/1000) < 2*τ.fee ℚ ∧ 2*τ.fee ℚ < room (1409/100000) ∧
    room (1409/100000) < 2/20000 ∧
    (1409/100000 : ℚ)*(2/(3435/100000)+1/(2*(3*(21/100)/16))) < 1 ∧
    1 < (1410/100000 : ℚ)*(2/(3435/100000)+1/(2*(3*(21/100)/16))) := by
  norm_num [full,CycleBound.Internal.miss,Scale.mu,Scale.lam,Scale.p,Scale.q,
    Scale.a,Scale.d,Scale.fee]

theorem credit_limits :
    let τ := Scale.primary
    let d := 1-2*τ.mu ℚ*Majority.center τ
    107 < 173*d ∧ 173*(d+Plan.primary.gain) < 109 ∧
    109 < 173*(d+2*Plan.primary.gain) ∧ 173*(d+2*Plan.primary.gain) < 110 ∧
    438/1000 < 1-τ.a ℚ^2 ∧ 1-τ.a ℚ^2 < 44/100 := by
  norm_num [Majority.center,Plan.gain,Scale.mu,Scale.lam,Scale.p,Scale.q,Scale.a,Scale.d]

theorem transition :
    majorWeight .primary 1 = 109/10000 ∧ rebate .primary 1 = 0 ∧
    majorWeight .primary 545 = 1/50000 ∧ rebate .primary 545 = 544/50000 ∧
    majorWeight .primary 546 = 0 ∧ majorWeight .primary 547 = 0 ∧
    rebate .primary 547 = 109/10000 ∧ majorWeight .comparison 188 = 0 ∧
    majorWeight .comparison 187 = 1/10000 := by
  norm_num [majorWeight,rebate,Plan.scale,Plan.cutoff,Scale.fee]

/-- Recomputing the scale at deterministic endpoints loses credit. -/
theorem changing_scale :
    (reward .primary 1 1 0 (-1) 0 0 0 + reward .primary 1 1 0 1 0 0 0)/2 <
      reward .primary 1 1 24 0 1 0 1 := by
  unfold reward fourth
  norm_num

theorem deterministic :
    let p := fun i : ℕ ↦ if i = 0 then (1:ℚ) else 0
    noise ∅ p = 0 ∧ total ∅ p = 0 ∧ noise {0} p = 0 ∧ total {0} p = 1 ∧
    noise {0,1} p = 0 ∧ total {0,1} p = 0 ∧ fourth 0 2 0 2 = 8 ∧
    fourth 0 2 0 2 < ((2:ℚ)^4+(-2)^4)/2 := by
  norm_num [noise,Majority.total,Majority.spread,Majority.sign,fourth]

def blank : Graph ℕ where
  edge _ _ := False
  asymm := by simp
  triangle := by simp

local notation "𝟙" => (fun _ : ℕ ↦ (1:ℚ))

theorem fee_guard :
    cube {0,1} 𝟙 (blank.feeEntry {0,1} 𝟙 .primary) = 0 ∧
    cube {0,1,2} 𝟙 (blank.feeEntry {0,1,2} 𝟙 .primary) = 3/25000 ∧
    cube {0,1,2} 𝟙 (blank.feeEntry {0,1,2} 𝟙 .primary) ≠ 6/25000 := by
  norm_num [cube,feeEntry,hitRate,middleMass,paths,blank,gap,Scale.fee,sum_insert]

theorem dummy :
    let p := blank.flankProb {0,1,2} 𝟙 .primary 0 (0,0)
    (Majority.sign (p 1 1)*Majority.sign (p 1 2) +
      Majority.sign (p (-1) 1)*Majority.sign (p (-1) 2))/2 = (Scale.primary.d ℚ)^2 ∧
    Placement.savingAt blank {0,1} .primary 0 1 < 0 := by
  norm_num [Majority.sign,flankProb,pivotCenter,flankDelta,flankAmp,flankHit,rect,paths,
    gap,blank,pathBias,middleMass,bias,P,Scale.d,Placement.savingAt,hitRate,
    Majority.modulation,Majority.center,Scale.a,Scale.mu,Scale.lam,Scale.p,Scale.q]

open FourCycle

/-- At each end of a path the dummy sample coexists with maximal bias. -/
theorem path :
    let A : Finset ℕ := {0,1,2}
    four.pathBias A 𝟙 0 2 = 1 ∧ four.pathBias A 𝟙 2 0 = -1 ∧
    four.sampleMass A 𝟙 0 = 0 ∧ four.sampleMass A 𝟙 2 = 0 ∧
    Placement.free four A 1 = ∅ ∧ four.outerCost 𝟙 .primary {0} {2} = -1 := by
  dsimp only
  have hf : Placement.free four {0,1,2} 1 = ∅ := by
    ext i
    rw [Placement.free, Finset.mem_filter]
    simp only [mem_insert,mem_singleton,notMem_empty,gap,four,E]
    grind
  rw [hf]
  simp only [pathBias,middleMass,paths,sampleMass,Graph.holes,sum_filter,sum_product]
  norm_num [bias,outerCost,prodEdges,prodHoles,gap,four,E,sum_insert,-sum_boole]

theorem orientation :
    four.missing {0,2} {0,2} = 2 ∧ four.gamma {0,2} = 1 ∧ four.gamma {0,1} = 0 ∧
    four.edges {1} {0} = 0 ∧ four.edges {0} {1} = 1 ∧
    246*4*four.edges {2,3} {0,1}+109*four.gamma vertices ≤ 173*4*four.missing {2,3} {0,1} ∧
    173*4*four.missing {1,2,3} {0} < 246*4*four.edges {1,2,3} {0}+109*four.gamma vertices := by
  norm_num [gamma,vertices,edges,missing,gap,four,E,sum_insert,-sum_boole]

/-- Opposite ends can have different free counts and different hit rates. -/
def withSink : Graph ℕ where
  edge i j := E i j ∨ (i = 0 ∧ j = 4)
  asymm := by intro x y; unfold E; omega
  triangle := by intro x y z; unfold E; omega

theorem unequal_rows :
    let A : Finset ℕ := {0,1,2,3,4}
    let r := withSink.hitRate A 𝟙 0 2
    let t := withSink.hitRate A 𝟙 2 0
    (Placement.free withSink A 0).card = 1 ∧ (Placement.free withSink A 2).card = 2 ∧
    withSink.pathBias A 𝟙 0 2 = 0 ∧ r = 1/2 ∧ t = 1 ∧ r < R .primary r t := by
  dsimp only
  have h₀ : Placement.free withSink {0,1,2,3,4} 0 = {2} := by
    ext i
    rw [Placement.free, Finset.mem_filter]
    simp only [mem_insert,mem_singleton,gap,withSink,E]
    grind
  have h₂ : Placement.free withSink {0,1,2,3,4} 2 = {0,4} := by
    ext i
    rw [Placement.free, Finset.mem_filter]
    simp only [mem_insert,mem_singleton,gap,withSink,E]
    grind
  rw [h₀,h₂]
  simp only [hitRate,pathBias,middleMass,paths,sampleMass,Graph.holes,sum_filter,sum_product]
  norm_num [bias,withSink,E,gap,R,factor,Scale.theta,sum_insert,-sum_boole]

end MarginChecks
