module

import DigraphCycleBound.OppositeSign
import DigraphCycleBound.OrderedCycles

/-! # Binary cut clients and boundary cases -/

open Finset CycleBound CycleBound.Graph
open scoped Classical
noncomputable section
namespace CutChecks

theorem unit {V : Type*} (D : Graph V) (S : Finset V) (hn : 2 ≤ S.card) :
    ∃ L T, Proper S L T ∧
      118*(S.card : ℚ)*D.edges T L + 53*D.gamma S ≤ 83*(S.card : ℚ)*D.missing T L := by
  exact D.majority_cut S hn

theorem shared_sign {V : Type*} (D : Graph V) (S : Finset V) (hn : 2 ≤ S.card) :
    ∃ c : ℚ, 51 < c ∧ ∃ L T, Proper S L T ∧
      118*(S.card : ℚ)*D.edges T L + c*D.gamma S ≤ 83*(S.card : ℚ)*D.missing T L := by
  exact ⟨_,Placement.sign_constant,D.opposite_cut S hn⟩

/-- The empty side cannot stand in for a proper tournament cut. -/
theorem tournament {V : Type*} (D : Graph V) (S : Finset V) (hn : 2 ≤ S.card)
    (hz : D.gamma S = 0) :
    ∃ L T, L.Nonempty ∧ T.Nonempty ∧ Disjoint L T ∧ L ∪ T = S ∧
      D.edges T L = 0 ∧ D.missing T L = 0 := by
  obtain ⟨L,T,⟨a,b,d,u⟩,e,h⟩ := D.cut_zero S hn hz
  exact ⟨L,T,a,b,d,u,e,h⟩

def emptyGraph : Graph ℕ where
  edge _ _ := False
  asymm := by simp
  triangle := by simp

/-- A dummy sample always misses. Sharing the sign creates a strictly
positive second moment between distinct vertices, even here. -/
theorem dummy :
    let p := emptyGraph.flankProb {0,1,2} (fun _ ↦ (1:ℚ)) .comparison 0 (0,0)
    (p 1 1 + p (-1) 1)/2 = 1/2 ∧ (p 1 2 + p (-1) 2)/2 = 1/2 ∧
    1/4 < (p 1 1*p 1 2 + p (-1) 1*p (-1) 2)/2 := by
  norm_num [flankProb,pivotCenter,flankDelta,flankAmp,flankHit,rect,paths,gap,emptyGraph,
    pathBias,middleMass,Internal.bias,Internal.P,Internal.Scale.d]

/-- The common-sign increment can be negative for one ordered gap. -/
theorem negative_increment : Placement.saving emptyGraph {0,1} 0 1 < 0 := by
  norm_num [Placement.saving,emptyGraph,gap,hitRate,pathBias,middleMass,paths,Internal.bias,
    Internal.Majority.base,Internal.Majority.offset,Internal.Majority.modulation,
    Internal.Majority.hit,Internal.Majority.miss,Internal.Scale.mu,Internal.Scale.lam,
    Internal.Scale.p,Internal.Scale.q,Internal.Scale.a,Internal.Scale.d]

open OrderedCycles

theorem ceiling (m : ℕ) (hm : 0 < m) (t c : ℝ) (ht : 1/2 ≤ t) (hu : t ≤ 1)
    (h : ∀ (D : Graph (ℕ × ℕ)) (S : Finset (ℕ × ℕ)), S.card = 4*m →
      ∃ L T, Proper S L T ∧ (D.edges T L : ℝ) ≤
        t * D.missing T L - c * D.gamma S / S.card) :
    c ≤ 4*t-2 := by
  exact binary_ceiling m hm t c ht hu h

theorem endpoints (m : ℕ) (hm : 0 < m) :
    IsLeast {z : ℝ | ∃ L T, Proper (vertices m) L T ∧
      z = (graph.edges T L : ℝ) - 1/2 * graph.missing T L} 0 ∧
    IsLeast {z : ℝ | ∃ L T, Proper (vertices m) L T ∧
      z = (graph.edges T L : ℝ) - graph.missing T L} (-1) := by
  constructor
  · simpa using minimum_cost m hm (1/2) le_rfl (by norm_num)
  simpa [show (1:ℝ)-2 = -1 by norm_num] using minimum_cost m hm 1 (by norm_num) le_rfl

/-- A proper cut can leave every copy intact. It also shows why
the cost lower bound cannot extend below slope one half. -/
theorem no_split :
    ∃ L T, Proper (vertices 2) L T ∧ (splits 2 (· ∈ T)).card = 0 ∧
      graph.edges T L = 0 ∧ graph.missing T L = 0 := by
  let L := side 2 (fun x ↦ x.1 = 0)
  let T := side 2 (fun x ↦ x.1 ≠ 0)
  have hp : Proper (vertices 2) L T := by
    refine ⟨⟨(0,0),?_⟩,⟨(1,0),?_⟩,?_,?_⟩
    · simp [L,side,vertices,FourCycle.vertices]
    · simp [T,side,vertices,FourCycle.vertices]
    · apply disjoint_left.mpr
      intro x a b
      simp only [L,T,side,mem_filter] at a b
      exact b.2 a.2
    ext x
    by_cases h : x.1 = 0 <;> simp [L,T,side,h]
  have hz : (splits 2 (· ∈ T)).card = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro i hi
    obtain ⟨hm,⟨a,_,ra⟩,⟨b,hb,lb⟩⟩ := mem_filter.mp hi
    simp only [T,side,mem_filter,vertices,mem_product] at ra lb
    exact lb ⟨⟨hm,hb⟩,ra.2⟩
  refine ⟨L,T,hp,hz,?_,?_⟩
  · refine sum_eq_zero fun x hx ↦ sum_eq_zero fun y hy ↦ ?_
    simp only [L,T,side,mem_filter] at hx hy
    exact ite_eq_right (graph.asymm (cross (show y.1 < x.1 by omega) y.2 x.2))
  have b := (counts 2 hp).2
  rw [hz] at b
  exact le_antisymm (by simpa using b) (graph.missing_nn T L)

/-- Two split copies already cost at least three arcs. -/
theorem two_split (m : ℕ) {L T : Finset Vertex} (hp : Proper (vertices m) L T)
    (hk : (splits m (· ∈ T)).card = 2) : 3 ≤ graph.edges T L := by
  have b := (counts m hp).1
  rw [hk] at b
  norm_num at b
  exact b

theorem rejects_97 (m : ℕ) (hm : 0 < m) :
    ¬ ∃ L T, Proper (vertices m) L T ∧
      118*((vertices m).card : ℚ)*graph.edges T L + 97*graph.gamma (vertices m) ≤
        83*((vertices m).card : ℚ)*graph.missing T L := by
  rintro ⟨L,T,hp,h⟩
  rw [order,OrderedCycles.holes] at h
  have b := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at b
  have e := lower m (83/118) (by norm_num) (by norm_num) hp
  have pos : 0 < (m:ℝ) := by exact_mod_cast hm
  linarith only [mul_le_mul_of_nonneg_left e pos.le,b,pos]

end CutChecks
