module

public import DigraphCycleBound.OneArc
import Mathlib.Data.Rat.BigOperators

@[expose] public section

/-! The sharpness argument after Proposition 11 in Appendix B.2 uses two unit cycles to test
proper cuts at slope one. The four-cycle forces the coefficient of H to be at most one. With
that coefficient fixed at one, the five-cycle forces the same limit on the coefficient of the
one-arc triple mass J. These tests concern cuts alone. Read DigraphCycleBound/OneArc.lean next
for the cut attaining both coefficients. -/

open Finset CycleBound.Internal
open scoped Classical
noncomputable section
namespace CycleBound.Graph

namespace OneArc

/-- For a proper cut, testing membership in T alone counts the pairs from T to L satisfying R
and lets the cycle proofs check each assignment of vertices to sides. -/
lemma crossing_sum {V : Type*} (S L T : Finset V) (pr : Proper S L T)
    (R : V → V → Prop) :
    (∑ i ∈ T, ∑ j ∈ L, if R i j then (1:ℚ) else 0) =
      ∑ i ∈ S, ∑ j ∈ S, if i ∈ T ∧ j ∉ T ∧ R i j then (1:ℚ) else 0 := by
  have a : S.filter (· ∈ T) = T := by rw [← pr.2.2.2]; ext; simp
  have b : S.filter (· ∉ T) = L := by
    rw [← pr.2.2.2]
    ext x
    simp only [mem_filter,mem_union]
    exact ⟨fun h ↦ h.1.resolve_right h.2,
      fun h ↦ ⟨Or.inl h,fun ht ↦ disjoint_left.mp pr.2.2.1 h ht⟩⟩
  conv_lhs => rw [← a,← b]
  simp only [sum_filter]
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases h : i ∈ T
  · rw [ite_eq_left h]
    refine sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j ∈ T <;> simp [h,hj]
  simp [h]

/-- On natural-number vertices this asks whether every set of at least two vertices with
nonnegative masses admits a proper cut whose saving W(u_z − e_z) covers aH + bJ, with b written
b′ in Appendix B.2. -/
def Bound (a b : ℝ) := ∀ (G : Graph ℕ) (A : Finset ℕ) (w : ℕ → ℝ),
  2 ≤ A.card → (∀ i ∈ A, 0 ≤ w i) → ∃ L T, Proper A L T ∧
    vertexMass A w*G.prodEdges w T L + a*G.holeMoment A w + b*G.oneArcMass A w ≤
      vertexMass A w*G.prodHoles w T L

/-- At unit masses a lower bound d on e − u for every proper cut limits the proposed saving 2aγ
+ bJ to at most −nd. -/
lemma unit_test {a b : ℝ} (h : Bound a b) (G : Graph ℕ) (A : Finset ℕ) (n : 2 ≤ A.card)
    (d : ℚ) (lower : ∀ L T, Proper A L T → d ≤ G.edges T L - G.missing T L) :
    (A.card : ℝ)*(d : ℝ) + a*(2*(G.gamma A : ℝ)) + b*G.oneArcMass A (fun _ ↦ 1) ≤ 0 := by
  obtain ⟨L,T,pr,u⟩ := h G A (fun _ ↦ 1) n (by simp)
  rw [G.holeMoment_unit,G.weightedGamma_unit] at u
  have l := mul_le_mul_of_nonneg_left ((Rat.cast_le (K := ℝ)).mpr (lower L T pr))
    (Nat.cast_nonneg (α := ℝ) A.card)
  simp only [vertexMass,sum_const,nsmul_eq_mul,mul_one,prodEdges,prodHoles,edges,missing,
    Rat.cast_sub,Rat.cast_sum,apply_ite (Rat.cast : ℚ → ℝ),Rat.cast_zero,Rat.cast_one] at u l
  linarith only [u,l]

end OneArc

namespace FourCycle

/-- On the directed four-cycle every proper cut has at most one more crossing hole than backward
arc. -/
lemma cut_lower (L T : Finset ℕ) (pr : Proper vertices L T) :
    -1 ≤ four.edges T L - four.missing T L := by
  rw [edges,missing,OneArc.crossing_sum vertices L T pr,OneArc.crossing_sum vertices L T pr]
  norm_num [vertices,sum_insert,four,E,gap,-sum_boole]
  by_cases h₀ : 0 ∈ T <;> by_cases h₁ : 1 ∈ T <;>
    by_cases h₂ : 2 ∈ T <;> by_cases h₃ : 3 ∈ T <;> norm_num [h₀,h₁,h₂,h₃]

/-- The four-cycle has no triple spanning exactly one arc, so its unit test isolates the
coefficient of H. -/
lemma triples : four.oneArcMass vertices (fun _ ↦ 1) = 0 := by
  norm_num [oneArcMass,cube,vertices,sum_insert,four,gap,E,-sum_boole]

end FourCycle

namespace FiveCycle

/-- The arcs 0 → 1 → 2 → 3 → 4 → 0 form the five-cycle used to test the coefficient of J in
Appendix B.2. -/
def E (x y : ℕ) := (x < 4 ∧ y = x+1) ∨ (x = 4 ∧ y = 0)

/-- The directed cycle in natural order, with all other vertices isolated. -/
def five : Graph ℕ where
  edge := E
  asymm := by intro x y; unfold E; omega
  triangle := by intro x y z; unfold E; omega

/-- The test set consists of the five cycle vertices 0 through 4 and excludes the isolated
vertices of the ambient graph. -/
def vertices : Finset ℕ := {0,1,2,3,4}

/-- The five vertices give total mass W = 5 in the unit test for the triple coefficient. -/
lemma size : vertices.card = 5 := by norm_num [vertices]

/-- The five missing pairs of the five-cycle give the unit hole moment H = 10 in the cut test. -/
lemma holes : five.gamma vertices = 5 := by
  norm_num [gamma,vertices,missing,gap,five,E,sum_insert,-sum_boole]

/-- Each cycle arc has one vertex isolated from both its ends, giving five one-arc triples and
hence J = 5 at unit masses. -/
lemma triples : five.oneArcMass vertices (fun _ ↦ 1) = 5 := by
  norm_num [oneArcMass,cube,vertices,sum_insert,five,gap,E,-sum_boole]

/-- On the directed five-cycle the excess u − e of crossing holes over backward arcs is at most
three for every proper cut. -/
lemma cut_lower (L T : Finset ℕ) (pr : Proper vertices L T) :
    -3 ≤ five.edges T L - five.missing T L := by
  rw [edges,missing,OneArc.crossing_sum vertices L T pr,OneArc.crossing_sum vertices L T pr]
  norm_num [vertices,sum_insert,five,E,gap,-sum_boole]
  by_cases h₀ : 0 ∈ T <;> by_cases h₁ : 1 ∈ T <;>
    by_cases h₂ : 2 ∈ T <;> by_cases h₃ : 3 ∈ T <;> by_cases h₄ : 4 ∈ T <;>
    norm_num [h₀,h₁,h₂,h₃,h₄]

/-- Placing 0 and 1 before 2, 3 and 4 separates four holes at the cost of one backward arc,
attaining u − e = 3. -/
theorem attain :
    Proper vertices {0,1} {2,3,4} ∧ five.edges {2,3,4} {0,1} = 1 ∧
      five.missing {2,3,4} {0,1} = 4 := by
  refine ⟨⟨by simp,by simp,by simp,by ext; simp [vertices,or_assoc]⟩,?_⟩
  norm_num [edges,missing,sum_insert,five,gap,E,-sum_boole]

end FiveCycle

open FourCycle in
/-- In the cut test after Proposition 11, the unit four-cycle forces the coefficient of H to be
at most one for every choice of the coefficient of J. -/
theorem slope_one_moment_le (a b : ℝ) (h : OneArc.Bound a b) : a ≤ 1 := by
  have u := OneArc.unit_test h four vertices (by rw [size]; decide) (-1) cut_lower
  rw [size,FourCycle.holes,triples] at u
  norm_num at u
  linarith only [u]

open FiveCycle in
/-- With coefficient one on H, Proposition 11 gives coefficient one on J for proper cuts at
slope one, and the unit five-cycle rules out any larger value. -/
theorem slope_one_cut_sharp : IsGreatest {b : ℝ | OneArc.Bound 1 b} 1 := by
  constructor
  · intro G A w n hw
    simpa only [one_mul] using G.slope_one_cut A w hw n
  intro b h
  have u := OneArc.unit_test h five vertices (by rw [size]; decide) (-3) cut_lower
  rw [size,FiveCycle.holes,triples] at u
  norm_num at u
  linarith only [u]

end CycleBound.Graph
