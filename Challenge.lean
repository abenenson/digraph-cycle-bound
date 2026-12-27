/- The four claims below have sorry proofs by design. This file is outside
   the default build. The comparator checks the library against these statements. -/
import Mathlib
/-! This file defines the counts and minima for Theorems 1 and 2 in Sections 1.2 and 2.1 and
restates their four bounds for comparison. The library proves all four. The placeholders here
only give the comparator the statements to match.
Read DigraphCycleBound/Headline.lean next for the product bounds and unit feedback, then
DigraphCycleBound/MajorityCut.lean for the unit cut. -/

open Finset
open scoped Classical
noncomputable section
namespace CycleBound

/-- A 3-free graph in Section 1.2 has an asymmetric arc relation and no directed triangle, with
finiteness imposed separately by the vertex set S. -/
structure Graph (V : Type*) where
  edge : V → V → Prop
  asymm : ∀ {i j}, edge i j → ¬ edge j i
  triangle : ∀ {i j k}, edge i j → edge j k → ¬ edge k i

namespace Graph
variable {V : Type*}
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable (D : Graph V) (S : Finset V) (i j k : V)

/-- One orientation of an unordered missing pair. -/
def gap (i j : V) := i ≠ j ∧ ¬D.edge i j ∧ ¬D.edge j i

/-- Actual arcs on the induced graph. -/
def arcs := (S ×ˢ S).filter (fun e ↦ D.edge e.1 e.2)

/-- A feedback arc set F consists of arcs on S whose deletion leaves no positive-length closed
directed walk. -/
def Feedback (F : Finset (V × V)) := F ⊆ D.arcs S ∧
  ∀ x, ¬Relation.TransGen (fun u v ↦ (u,v) ∈ D.arcs S ∧ (u,v) ∉ F) x x

/-- The feedback number β is the minimum number of arcs to delete from S to destroy every
directed cycle. -/
def beta := sInf {n : ℕ | ∃ F, D.Feedback S F ∧ F.card = n}

/-- Given a number p for each vertex, the arcs that do not go strictly up in p. Deleting them
leaves no directed cycle (is_feedback). -/
def back (p : V → ℚ) := (D.arcs S).filter fun e ↦ p e.2 ≤ p e.1

/-- Every remaining arc strictly increases p, so a closed walk of positive length is impossible
and the deleted arcs form a feedback set. -/
lemma is_feedback (p : V → ℚ) : D.Feedback S (D.back S p) := by
  refine ⟨filter_subset _ _,fun x h ↦ lt_irrefl (p x) ?_⟩
  have inc {u v : V} (e : (u,v) ∈ D.arcs S ∧ (u,v) ∉ D.back S p) : p u < p v :=
    lt_of_not_ge fun hn ↦ e.2 (mem_filter.mpr ⟨e.1,hn⟩)
  have chain {u v : V} (a : Relation.TransGen
      (fun s t ↦ (s,t) ∈ D.arcs S ∧ (s,t) ∉ D.back S p) u v) : p u < p v := by
    induction a with
    | single e => exact inc e
    | tail _ e ih => exact lt_trans ih (inc e)
  exact chain h

/-- For the cut (L, T), edges T L counts the backward arcs e from T to L, each at unit price. -/
def edges (T L : Finset V) : ℚ :=
  ∑ x ∈ T, ∑ y ∈ L, if D.edge x y then 1 else 0

/-- For the cut (L, T), missing T L counts each crossing hole once to give u, while missing S S
counts each hole twice. -/
def missing (T L : Finset V) : ℚ :=
  ∑ x ∈ T, ∑ y ∈ L, if D.gap x y then 1 else 0

/-- The number γ of unordered holes in S is half the count of ordered missing pairs. -/
def gamma : ℚ := D.missing S S / 2

/-- A proper cut (L, T) partitions S into two nonempty parts with L first, even if one or both
parts have zero mass. -/
def Proper (S L T : Finset V) : Prop :=
  L.Nonempty ∧ T.Nonempty ∧ Disjoint L T ∧ L ∪ T = S

/-- Both ordered copies of each missing pair. -/
def orderedGaps := (S ×ˢ S).filter fun e ↦ D.gap e.1 e.2

variable (w : V → ℝ)

/-- With w giving the vertex masses z of Section 2.1, the price of F sums the products of the
two endpoint masses over its pairs. -/
def pairWeight (F : Finset (V × V)) : ℝ := ∑ e ∈ F, w e.1 * w e.2

/-- The total hole price γ_z counts each unordered hole once by halving the price of both
orientations. -/
def weightedGamma : ℝ := pairWeight w (D.orderedGaps S) / 2

/-- An actual feedback set of minimum product weight exists, even with ties. -/
lemma exists_min_feedback :
    ∃ F, D.Feedback S F ∧ ∀ E, D.Feedback S E → pairWeight w F ≤ pairWeight w E := by
  let A := (D.arcs S).powerset.filter (D.Feedback S)
  have mem (F : Finset (V × V)) : F ∈ A ↔ D.Feedback S F := by
    unfold A
    rw [mem_filter,mem_powerset]
    exact ⟨And.right,fun h ↦ ⟨h.1,h⟩⟩
  have ne : A.Nonempty := ⟨_,(mem _).mpr (D.is_feedback S fun _ ↦ 0)⟩
  obtain ⟨F,hf,h⟩ := A.exists_min_image (pairWeight w) ne
  exact ⟨F,(mem F).mp hf,fun E he ↦ h E ((mem E).mpr he)⟩

/-- The minimum deletion price β_z is the price of an attaining feedback arc set, including any
zero-price arcs needed to break cycles. -/
def weightedBeta : ℝ := pairWeight w (D.exists_min_feedback S w).choose

section
variable (z : V → K)

/-- The total mass W sums the masses of the vertices in S and equals the order n at unit masses. -/
def vertexMass (S : Finset V) (z : V → K) := ∑ i ∈ S, z i

/-- For the cut (L, T), the backward arc price e_z sums the endpoint products over arcs from T
to L and reduces to e at unit masses. -/
def prodEdges (T L : Finset V) :=
  ∑ i ∈ T, ∑ j ∈ L, if D.edge i j then z i * z j else 0

/-- For the cut (L, T), the crossing hole price u_z counts each hole across the cut once and
reduces to u at unit masses. Using S for both arguments counts each hole twice. -/
def prodHoles (T L : Finset V) :=
  ∑ i ∈ T, ∑ j ∈ L, if D.gap i j then z i * z j else 0

/-- The incident price Iᵢ counts each hole at pivot i once at the product of the two endpoint
masses. -/
def incidentMass (i : V) := D.prodHoles z {i} S

/-- The moment H weights each incident price Iᵢ by the pivot mass zᵢ, so a hole contributes its
price times the sum of its endpoint masses and H = 2γ at unit masses. -/
def holeMoment := ∑ i ∈ S, z i * D.incidentMass S z i
end

variable (z : V → ℝ)

/-- For n ≥ 2, Theorem 2, equation (3), gives a proper cut at slope 173/246 whose saving of 27H
in the bound on 492W e_z accounts for all holes, including those inside the parts. -/
theorem primary_weighted_cut (hz : ∀ x ∈ S, 0 ≤ z x) (n : 2 ≤ S.card) :
    ∃ L T, Proper S L T ∧
      492*vertexMass S z*D.prodEdges z T L + 27*D.holeMoment S z ≤
        346*vertexMass S z*D.prodHoles z T L := by sorry

/-- Theorem 2, equation (4), bounds the minimum deletion price β_z by 173/246 of the hole price
at every order and saves a further 100H in the bound on 246Wβ_z. -/
theorem primary_weighted_feedback (hz : ∀ x ∈ S, 0 ≤ z x) :
    246*D.weightedBeta S z ≤ 173*D.weightedGamma S z ∧
    246*vertexMass S z*D.weightedBeta S z + 100*D.holeMoment S z ≤
      173*vertexMass S z*D.weightedGamma S z := by sorry

/-- Theorem 1, equation (1), gives a proper cut for n ≥ 2 at slope 173/246 whose saving of
109γ/(246n) counts every hole, including those inside the parts. -/
theorem primary_majority_cut (n : 2 ≤ S.card) :
    ∃ L T, Proper S L T ∧
      246*(S.card : ℚ)*D.edges T L + 109*D.gamma S ≤ 173*(S.card : ℚ)*D.missing T L := by sorry

/-- Theorem 1, equation (2), bounds the minimum deletion count β by 173/246 of the hole count at
every order and saves a further 200γ in the bound on 246nβ. -/
theorem primary_unit_feedback :
    246*(D.beta S : ℚ) ≤ 173*D.gamma S ∧
    246*(S.card : ℚ)*(D.beta S : ℚ) + 200*D.gamma S ≤ 173*(S.card : ℚ)*D.gamma S := by sorry

end Graph
end CycleBound
