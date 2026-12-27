module

public import DigraphCycleBound.Proof.PivotRows

@[expose] public section

/-! This file checks the triple contributions to the master inequality (21) of Section 3.4. It
applies the scalar estimates of Sections 4 and 5 to triples with one arc or no arcs and combines
the result with rounding to prove the averaged outer cost bound (5). Read
Proof/OuterAccounting.lean next for how the local bounds enter the sum over pivots. -/

open Finset
open scoped Classical
noncomputable section
namespace CycleBound.Graph
open CycleBound.Internal

variable {V K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable (D : Graph V) (S : Finset V) (z : V → K) (τ : Scale)
variable (J : V → V → V → K) (i j k : V)

/-- For distinct nonneighbors j and k of i, J i j k represents the double-hit probability Jᵢ of
Section 3.2. It must be symmetric in j and k, compatible with their hit rates and satisfy Lemma
5 when j → k. On a triple with no arcs the sum m of the three probabilities must be at most one,
and only the rows with transfer need a pivot with 1 − Jᵢ ≤ 11(1 − m) as in Section 5.3. -/
structure PivotInputs : Prop where
  symm : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, D.gap i j → D.gap i k → j ≠ k →
    J i k j = J i j k
  joint : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, D.gap i j → D.gap i k → j ≠ k →
    Internal.Joint (D.hitRate S z i j) (D.hitRate S z i k) (J i j k)
  spread : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, D.gap i j → D.gap i k → D.edge j k →
    Internal.Spread (D.pathBias S z i j) (D.pathBias S z i k) (J i j k)
  triple : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, D.gap i j → D.gap i k → D.gap j k →
    let m := J i j k + J j k i + J k i j
    m ≤ 1 ∧ (τ ≠ .plain →
      1-J i j k ≤ 11*(1-m) ∨ 1-J j k i ≤ 11*(1-m) ∨ 1-J k i j ≤ 11*(1-m))

/-- The hit rates in both directions, the two path biases and the cross term X of (17) satisfy
the bounds and square identity used in both scalar estimates. -/
lemma pivotPair (hz : ∀ x ∈ S, 0 ≤ z x) :
    Internal.Pair (D.hitRate S z i j) (D.hitRate S z i k)
      (D.hitRate S z j i) (D.hitRate S z k i)
      (D.pathBias S z i j) (D.pathBias S z i k) (D.harmonicCross S z i j k) := by
  have b (x : V) : D.pathBias S z i x ^ 2 ≤ 1 :=
    (Internal.path_id .primary (D.middle_nn S z i x hz) (D.middle_nn S z x i hz)).1
  refine ⟨D.hitRate_bounds S z i j hz,D.hitRate_bounds S z i k hz,
    D.hitRate_bounds S z j i hz,D.hitRate_bounds S z k i hz,b j,b k,?_⟩
  unfold harmonicCross hitRate
  rw [div_pow,mul_pow,D.harmonic_sq S z i j hz,D.harmonic_sq S z i k hz]
  ring

variable (hz : ∀ x ∈ S, 0 ≤ z x) (a : D.PivotInputs S z τ J)
variable (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S)
include hz a hi hj hk

/-- When j → k is the only arc, the estimate of Section 4.1 combines the cost at i with the hole
credits at j and k to give a strictly negative total in (19). -/
lemma pivot_arc (g : D.gap i j) (h : D.gap i k) (e : D.edge j k) :
    D.pivotTotal S z τ J i j k < 0 := by
  have ne : j ≠ k := by rintro rfl; exact D.loop j e
  have h1 : D.pivotRow S z τ J j k i = -Internal.P τ (D.pathBias S z i j) := by
    simp [pivotRow,bothOrders,accountingEntry,Internal.offDiag,feeEntry,pivotScore,
      pivotCoeff,pivotCenter,pivotCov,middleEntry,endpointBill,incidentEntry,squareEntry,
      weightedPart,h,D.flip g,D.flip h,g.1.symm,ne,e,D.asymm e,D.ng e,
      g.2.1,g.2.2,h.2.1,h.2.2,D.pathBias_rev S z i j,Internal.P]
    ring
  have h2 : D.pivotRow S z τ J k i j = -(1-Internal.P τ (D.pathBias S z i k)) := by
    simp [pivotRow,bothOrders,accountingEntry,Internal.offDiag,feeEntry,pivotScore,
      pivotCoeff,pivotCenter,pivotCov,middleEntry,endpointBill,incidentEntry,squareEntry,
      weightedPart,g,D.flip g,D.flip h,h.1.symm,ne.symm,e,D.asymm e,D.gn' e,
      g.2.1,g.2.2,h.2.1,h.2.2,D.pathBias_rev S z i k,Internal.P]
    ring
  rw [D.pivot_expand,h1,h2,D.pivot_free S z τ J i j k g h ne (a.symm i hi j hj k hk g h ne)]
  simp only [pivotCoeff,e,D.asymm e,D.ng e,D.gn' e,ite_true,ite_false,pivotCov,g,h,and_self]
  have b := (D.pivotPair S z i j k hz).oneArc τ (a.joint i hi j hj k hk g h ne)
    (a.spread i hi j hj k hk g h e)
  linarith only [b]

/-- For a triple with no arcs, the cyclic estimate for (20) gives a strictly negative residual
when i supplies the concentration bound, with only the sum bound needed without transfer. -/
lemma pivot_three_at (g : D.gap i j) (h : D.gap i k) (l : D.gap j k)
    (m : J i j k + J j k i + J k i j ≤ 1)
    (dom : τ ≠ .plain → 1-J i j k ≤ 11*(1-(J i j k + J j k i + J k i j))) :
    D.pivotTotal S z τ J i j k < 0 := by
  rw [D.pivot_expand,D.pivot_ind S z τ J i j k g h l (a.symm i hi j hj k hk g h l.1),
    D.pivot_ind S z τ J j k i l (D.flip g) (D.flip h)
      (a.symm j hj k hk i hi l (D.flip g) (D.flip h).1),
    D.pivot_ind S z τ J k i j (D.flip h) (D.flip l) g
      (a.symm k hk i hi j hj (D.flip h) (D.flip l) g.1)]
  have A := D.pivotPair S z i j k hz
  have B := D.pivotPair S z j k i hz
  have C := D.pivotPair S z k i j hz
  unfold independentRow
  rw [D.pathBias_rev S z k i] at A ⊢
  rw [D.pathBias_rev S z i j] at B ⊢
  rw [D.pathBias_rev S z j k] at C ⊢
  have b := Internal.independent_sum τ A B C (a.joint i hi j hj k hk g h l.1)
    (a.joint j hj k hk i hi l (D.flip g) (D.flip h).1)
    (a.joint k hk i hi j hj (D.flip h) (D.flip l) g.1) m dom
  linarith only [b]

/-- Two distinct nonneighbors of i give a strictly negative total by the one-arc estimate if
they are adjacent and by the cyclic estimate at a suitable pivot otherwise. -/
lemma pivot_two (g : D.gap i j) (h : D.gap i k) (ne : j ≠ k) :
    D.pivotTotal S z τ J i j k < 0 := by
  by_cases e : D.edge j k
  · exact D.pivot_arc S z τ J i j k hz a hi hj hk g h e
  by_cases f : D.edge k j
  · rw [← D.pivot_swap]
    exact D.pivot_arc S z τ J i k j hz a hi hk hj h g f
  have l : D.gap j k := ⟨ne,e,f⟩
  obtain ⟨m,dom⟩ := a.triple i hi j hj k hk g h l
  by_cases p : τ = .plain
  · exact D.pivot_three_at S z τ J i j k hz a hi hj hk g h l m (fun h ↦ (h p).elim)
  rcases dom p with b | b | b
  · exact D.pivot_three_at S z τ J i j k hz a hi hj hk g h l m (fun _ ↦ b)
  · rw [← D.pivot_rot]
    exact D.pivot_three_at S z τ J j k i hz a hj hk hi l (D.flip g) (D.flip h)
      (by linarith only [m]) (fun _ ↦ by linarith only [b])
  rw [D.pivot_rot S z τ J k i j]
  exact D.pivot_three_at S z τ J k i j hz a hk hi hj (D.flip h) (D.flip l) g
    (by linarith only [m]) (fun _ ↦ by linarith only [b])

/-- When both entries are nonneighbors of i, the repeated entry contributes zero and the
distinct case gives a strictly negative total. -/
lemma pivot_free_pair (g : D.gap i j) (h : D.gap i k) :
    D.pivotTotal S z τ J i j k ≤ 0 := by
  by_cases ne : j = k
  · subst k
    rw [D.pivot_expand,D.pivot_diag,D.pivot_same,D.pivot_row_flip S z τ J j j i,D.pivot_same]
    norm_num
  exact (D.pivot_two S z τ J i j k hz a hi hj hk g h ne).le

/-- A triple containing a hole ij has nonpositive residual because a second hole gives a pivot
with two free entries and a lone hole leaves zero after path accounting. -/
lemma pivot_gap (g : D.gap i j) : D.pivotTotal S z τ J i j k ≤ 0 := by
  by_cases h : D.gap i k
  · exact D.pivot_free_pair S z τ J i j k hz a hi hj hk g h
  by_cases e : D.gap j k
  · rw [← D.pivot_rot]
    exact D.pivot_free_pair S z τ J j k i hz a hj hk hi e (D.flip g)
  rw [D.pivot_expand,D.pivot_mix S z τ J i j k g h e,D.pivot_row_flip S z τ J j i k,
    D.pivot_mix S z τ J j i k (D.flip g) e h,
    D.pivot_fixed S z τ J k i j (fun u ↦ h (D.flip u)) (fun u ↦ e (D.flip u))]
  norm_num

/-- Under PivotInputs every triple has nonpositive total residual, as required for the master
inequality (21), including triples with repeated vertices. -/
theorem pivot_nonpos : D.pivotTotal S z τ J i j k ≤ 0 := by
  by_cases g : D.gap i j
  · exact D.pivot_gap S z τ J i j k hz a hi hj hk g
  by_cases h : D.gap i k
  · rw [← D.pivot_swap]
    exact D.pivot_gap S z τ J i k j hz a hi hk hj h
  by_cases e : D.gap j k
  · rw [← D.pivot_rot]
    exact D.pivot_gap S z τ J j k i hz a hj hk hi e
  rw [D.pivot_expand,D.pivot_fixed S z τ J i j k g h,
    D.pivot_fixed S z τ J j k i e (fun u ↦ g (D.flip u)),
    D.pivot_fixed S z τ J k i j (fun u ↦ h (D.flip u)) (fun u ↦ e (D.flip u))]
  norm_num

omit hi hj hk

/-- If each pivot admits a choice of flanks costing at most its mean, summing the local residual
bounds gives the averaged outer cost bound (5) of Lemma 3. -/
theorem outer_of_rates
    (rounded : ∀ i ∈ S, ∃ L T, D.Flanks S i L T ∧
      D.outerCost z τ L T ≤ D.outerMean S z i (D.pivotScore S z τ J)) :
    D.OuterEstimate S z τ :=
  D.outer_of_local S z τ (D.pivotScore S z τ J) hz
    (fun i hi j hj k hk ↦ D.pivot_nonpos S z τ J i j k hz a hi hj hk) rounded
