module

public import DigraphCycleBound.Proof.SlopeOne
public import DigraphCycleBound.Proof.MajorityPairs
import Mathlib.Data.Rat.BigOperators

@[expose] public section

/-! This file proves the payment bound at slope one in Proposition 13 of Appendix C.1. Here p
gives the right marginal Pᵢⱼ and r gives the probability X of j right and k left. Read
Proof/MajorityRounding.lean next to see how the same placements serve both endpoints. -/

open Finset CycleBound.Internal
open scoped Classical
noncomputable section
namespace CycleBound.Graph.Interpolation

variable {V : Type*} (D : Graph V) (S : Finset V) (z : V → ℝ)
variable (p : V → V → ℝ) (r : V → V → V → ℝ)

/-- For two vertices in Zᵢ, the ordered contribution to ℬᵢ in Appendix C.1 is X for a hole, 1 −
X′ for an arc j → k and zero for the reverse arc. -/
def payment (i j k : V) : ℝ :=
  if D.gap i j ∧ D.gap i k then
    if D.edge j k then 1-r i k j else if D.gap j k then r i j k else 0
  else 0

/-- Adding the ordered payment to the residual at i lets the three pivots account for each
triple together. -/
def paid (i j k : V) := residual D p r i j k + payment D r i j k

section
variable {D p r} (h : Marginals D p r)
include h

/-- A triple with one arc pays exactly at its isolated vertex. -/
lemma paid_arc (sub : ∀ i j k, r i j k-r i k j = p i j-p i k) {i j k : V}
    (e : D.edge j k) (g : D.gap i j) (f : D.gap i k) : cyclic (paid D p r) i j k = 0 := by
  have a := h.fixed j k i (Or.inl (D.ng e))
  have b := h.fixed k i j (Or.inr (D.gn' e))
  rw [h.out j k e,h.rev i j] at a
  rw [h.incoming e,h.rev i k] at b
  have jk : j ≠ k := by rintro rfl; exact D.loop _ e
  simp only [cyclic,paid,residual,score,incidentEntry,excess,payment,e,g,f,D.flip g,D.flip f,
    D.ng e,D.gn' e,g.1,jk,f.1.symm,g.2.1,f.2.2,and_true,and_false,and_self,ite_true,ite_false]
  linarith only [a,b,sub i j k]

omit h in
/-- With three holes each vertex pays for the opposite one. -/
lemma paid_holes {i j k : V} (a : D.gap i j) (b : D.gap j k) (c : D.gap k i) :
    cyclic (paid D p r) i j k = 0 := by
  simp only [cyclic,paid,residual,score,incidentEntry,excess,payment,a,b,c,D.flip a,D.flip b,
    D.flip c,a.1,b.1,c.1,a.2.1,b.2.1,c.2.1,and_self,and_false,ite_true,ite_false]
  ring

/-- The three cyclic residuals remain nonpositive in sum after the pair payments, with exact
cancellation for one arc or three holes. -/
lemma local_paid (sub : ∀ i j k, r i j k-r i k j = p i j-p i k) (i j k : V) :
    cyclic (paid D p r) i j k ≤ 0 := by
  by_cases a : D.edge j k ∧ D.gap i j ∧ D.gap i k
  · exact (paid_arc h sub a.1 a.2.1 a.2.2).le
  by_cases b : D.edge k i ∧ D.gap j k ∧ D.gap j i
  · rw [← rotate]; exact (paid_arc h sub b.1 b.2.1 b.2.2).le
  by_cases c : D.edge i j ∧ D.gap k i ∧ D.gap k j
  · rw [rotate _ k i j]; exact (paid_arc h sub c.1 c.2.1 c.2.2).le
  by_cases d : D.gap i j ∧ D.gap j k ∧ D.gap k i
  · exact (paid_holes d.1 d.2.1 d.2.2).le
  have none (x y w : V) (e : ¬(D.edge y w ∧ D.gap x y ∧ D.gap x w))
      (f : ¬(D.gap x y ∧ D.gap y w ∧ D.gap w x)) : payment D r x y w = 0 := by
    unfold payment
    split_ifs with g u v
    · exact (e ⟨u,g⟩).elim
    · exact (f ⟨g.1,v,D.flip g.2⟩).elim
    all_goals rfl
  have l := local_nonpos h i j k
  unfold cyclic at l
  unfold cyclic paid
  rw [none i j k a d,none j k i b (fun e ↦ d ⟨e.2.2,e.1,e.2.1⟩),
    none k i j c (fun e ↦ d ⟨e.2.1,e.2.2,e.1⟩)]
  linarith only [l]

/-- The payment step of Appendix C at slope one. Summing the cyclic bounds and the path terms
bounds the outer cost plus the payments. The masses z are set to one where Appendix C uses
this step. -/
theorem paid_endpoint (sub : ∀ i j k, r i j k-r i k j = p i j-p i k)
    (hz : ∀ i ∈ S, 0 ≤ z i) (b : ℝ) (hb : 0 ≤ b)
    (bias : ∀ i j, D.gap i j → 2*p i j-1 = b*D.pathBias S z i j) :
    (∑ i ∈ S, z i * D.outerMean S z i (score D r 1)) + cube S z (payment D r) ≤ 0 := by
  let f := paid D p r
  have u := cube_nonpos S z (cyclic f) hz (fun i _ j _ k _ ↦ local_paid h sub i j k)
  unfold cyclic at u
  rw [cube_add,cube_add,cube_rot S z f,cube_rot S z (fun i j k ↦ f j k i),
    cube_rot S z f] at u
  have v : cube S z f ≤ 0 := by linarith only [u]
  unfold f paid residual at v
  rw [cube_add,cube_sub,cube_add] at v
  rw [D.mean_total]
  linarith only [v,paths_nonpos D S z p hz b hb bias]

end

end CycleBound.Graph.Interpolation

namespace CycleBound.Graph.Placement
open CycleBound.Internal.Majority

variable {V : Type*} (π : Plan) (D : Graph V) (S : Finset V) (i : V)
local notation "𝟙" => (fun _ ↦ (1:ℚ))

/-- Price `a` on each arc and credit `b` for each hole. -/
def price (a b : ℚ) (j k : V) := (if D.edge j k then a else 0) - (if D.gap j k then b else 0)

/-- At unit masses and multiplier one this expected cost includes a fair placement of i, so
adding back sᵢ/2 recovers the outer cost 𝒞ᵢ of Appendix C.1. -/
def unitCost := plane S 𝟙 fun j k ↦ price D 1 1 j k*jointCross π D S i j k

/-- Counting the nonneighbors in Zᵢ by their indicators gives the incident hole count sᵢ needed
to recover the outer cost. -/
lemma free_card : ((free D S i).card : ℚ) = ∑ j ∈ S, if D.gap i j then (1:ℚ) else 0 := by
  simp [free]

/-- Marginals of the majority experiment before the pivot is moved. -/
lemma cast_marginals : Interpolation.Marginals D
    (fun i j ↦ ((D.pivotCenter S 𝟙 π.scale i j : ℚ) : ℝ))
    (fun i j k ↦ (jointCross π D S i j k : ℝ)) where
  self i := by simp [pivotCenter]
  rev i j := by
    have h : D.pivotCenter S 𝟙 π.scale j i = 1-D.pivotCenter S 𝟙 π.scale i j := by
      by_cases g : D.gap i j
      · simp only [pivotCenter,ite_eq_left g,ite_eq_left (D.flip g),D.pathBias_rev S 𝟙 i j,
          Internal.P]
        ring
      have h : ¬D.gap j i := fun e ↦ g (D.flip e)
      by_cases e : D.edge i j
      · simp [pivotCenter,g,h,e,D.asymm e]
      by_cases f : D.edge j i <;> norm_num [pivotCenter,g,h,e,f]
    exact_mod_cast h
  out i j e := by simp [pivotCenter,D.ng e,e]
  low i j k := by exact_mod_cast jointCross_nn π D S i j k
  high i j k := by
    have hz : ∀ x ∈ S, 0 ≤ (1:ℚ) := by simp
    have h : jointCross π D S i j k ≤ D.pivotCenter S 𝟙 π.scale i j := by
      rw [← jointCross_mean,← D.flankMean_const S 𝟙 i (D.pivotCenter S 𝟙 π.scale i j)]
      refine D.flankMean_mono S 𝟙 i hz _ _ fun e ↦ ?_
      have b (σ : ℚ) (hs : σ = 1 ∨ σ = -1) :=
        mul_le_of_le_one_right (D.flankProb_ok S 𝟙 π.scale i j hz e σ hs).lo
          (sub_le_self 1 (D.flankProb_ok S 𝟙 π.scale i k hz e σ hs).lo)
      have u := b 1 (Or.inl rfl)
      have v := b (-1) (Or.inr rfl)
      have m : (D.flankProb S 𝟙 π.scale i e 1 j+D.flankProb S 𝟙 π.scale i e (-1) j)/2 =
          D.pivotCenter S 𝟙 π.scale i j := by unfold flankProb; ring
      linarith only [u,v,m]
    exact_mod_cast h
  fixed i j k h := by rcases h with h | h <;> simp [jointCross,pivotCov,h]

/-- The unit path bias xᵢⱼ computed over the rationals agrees with its real value, so the same
placement law satisfies the real bias hypothesis. -/
lemma cast_bias (j : V) :
    ((D.pathBias S 𝟙 i j : ℚ) : ℝ) = D.pathBias S (fun _ ↦ (1:ℝ)) i j := by
  simp [pathBias,Internal.bias,middleMass]

/-- The payment bound in Proposition 13 says that at unit masses the sum over pivots of the
outer costs 𝒞ᵢ and the pair payments ℬᵢ is nonpositive. -/
theorem unit_balance :
    (∑ i ∈ S, (unitCost π D S i + (free D S i).card/2 +
      offSum (free D S i) (pay π D S i))) ≤ 0 := by
  have nn : 0 ≤ π.scale.biasSlope ℚ := by
    cases π <;> norm_num [Plan.scale,Scale.biasSlope,Scale.mu,Scale.lam,Scale.p,Scale.q]
  have h := Interpolation.paid_endpoint S (fun _ ↦ (1:ℝ)) (cast_marginals π D S)
    (fun i j k ↦ by exact_mod_cast jointCross_sub π D S i j k) (by simp)
    (π.scale.biasSlope ℚ : ℝ) (by exact_mod_cast nn) (fun i j g ↦ by
      have e : 2*D.pivotCenter S 𝟙 π.scale i j-1 = π.scale.biasSlope ℚ*D.pathBias S 𝟙 i j := by
        simp only [pivotCenter,ite_eq_left g,Internal.P]
        ring
      rw [← cast_bias]
      exact_mod_cast e)
  rw [cube_rows,← sum_add_distrib] at h
  rw [← Rat.cast_le (K := ℝ),Rat.cast_sum,Rat.cast_zero]
  refine (sum_congr rfl fun i _ ↦ ?_).trans_le h
  have off : offSum (free D S i) (pay π D S i) = ∑ j ∈ S, ∑ k ∈ S,
      if D.gap i j ∧ D.gap i k then pay π D S i j k else 0 := by
    simp only [offSum,free,sum_filter]
    refine sum_congr rfl fun j _ ↦ ?_
    by_cases g : D.gap i j
    · simp only [g,true_and,ite_true]
      refine sum_congr rfl fun k _ ↦ ?_
      by_cases e : j = k
      · subst k; simp [pay]
      simp [e]
    simp [g]
  rw [off,free_card,outerMean,D.incident_eq]
  simp only [unitCost,plane,price,pay,Interpolation.score,Interpolation.payment,one_mul,
    Rat.cast_add,Rat.cast_div,Rat.cast_sum,Rat.cast_mul,Rat.cast_sub,Rat.cast_one,Rat.cast_ofNat,
    apply_ite (Rat.cast : ℚ → ℝ),Rat.cast_zero]

end CycleBound.Graph.Placement
