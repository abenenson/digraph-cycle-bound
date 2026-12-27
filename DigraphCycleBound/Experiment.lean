module

public import DigraphCycleBound.Rounding

@[expose] public section

/-! This unit-count calculation follows Sections 3.1–3.2 from a uniform sample and a shared sign
to the expected cost of an ordered pair, keeping the pivot fair. It uses the separate rational
transfer constants. The unit versions of middleEntry, middleMass and sampleMass are mid, m and
g. Read Proof/FlankSample.lean next for sampling by product mass. -/

open Finset CycleBound.Internal.RationalTransfer
open scoped Classical
noncomputable section
namespace CycleBound.Graph
variable {V : Type*} (D : Graph V) (S : Finset V) (i j k : V)

/-- Every vertex counts once here. Average over the gᵢ equally likely pairs in 𝒢ᵢ, using the
dummy (i,i) when the set is empty. The weighted version is flankMean. -/
def avg (v : V × V → ℚ) :=
  if D.g S i = 0 then v (i,i) else (∑ p ∈ D.holes S i, v p)/D.g S i

/-- A term independent of the sample keeps its value under averaging, including on the dummy
draw. -/
lemma avg_const (z : ℚ) : D.avg S i (fun _ ↦ z) = z := by
  unfold avg
  split
  · rfl
  next h =>
    rw [sum_const,nsmul_eq_mul,div_eq_iff h]
    exact mul_comm _ _

/-- Averaging a difference term by term separates the subtracted hit terms in the product of two
amplitudes. -/
lemma avg_sub (v u : V × V → ℚ) :
    D.avg S i (fun p ↦ v p-u p) = D.avg S i v - D.avg S i u := by
  unfold avg
  split <;> simp [sum_sub_distrib,sub_div]

/-- Averaging a sum term by term separates the two individual hit indicators in avg_amp. -/
lemma avg_add (v u : V × V → ℚ) :
    D.avg S i (fun p ↦ v p+u p) = D.avg S i v + D.avg S i u := by
  unfold avg
  split <;> simp [sum_add_distrib,add_div]

/-- Factors independent of the sample, such as M(x)M(y) in avg_fluct, can be taken outside the
average. -/
lemma avg_scale (v : V × V → ℚ) (c : ℚ) :
    D.avg S i (fun p ↦ c*v p) = c*D.avg S i v := by
  unfold avg
  split
  · rfl
  rw [← mul_sum,mul_div_assoc]

/-- Averaging a sum over S one vertex at a time preserves the use of a single sample for the
whole sum. -/
lemma avg_sum (v : V × V → V → ℚ) :
    D.avg S i (fun p ↦ ∑ x ∈ S, v p x) = ∑ x ∈ S, D.avg S i (fun p ↦ v p x) := by
  by_cases e : D.g S i = 0
  · simp [avg,e]
  simp only [avg,ite_eq_right e]
  rw [sum_comm,sum_div]

/-- A strict lower bound valid for every pair also holds for the sample average, even when the
only draw is the dummy. -/
lemma avg_gt (v : V × V → ℚ) {c : ℚ} (hv : ∀ p, c < v p) : c < D.avg S i v := by
  unfold avg
  split
  · exact hv _
  next he =>
    have hp := (D.gn S i).lt_of_ne (Ne.symm he)
    rw [lt_div_iff₀ hp]
    have hn : (D.holes S i).Nonempty := card_pos.mp (by unfold g at hp; exact_mod_cast hp)
    have h := sum_lt_sum_of_nonempty hn (fun p _ ↦ hv p)
    rwa [sum_const,nsmul_eq_mul,mul_comm] at h

/-- This indicator tests whether the sampled pair lies in the rectangle ℛᵢⱼ, so that a path
through j runs back between the sampled ends. -/
def hit (p : V × V) : ℚ := if p ∈ D.rect S i j then 1 else 0

/-- Counting the samples in any subset of 𝒢ᵢ gives its probability, allowing the same
calculation for a single rectangle and for an intersection. -/
lemma avg_hit (A : Finset (V × V)) (ha : A ⊆ D.holes S i) :
    D.avg S i (fun p ↦ if p ∈ A then 1 else 0) = A.card / D.g S i := by
  unfold avg
  split
  next he =>
    have hn : (i,i) ∉ A := by
      intro h
      exact D.self i (mem_filter.mp (ha h)).2.1
    simp [hn,he]
  have hf : (D.holes S i).filter (· ∈ A) = A := by
    ext x; simp only [mem_filter,and_iff_right_iff_imp]; exact fun h ↦ ha h
  rw [← sum_filter,hf,sum_const,nsmul_eq_mul,mul_one]

/-- The signed amplitude cⱼ(ω) of Section 3.2 is a on a hit and −d on a miss. -/
def amp (p : V × V) := (a+d)*D.hit S i j p-d

/-- The two hit rates and the double-hit probability Jᵢ determine the mean product of the
amplitudes by separating two hits, one hit and no hits. -/
lemma avg_amp :
    D.avg S i (fun p ↦ D.amp S i j p * D.amp S i k p) =
    D.joint S i j k*a^2-(D.r S i j+D.r S i k-2*D.joint S i j k)*a*d+
    (1+D.joint S i j k-D.r S i j-D.r S i k)*d^2 := by
  have h1 : D.avg S i (D.hit S i j) = D.r S i j := D.avg_hit S i _ (D.rect_sub S i j)
  have h2 : D.avg S i (D.hit S i k) = D.r S i k := D.avg_hit S i _ (D.rect_sub S i k)
  have h3 : D.avg S i (fun p ↦ D.hit S i j p * D.hit S i k p) = D.joint S i j k := by
    have h := D.avg_hit S i (D.rect S i j ∩ D.rect S i k)
      (Subset.trans inter_subset_left (D.rect_sub S i j))
    rw [← show D.avg S i (fun p ↦ if p ∈ D.rect S i j ∩ D.rect S i k then 1 else 0) =
      D.joint S i j k from h]
    congr 1
    funext p
    by_cases hj : p ∈ D.rect S i j <;> simp [hit,hj]
  have e (p : V × V) : D.amp S i j p * D.amp S i k p =
      (a+d)^2*(D.hit S i j p*D.hit S i k p) -
      ((a+d)*d)*(D.hit S i j p+D.hit S i k p)+d^2 := by unfold amp; ring
  simp only [e,avg_add,avg_sub,avg_scale,avg_const,h1,h2,h3]
  ring

/-- Averaging over the sign gives right probability P(xᵢⱼ) for a nonneighbor with path bias q =
xᵢⱼ, zero for an in-neighbor, one for an out-neighbor and one half for the pivot. -/
def center := if D.gap i j then P (D.q S i j)
  else if D.edge i j then (1:ℚ) else if D.edge j i then 0 else 1/2

/-- For a nonneighbor, cⱼ(ω)M(xᵢⱼ) measures the difference between the right probabilities for
the two signs, and all other vertices have zero fluctuation. -/
def fluct (p : V × V) :=
  if D.gap i j then D.amp S i j p * (1-D.q S i j^2/2) else 0

/-- The conditional probability πⱼ of placing j on the right uses the same sample p = ω and sign
σ for all vertices. -/
def prob (p : V × V) (σ : ℚ) (j : V) :=
  D.center S i j + σ*D.fluct S i j p/2

/-- Either value of the shared sign gives a valid right probability for every vertex, whether
its side is forced or free. -/
lemma prob_ok (p : V × V) (σ : ℚ) (hs : σ = 1 ∨ σ = -1) :
    UnitFrac (D.prob S i p σ j) := by
  unfold prob center fluct
  by_cases e : D.gap i j
  · simp only [ite_eq_left e,← mul_assoc]
    apply legal (D.q2 S i j)
    all_goals unfold amp hit a d
    all_goals rcases hs with rfl | rfl <;> split <;> norm_num
  simp only [ite_eq_right e,mul_zero,zero_div,add_zero]
  split_ifs <;> constructor <;> norm_num

/-- For two nonneighbors this is Γᵢ of Section 3.2, four times the correction subtracted from
the right-left probability in equation (11), and it vanishes if either vertex is outside Zᵢ. -/
def cov := if D.gap i j ∧ D.gap i k then
    corr (D.r S i j) (D.r S i k) (D.joint S i j k) (D.q S i j) (D.q S i k) else 0

/-- Averaging the product of both fluctuations on the same sample recovers Γᵢ for two
nonneighbors and zero otherwise. -/
lemma avg_fluct :
    D.avg S i (fun p ↦ D.fluct S i j p*D.fluct S i k p) = D.cov S i j k := by
  by_cases hj : D.gap i j
  · by_cases hk : D.gap i k
    · have e (p : V × V) : D.fluct S i j p*D.fluct S i k p =
          U (D.q S i j) (D.q S i k)*(D.amp S i j p*D.amp S i k p) := by
        simp only [fluct,ite_eq_left hj,ite_eq_left hk,U]
        ring
      simp only [e,avg_scale,avg_amp,cov,ite_eq_left (And.intro hj hk),corr]
      ring
    simp [fluct,cov,hk,avg_const]
  simp [fluct,cov,hj,avg_const]

/-- The ordered pair (j,k) contributes its cost coefficient times the probability that j goes
right and k goes left, using the shared-sign correction of equation (11). -/
def score := D.coeff j k * (D.center S i j*(1-D.center S i k)-D.cov S i j k/4)
