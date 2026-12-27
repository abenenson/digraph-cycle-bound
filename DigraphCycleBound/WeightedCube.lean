module

public import DigraphCycleBound.Scalar

@[expose] public section

/-! This file proves the finite sum identities behind the product weights in Sections 3.3 and
3.4, including how to separate the diagonal of the square and collect all six orders of a
triple. Read Proof/PathLedger.lean next for the weighted path counts. -/

open Finset
open scoped Classical
noncomputable section
namespace CycleBound.Internal

variable {V K : Type*} [Field K] (S : Finset V) (z : V → K)

/-- The sum over ordered pairs in S weights each entry by the pair price zᵢzⱼ of Section 2.1. -/
def plane (u : V → V → K) := ∑ i ∈ S, ∑ j ∈ S, z i*z j*u i j

/-- The sum over ordered triples in S uses the product zᵢzⱼzₖ of Section 3.3 and includes
repeated vertices. -/
def cube (f : V → V → V → K) := ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, z i*z j*z k*f i j k

/-- Keeping i as pivot and adding the two orders of j and k collects the contribution of the
opposite pair. -/
def bothOrders (f : V → V → V → K) (i j k : V) := f i j k + f i k j

/-- Six positions, counted with multiplicity even on the diagonals. -/
def six (f : V → V → V → K) (i j k : V) :=
  bothOrders f i j k + bothOrders f j k i + bothOrders f k i j

/-- Reversing all ordered pairs preserves their total because the two endpoints have the same
product price in either order. -/
lemma plane_flip (u : V → V → K) : plane S z (fun i j ↦ u j i) = plane S z u := by
  unfold plane
  rw [sum_comm]
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring

variable (f g : V → V → V → K)

/-- Summing over the third vertex first collects its mass into the entry for each ordered pair. -/
lemma cube_plane : cube S z f = plane S z (fun i j ↦ ∑ k ∈ S, z k*f i j k) := by
  simp only [cube,plane,mul_sum,mul_assoc]

/-- Grouping by pivot writes the triple sum as a sum of pair totals weighted by the pivot mass
zᵢ. -/
lemma cube_rows :
    cube S z f = ∑ i ∈ S, z i*plane S z (f i) := by
  simp only [cube,plane,mul_sum,mul_assoc]

/-- Additivity lets the costs and payments in a triple sum be collected separately. -/
lemma cube_add : cube S z (fun i j k ↦ f i j k + g i j k) = cube S z f + cube S z g := by
  simp only [cube,mul_add,sum_add_distrib]

/-- Subtraction inside a triple sum removes the corresponding weighted total from the
accounting. -/
lemma cube_sub : cube S z (fun i j k ↦ f i j k - g i j k) = cube S z f - cube S z g := by
  simp only [cube,mul_sub,sum_sub_distrib]

/-- Rotating the indices preserves the product mass, so each of the three cyclic terms has the
same total over ordered triples. -/
lemma cube_rot : cube S z (fun i j k ↦ f j k i) = cube S z f := by
  unfold cube
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ by ring

/-- Interchanging the last two indices preserves the weighted sum, so including both orders at a
pivot doubles the total. -/
lemma cube_swap : cube S z (fun i j k ↦ f i k j) = cube S z f := by
  rw [cube_rows,cube_rows]
  exact sum_congr rfl fun i _ ↦ congrArg (z i * ·) (plane_flip S z (f i))

/-- Rotating the three vertices leaves their six-term sum unchanged and lets any vertex come
first. -/
lemma six_rot (i j k : V) : six f j k i = six f i j k := by unfold six; ring
/-- Swapping the last two vertices preserves the six-term sum and lets either order represent
the opposite pair. -/
lemma six_swap (i j k : V) : six f i k j = six f i j k := by unfold six bothOrders; ring

/-- Summing all six orders multiplies the original weighted total by six, with the same
multiplicity even for repeated vertices. -/
lemma cube_six : cube S z (six f) = 6*cube S z f := by
  have h : cube S z (bothOrders f) = 2*cube S z f := by
    unfold bothOrders
    rw [cube_add,cube_swap,two_mul]
  unfold six
  rw [cube_add,cube_add,cube_rot S z (bothOrders f),
    cube_rot S z (fun i j k ↦ bothOrders f j k i),cube_rot S z (bothOrders f),h]
  ring

/-- To isolate the cross terms in Section 3.3, offDiag drops exactly the entries with j equal to
k. -/
def offDiag (f : V → V → V → K) (i j k : V) := if j = k then 0 else f i j k

/-- Removing the diagonal subtracts the entries with weight zᵢzⱼ², the order of the masses used
before reversing holes to recover H. -/
lemma cube_off :
    cube S z (offDiag f) = cube S z f - ∑ i ∈ S, ∑ j ∈ S, z i*z j^2*f i j j := by
  simp only [cube,← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j hj ↦ ?_
  have e : z i*z j^2*f i j j = ∑ k ∈ S, if j = k then z i*z j*z k*f i j k else 0 := by
    rw [sum_ite_eq_of_mem S j _ hj]
    ring
  rw [e,← sum_sub_distrib]
  refine sum_congr rfl fun k _ ↦ ?_
  by_cases h : j = k <;> simp [offDiag,h]

/-- Collecting products with the same pivot turns the triple sum into a sum of squared weighted
row totals, as for Vᵢ²/gᵢ in Section 3.3. -/
lemma cube_square (μ : K) (a : V → V → K) (g : V → K) :
    cube S z (fun i j k ↦ μ*(a i j*a i k)/g i) =
      μ * ∑ i ∈ S, z i * (∑ j ∈ S, z j*a i j)^2/g i := by
  simp only [cube,sq,sum_mul,mul_sum,div_eq_mul_inv]
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ by ring

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- With nonnegative masses, a nonpositive contribution on each ordered triple gives a
nonpositive weighted total. -/
lemma cube_nonpos (hz : ∀ i ∈ S, 0 ≤ z i)
    (hf : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, f i j k ≤ 0) : cube S z f ≤ 0 :=
  sum_nonpos fun i hi ↦ sum_nonpos fun j hj ↦ sum_nonpos fun k hk ↦
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (mul_nonneg (hz i hi) (hz j hj)) (hz k hk))
      (hf i hi j hj k hk)

/-- With nonnegative masses, a nonnegative contribution on each ordered triple gives a
nonnegative weighted total. -/
lemma cube_nonneg (hz : ∀ i ∈ S, 0 ≤ z i)
    (hf : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, 0 ≤ f i j k) : 0 ≤ cube S z f :=
  sum_nonneg fun i hi ↦ sum_nonneg fun j hj ↦ sum_nonneg fun k hk ↦
    mul_nonneg (mul_nonneg (mul_nonneg (hz i hi) (hz j hj)) (hz k hk)) (hf i hi j hj k hk)
