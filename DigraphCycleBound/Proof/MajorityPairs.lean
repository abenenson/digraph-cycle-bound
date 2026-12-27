module

public import DigraphCycleBound.Proof.MajorityEndpoint

@[expose] public section

/-! For Proposition 13 in Appendix C.1, separated pairs bound the minority of the pivot’s
nonneighbors and allow the same rounding as the cut cost. Read MajorityAccounting.lean next for
the sum of costs and payments over pivots. -/

open Finset CycleBound.Internal CycleBound.Internal.Majority
open scoped Classical
noncomputable section
namespace CycleBound.Graph.Placement

variable {V : Type*} (A : Finset V) (p : V → ℚ)

/-- Ordered off-diagonal sum over the free vertices. -/
def offSum (f : V → V → ℚ) := ∑ j ∈ A, ∑ k ∈ A, if j = k then 0 else f j k

/-- With right probabilities p on the free vertices, this is the conditional mean of RL in
Appendix C.1, counting each separated pair once with its right vertex first. -/
def sep := offSum A fun j k ↦ p j*(1-p k)

/-- Omitting equal pairs makes the separation count affine in each probability, so it can be
rounded together with the cut cost. -/
lemma sep_affine (i : V) :
    sep A p = (1-p i)*sep A (Function.update p i 0) + p i*sep A (Function.update p i 1) := by
  simp only [sep,offSum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ ?_
  by_cases c : j = k
  · simp [c]
  by_cases a : j = i
  · subst j
    simp only [ite_eq_right c,Function.update_self,Function.update_of_ne (Ne.symm c)]
    ring
  by_cases b : k = i
  · subst k
    simp only [ite_eq_right a,Function.update_self,Function.update_of_ne a]
    ring
  simp only [ite_eq_right c,Function.update_of_ne a,Function.update_of_ne b]
  ring

/-- After rounding, the minority bound RL/K gives a lower bound on the extra |Y|/2 incident
holes separated by placing the pivot opposite the majority. -/
lemma sep_binary (bits : ∀ i ∈ A, p i = 0 ∨ p i = 1) :
    (A.card : ℚ)/2 - sep A p / halfUp A.card ≤ |Majority.total A p|/2 := by
  let R := A.filter fun j ↦ p j = 1
  let L := A.filter fun j ↦ p j ≠ 1
  have size : R.card + L.card = A.card := card_filter_add_card_filter_not (fun j ↦ p j = 1)
  have r : ∑ j ∈ A, p j = (R.card : ℚ) := by
    have u : (R.card : ℚ) = ∑ _ ∈ R, (1:ℚ) := by simp
    rw [u,show R = A.filter (fun j ↦ p j = 1) from rfl,sum_filter]
    refine sum_congr rfl fun j hj ↦ ?_
    rcases bits j hj with a | a <;> simp [a]
  have l : ∑ j ∈ A, (1-p j) = (L.card : ℚ) := by
    have u : (L.card : ℚ) = ∑ _ ∈ L, (1:ℚ) := by simp
    rw [u,show L = A.filter (fun j ↦ p j ≠ 1) from rfl,sum_filter]
    refine sum_congr rfl fun j hj ↦ ?_
    rcases bits j hj with a | a <;> simp [a]
  have e : sep A p = (R.card : ℚ)*L.card := by
    rw [← r,← l,sum_mul]
    refine sum_congr rfl fun j hj ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    by_cases h : j = k
    · subst k
      rcases bits j hj with a | a <;> simp [a]
    simp [h]
  have t : Majority.total A p = (R.card : ℚ) - L.card := by
    rw [← r,← l,← sum_sub_distrib]
    exact sum_congr rfl fun j _ ↦ by unfold Majority.sign; ring
  rw [t,e,← size,Nat.cast_add]
  exact minority_le _ _

variable (π : Plan) (D : Graph V) (S : Finset V) (i : V)
local notation "𝟙" => (fun _ ↦ (1:ℚ))

/-- Each ordered crossing probability is nonnegative, so dividing a hole’s full separation
probability by K ≥ 1 cannot increase its charge. -/
lemma jointCross_nn (j k : V) : 0 ≤ jointCross π D S i j k := by
  have hz : ∀ x ∈ S, 0 ≤ (1:ℚ) := by simp
  have h (e : V × V) (σ : ℚ) (hs : σ = 1 ∨ σ = -1) :
      0 ≤ D.flankProb S 𝟙 π.scale i e σ j * (1-D.flankProb S 𝟙 π.scale i e σ k) :=
    mul_nonneg (D.flankProb_ok S 𝟙 π.scale i j hz e σ hs).lo
      (sub_nonneg.mpr (D.flankProb_ok S 𝟙 π.scale i k hz e σ hs).hi)
  rw [← jointCross_mean,← D.flankMean_const S 𝟙 i 0]
  exact D.flankMean_mono S 𝟙 i hz _ _ fun e ↦
    div_nonneg (add_nonneg (h e 1 (Or.inl rfl)) (h e (-1) (Or.inr rfl))) (by norm_num)

/-- In the payment sum ℬᵢ of Appendix C.1, an arc j → k pays 1 − X′ in its own direction and a
hole pays X and X′ in its two orders. -/
def pay (j k : V) :=
  if D.edge j k then 1-jointCross π D S i k j
  else if D.gap j k then jointCross π D S i j k else 0

/-- For two distinct free vertices among s, their payment covers the separation probability
divided by K up to a shortfall of at most 2/(5(s − 1)). -/
lemma pair_budget (j k : V) (hj : j ∈ free D S i) (hk : k ∈ free D S i) (ne : j ≠ k) :
    let s := (free D S i).card
    (jointCross π D S i j k + jointCross π D S i k j)/halfUp s ≤
      pay π D S i j k + pay π D S i k j + 2/(5*((s : ℚ)-1)) := by
  intro s
  have hs : 2 ≤ s := one_lt_card.mpr ⟨j,hj,k,hk,ne⟩
  obtain ⟨a,b⟩ := free_limits π D S i j k (mem_filter.mp hj).2 (mem_filter.mp hk).2
  by_cases e : D.edge j k
  · simp only [pay,e,D.asymm e,D.gn' e,ite_false,ite_true]
    linarith only [arc_budget s hs _ _ a b]
  by_cases f : D.edge k j
  · obtain ⟨a',b'⟩ := free_limits π D S i k j (mem_filter.mp hk).2 (mem_filter.mp hj).2
    simp only [pay,e,f,D.gn' f,ite_false,ite_true]
    rw [add_comm (jointCross π D S i j k)]
    linarith only [arc_budget s hs _ _ a' b']
  have g : D.gap j k := ⟨ne,e,f⟩
  simp only [pay,e,f,g,D.flip g,ite_false,ite_true]
  have hh : 1 ≤ halfUp s := by
    unfold halfUp
    exact_mod_cast (show 1 ≤ (s+1)/2 by omega)
  have hq : (2:ℚ) ≤ s := by exact_mod_cast hs
  exact (div_le_self (add_nonneg (jointCross_nn π D S i j k)
    (jointCross_nn π D S i k j)) hh).trans
    (le_add_of_nonneg_right (div_nonneg (by norm_num)
      (mul_nonneg (by norm_num) (by linarith only [hq]))))

/-- Summing the shortfall allowance over ordered pairs costs at most 2s/5 before removing the
double count. -/
lemma allowance :
    offSum A (fun _ _ ↦ 2/(5*((A.card : ℚ)-1))) ≤ 2*(A.card : ℚ)/5 := by
  let d := 2/(5*((A.card : ℚ)-1))
  have row (j) (hj : j ∈ A) : (∑ k ∈ A, if j = k then 0 else d) ≤ 2/5 := by
    rw [← sum_erase_add _ _ hj,ite_eq_left rfl,add_zero]
    have e : (∑ k ∈ A.erase j, if j = k then 0 else d) = ∑ _ ∈ A.erase j, d :=
      sum_congr rfl fun _ hk ↦ ite_eq_right (mem_erase.mp hk).1.symm
    rw [e,sum_const,nsmul_eq_mul,card_erase_of_mem hj,Nat.cast_sub (card_pos.mpr ⟨j,hj⟩),
      Nat.cast_one]
    unfold d
    by_cases h : (A.card : ℚ)-1 = 0
    · norm_num [h]
    exact le_of_eq (by field_simp)
  apply (sum_le_sum row).trans
  rw [sum_const,nsmul_eq_mul]
  exact le_of_eq (by ring)

/-- In Proposition 13 the payments ℬᵢ plus s/5 cover the expected number of separated pairs
divided by K = ⌈s/2⌉. -/
theorem total_budget :
    let A := free D S i
    offSum A (jointCross π D S i) / halfUp A.card ≤ offSum A (pay π D S i) + A.card/5 := by
  intro A
  let f := jointCross π D S i
  let g := pay π D S i
  let d := 2/(5*((A.card : ℚ)-1))
  have b : offSum A f/halfUp A.card + offSum A (fun j k ↦ f k j)/halfUp A.card ≤
      offSum A g + offSum A (fun j k ↦ g k j) + offSum A (fun _ _ ↦ d) := by
    simp only [offSum,sum_div,← sum_add_distrib]
    refine sum_le_sum fun j hj ↦ sum_le_sum fun k hk ↦ ?_
    by_cases e : j = k
    · simp [e]
    simp only [ite_eq_right e,← add_div]
    exact pair_budget π D S i j k hj hk e
  have swap (u : V → V → ℚ) : offSum A (fun j k ↦ u k j) = offSum A u := by
    unfold offSum
    rw [sum_comm]
    exact sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ if_congr eq_comm rfl rfl
  rw [swap f,swap g] at b
  change offSum A f/halfUp A.card ≤ offSum A g + A.card/5
  unfold d at b
  linarith only [b,allowance A]

/-- Average the off-diagonal count using the same sample and sign as for the cost. -/
lemma sep_mean :
    let f := fun e σ ↦ sep (free D S i) (D.flankProb S 𝟙 π.scale i e σ)
    D.flankMean S 𝟙 i (fun e ↦ (f e 1 + f e (-1))/2) =
      offSum (free D S i) (jointCross π D S i) := by
  intro f
  have swap (g : V × V → V → ℚ) :
      D.flankMean S 𝟙 i (fun e ↦ ∑ j ∈ free D S i, g e j) =
        ∑ j ∈ free D S i, D.flankMean S 𝟙 i (fun e ↦ g e j) := by
    simp only [free,sum_filter,flankMean_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    by_cases h : D.gap i j <;> simp [h,flankMean_const]
  simp only [f,sep,offSum,← sum_add_distrib,sum_div,swap]
  refine sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ ?_
  by_cases h : j = k
  · simp [h,flankMean_const]
  simp only [ite_eq_right h]
  exact jointCross_mean π D S i j k

end CycleBound.Graph.Placement
