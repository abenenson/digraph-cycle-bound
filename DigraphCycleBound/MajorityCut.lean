module

public import DigraphCycleBound.FlankEstimate
public import DigraphCycleBound.MajorityMoments

@[expose] public section

/-! Appendix C proves the cut in Theorem 1 by placing the pivot opposite the majority of its
nonneighbors after rounding. This gives both majority entries of Proposition 12, with numerators
109 and 53. Read MajorityInterval.lean next for cuts at intermediate slopes. -/

open Finset
open scoped Classical
noncomputable section
namespace CycleBound.Graph
open CycleBound.Internal CycleBound.Internal.Majority

variable {V : Type*} (D : Graph V) (S : Finset V)

local notation "𝟙" => (fun _ ↦ (1:ℚ))

namespace Placement

variable (τ : Scale) (π : Plan) (i j : V)

/-- The set Zᵢ consists of the nonneighbors of i in S whose sides the arcs at i leave undecided. -/
def free := S.filter (D.gap i)

/-- Extending the outer sum in equation (14) to include the pivot gives the expected full cost
λe − u at unit prices for independent right probabilities p. -/
def cost (p : V → ℚ) := D.productCost S 𝟙 τ p

/-- With the neighbors forced to their sides, changing the pivot’s right probability from one
half to b changes the cost by (b − 1/2) times the expected excess of right over left
nonneighbors. -/
lemma move (hi : i ∈ S) (p : V → ℚ) (hp : p i = 1/2)
    (hl : ∀ j, D.edge j i → p j = 0) (hr : ∀ j, D.edge i j → p j = 1) (b : ℚ) :
    cost D S τ (Function.update p i b) =
      cost D S τ p + (b-1/2)*Majority.total (free D S i) p := by
  let f (q : V → ℚ) (x y : V) :=
    D.pivotCoeff τ x y * (q x * (1-q y))
  have peel (q : V → ℚ) : cost D S τ q =
      (∑ x ∈ S.erase i, ∑ y ∈ S.erase i, f q x y) + ∑ x ∈ S, (f q i x + f q x i) := by
    simpa only [cost,productCost,plane,one_mul,f] using
      peel_field S i hi (f q) (by simp [f,pivot_self])
  have fixed : (∑ x ∈ S.erase i, ∑ y ∈ S.erase i, f (Function.update p i b) x y) =
      ∑ x ∈ S.erase i, ∑ y ∈ S.erase i, f p x y := by
    refine sum_congr rfl fun x hx ↦ sum_congr rfl fun y hy ↦ ?_
    unfold f
    rw [Function.update_of_ne (mem_erase.mp hx).1,Function.update_of_ne (mem_erase.mp hy).1]
  rw [peel,peel,fixed,add_assoc,Majority.total,free,sum_filter,mul_sum,← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun x _ ↦ ?_
  by_cases h : x = i
  · simp [f,h,pivot_self]
  simp only [f,Function.update_self,Function.update_of_ne h,hp,pivotCoeff,Majority.sign]
  by_cases g : D.gap i x
  · simp only [ite_eq_left g,ite_eq_left (D.flip g),ite_eq_right g.2.1,ite_eq_right g.2.2]
    ring
  have g' : ¬D.gap x i := fun e ↦ g (D.flip e)
  by_cases a : D.edge i x
  · simp [g,g',a,D.asymm a,hr x a]
  by_cases a' : D.edge x i
  · simp [g,g',a,a',hl x a']
  simp [g,g',a,a']

/-- A negative strict lower bound for proper cut costs also holds for every binary assignment
because an empty side gives cost zero. -/
lemma binary_gt {c : ℚ} (hc : c < 0)
    (bad : ∀ L T, Proper S L T → c < τ.lam ℚ*D.edges T L-D.missing T L)
    (r : V → ℚ) (bits : ∀ x ∈ S, r x = 0 ∨ r x = 1) : c < cost D S τ r := by
  rw [cost,D.product_binary S 𝟙 τ r bits]
  let L := S.filter fun x ↦ r x = 0
  let T := S.filter fun x ↦ r x = 1
  change c < D.outerCost 𝟙 τ L T
  by_cases hl : L = ∅
  · simpa [hl,outerCost,prodEdges,prodHoles] using hc
  by_cases ht : T = ∅
  · simpa [ht,outerCost,prodEdges,prodHoles] using hc
  have hd : Disjoint L T := disjoint_left.mpr fun _ a b ↦
    zero_ne_one ((mem_filter.mp a).2.symm.trans (mem_filter.mp b).2)
  have hu : L ∪ T = S := by
    ext x
    simp only [L,T,mem_union,mem_filter,← and_or_left]
    exact and_iff_left_of_imp (bits x)
  have le := bad L T ⟨nonempty_iff_ne_empty.mpr hl,nonempty_iff_ne_empty.mpr ht,hd,hu⟩
  simpa only [outerCost,prodEdges,prodHoles,one_mul,edges,missing] using le

/-- Averaging the pivot bounds gives a proper cut saving δγ/n in λe − u, with a separate
zero-cost cut when there are no holes. -/
lemma extract (hn : 2 ≤ S.card) (δ : ℚ) (hδ : 0 < δ) (f : V → ℚ)
    (upper : (∑ i ∈ S, f i) ≤ -δ*D.gamma S)
    (lower : ∀ i ∈ S, ∀ {c : ℚ}, c < 0 →
      (∀ L T, Proper S L T → c < τ.lam ℚ*D.edges T L-D.missing T L) → c < f i) :
    ∃ L T, Proper S L T ∧
      τ.lam ℚ*(S.card : ℚ)*D.edges T L + δ*D.gamma S ≤ (S.card : ℚ)*D.missing T L := by
  by_cases hg : 0 < D.gamma S
  · have hpos : 0 < (S.card : ℚ) := by exact_mod_cast (show 0 < S.card by omega)
    let c := -δ*D.gamma S / S.card
    have hc : c < 0 := div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos hδ) hg) hpos
    by_contra! bad
    have b (L T) (hp : Proper S L T) : c < τ.lam ℚ*D.edges T L-D.missing T L := by
      unfold c
      rw [div_lt_iff₀ hpos]
      linarith only [bad L T hp]
    have h := sum_lt_sum_of_nonempty (card_pos.mp (show 0 < S.card by omega))
      (fun i hi ↦ lower i hi hc b)
    rw [sum_const,nsmul_eq_mul] at h
    have he : (S.card : ℚ)*c = -δ*D.gamma S := by unfold c; field_simp
    exact (not_lt_of_ge upper) (he ▸ h)
  have hz : D.gamma S = 0 :=
    le_antisymm (le_of_not_gt hg) (div_nonneg (D.missing_nn S S) (by norm_num))
  obtain ⟨L,T,hp,he,hm⟩ := D.cut_zero S hn hz
  exact ⟨L,T,hp,by simp [hz,he,hm]⟩

/-- For a fixed sample and sign, a nonneighbor with right probability t contributes its signed
mean σyⱼ and variance vⱼ, each with its Appendix C weight, to the lower bound on the majority
gain. -/
def bonus (s σ t : ℚ) := majorSlope π s*σ*Majority.sign t + majorWeight π s*Majority.spread t

/-- For sample e and sign σ, subtract the nonneighbors’ bonuses from the conditional cost with
the pivot still fair to bound the cost attainable by joint rounding. -/
def draw (e : V × V) (σ : ℚ) :=
  let p := D.flankProb S 𝟙 π.scale i e σ
  cost D S π.scale p - ∑ j ∈ free D S i, bonus π (free D S i).card σ (p j)

/-- Rounding the nonneighbors and then placing i opposite their majority shows that each draw
stays above any negative strict lower bound for proper cut costs. -/
lemma draw_gt (hi : i ∈ S) {c : ℚ} (hc : c < 0)
    (bad : ∀ L T, Proper S L T → c < π.scale.lam ℚ*D.edges T L-D.missing T L)
    (e : V × V) (σ : ℚ) (hs : σ = 1 ∨ σ = -1) : c < draw D S π i e σ := by
  let p := D.flankProb S 𝟙 π.scale i e σ
  let A := free D S i
  obtain ⟨q,hb,hf,h⟩ := realize π A p (cost D S π.scale)
    (fun j _ ↦ D.product_affine S 𝟙 π.scale j)
    (fun j ↦ D.flankProb_ok S 𝟙 π.scale i j (by intros; norm_num) e σ hs) σ hs
  have fixed (j : V) (g : ¬D.gap i j) : q j =
      if D.edge i j then 1 else if D.edge j i then 0 else 1/2 := by
    rw [hf j (by simp [A,free,g])]
    simp [p,flankProb,pivotCenter,flankDelta,g]
  have fair : q i = 1/2 := by simp [fixed i (D.self i)]
  have left (x) (a : D.edge x i) : q x = 0 := by
    rw [fixed x (fun u ↦ u.2.2 a),ite_eq_right (D.asymm a),ite_eq_left a]
  have right (x) (a : D.edge i x) : q x = 1 := by
    rw [fixed x (fun u ↦ u.2.1 a),ite_eq_left a]
  let b : ℚ := if 0 ≤ Majority.total A q then 0 else 1
  let r := Function.update q i b
  have bits : ∀ x ∈ S, r x = 0 ∨ r x = 1 := by
    intro x hx
    by_cases hxi : x = i
    · simp only [r,hxi,Function.update_self,b]; split <;> simp
    rw [show r x = q x from Function.update_of_ne hxi _ _]
    by_cases a : D.edge i x
    · exact Or.inr (right x a)
    by_cases a' : D.edge x i
    · exact Or.inl (left x a')
    exact hb x (mem_filter.mpr ⟨hx,Ne.symm hxi,a,a'⟩)
  have moved : cost D S π.scale r = cost D S π.scale q - |Majority.total A q|/2 := by
    rw [show cost D S π.scale r = _ from move D S π.scale i hi q fair left right b]
    change cost D S π.scale q + (b-1/2)*Majority.total A q = _
    unfold b
    split
    next a => rw [abs_of_nonneg a]; ring
    next a => rw [abs_of_neg (lt_of_not_ge a)]; ring
  have lower := binary_gt D S π.scale hc bad r bits
  rw [moved] at lower
  simpa only [draw,bonus,sum_add_distrib,← mul_sum,noise,Majority.total,p,A] using lower.trans_le h

/-- For s nonneighbors, hit rate r and path bias x, this is one nonneighbor’s mean bonus over
the sample and sign, beyond the fair half-hole credit. -/
def credit (s r x : ℚ) :=
  (π.scale.mu ℚ+Majority.extra π s)*(r-offset)*Majority.modulation x +
  majorWeight π s*(1-(π.scale.biasSlope ℚ)^2*x^2-
    (Majority.miss^2+(Majority.hit^2-Majority.miss^2)*r)*Majority.modulation x^2)

/-- Compute the expectation of a single bonus using the same sample
that determines the joint cost. -/
lemma bonus_mean (s : ℚ) (g : D.gap i j) :
    D.flankMean S 𝟙 i (fun e ↦
      (bonus π s 1 (D.flankProb S 𝟙 π.scale i e 1 j) +
       bonus π s (-1) (D.flankProb S 𝟙 π.scale i e (-1) j))/2) =
      credit π s (D.hitRate S 𝟙 i j) (D.pathBias S 𝟙 i j) := by
  let x := D.pathBias S 𝟙 i j
  have point (e : V × V) :
      (bonus π s 1 (D.flankProb S 𝟙 π.scale i e 1 j) +
       bonus π s (-1) (D.flankProb S 𝟙 π.scale i e (-1) j))/2 =
      credit π s 0 x + (credit π s 1 x - credit π s 0 x)*D.flankHit S i j ℚ e := by
    change _ = credit π s 0 (D.pathBias S 𝟙 i j) + _
    cases π <;>
      simp only [Plan.scale,bonus,flankProb,pivotCenter,flankDelta,ite_eq_left g,flankAmp,Internal.P,
      Majority.spread,Majority.sign,credit,x,Majority.modulation,majorSlope,
      offset,Majority.hit,Majority.miss,
      Scale.a,Scale.d,flankHit] <;>
      split <;> ring
  simp only [point,flankMean_add,flankMean_const,flankMean_scale,flankMean_hit]
  unfold credit x
  ring

/-- The bound for pivot i averages the fair cut cost and subtracts the mean majority bonuses for
all j in Zᵢ. -/
def row :=
  plane S 𝟙 (D.pivotScore S 𝟙 π.scale (D.flankJoint S 𝟙) i) -
    ∑ j ∈ free D S i, credit π (free D S i).card (D.hitRate S 𝟙 i j) (D.pathBias S 𝟙 i j)

/-- Averaging draw_gt over both signs and the shared sample preserves the strict lower bound
needed by extract. -/
lemma row_gt (hi : i ∈ S) {c : ℚ} (hc : c < 0)
    (bad : ∀ L T, Proper S L T → c < π.scale.lam ℚ*D.edges T L-D.missing T L) :
    c < row D S π i := by
  have h := D.flankMean_gt S 𝟙 i (by intros; norm_num)
    (fun e ↦ (draw D S π i e 1 + draw D S π i e (-1))/2) (c := c)
    (fun e ↦ by
      linarith only [draw_gt D S π i hi hc bad e 1 (Or.inl rfl),
        draw_gt D S π i hi hc bad e (-1) (Or.inr rfl)])
  have splitCost (a b c d : ℚ) : (a-b+(c-d))/2 = (a+c)/2-(b+d)/2 := by ring
  simp only [draw,cost,splitCost,flankMean_sub,flankMean_cost,← sum_add_distrib,sum_div] at h
  have swap (f : V × V → V → ℚ) :
      D.flankMean S 𝟙 i (fun e ↦ ∑ j ∈ free D S i, f e j) =
        ∑ j ∈ free D S i, D.flankMean S 𝟙 i (fun e ↦ f e j) := by
    simp only [free,sum_filter,flankMean_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    by_cases g : D.gap i j <;> simp [g,flankMean_const]
  rw [swap] at h
  unfold row
  exact h.trans_eq (congrArg (_ - ·) (sum_congr rfl fun j hj ↦
    bonus_mean D S π i j _ (mem_filter.mp hj).2))

/-- For the ordered hole ij, start with the diagonal term of equation (28) and deduct the miss
margin, the fair half-hole credit and the mean majority bonus. -/
def chargeAt :=
  if D.gap i j then
    π.scale.mu ℚ*Internal.R π.scale (D.hitRate S 𝟙 i j) (D.hitRate S 𝟙 j i) *
      (1-D.pathBias S 𝟙 i j ^ 2) - 1/2 -
    ((free D S i).card-1 : ℚ)*π.scale.fee ℚ/2*(1-D.hitRate S 𝟙 i j) -
    credit π (free D S i).card (D.hitRate S 𝟙 i j) (D.pathBias S 𝟙 i j)
  else 0

/-- Each j in Zᵢ has sᵢ − 1 partners k in Zᵢ, giving the multiplicity of its miss term in
equation (28). -/
lemma fee (hj : j ∈ S) :
    (∑ k ∈ S, D.feeEntry S 𝟙 π.scale i j k) =
      if D.gap i j then ((free D S i).card-1 : ℚ)*π.scale.fee ℚ/2*(1-D.hitRate S 𝟙 i j) else 0 := by
  by_cases g : D.gap i j
  · have hj' : j ∈ free D S i := mem_filter.mpr ⟨hj,g⟩
    have eq : S.filter (fun k ↦ D.gap i j ∧ D.gap i k ∧ j ≠ k) = (free D S i).erase j := by
      ext k
      simp only [free,mem_filter,mem_erase,g,true_and]
      exact ⟨fun h ↦ ⟨h.2.2.symm,h.1,h.2.1⟩,fun h ↦ ⟨h.2.1,h.2.2,h.1.symm⟩⟩
    rw [ite_eq_left g]
    simp only [feeEntry,← sum_filter,eq,sum_const,nsmul_eq_mul]
    have count : (((free D S i).erase j).card : ℚ) = (free D S i).card-1 := by
      rw [card_erase_of_mem hj',Nat.cast_sub (card_pos.mpr ⟨j,hj'⟩),Nat.cast_one]
    rw [count]
    ring
  simp [feeEntry,g]

/-- Applying equation (28) and subtracting the incident credits bounds the sum of the pivot
costs after bonuses by the sum of the ordered-hole charges. -/
theorem accounting : (∑ i ∈ S, row D S π i) ≤ ∑ i ∈ S, ∑ j ∈ S, chargeAt D S π i j := by
  have hz : ∀ x ∈ S, 0 ≤ (1:ℚ) := by intros; norm_num
  have a := D.sampled_inputs S 𝟙 π.scale hz
  have h := D.mean_le_diagonal S 𝟙 π.scale (D.pivotScore S 𝟙 π.scale (D.flankJoint S 𝟙))
    hz (fun i hi j hj k hk ↦ D.pivot_nonpos S 𝟙 π.scale (D.flankJoint S 𝟙) i j k hz a hi hj hk)
  simp only [cube,diagonalTotal,outerMean,incident_eq,one_pow,one_mul,sum_add_distrib] at h
  have eq : (∑ i ∈ S, ∑ j ∈ S, chargeAt D S π i j) =
      (∑ i ∈ S, ∑ j ∈ S, D.squareEntry S 𝟙 π.scale i j j) -
      (∑ i ∈ S, (∑ j ∈ S, if D.gap i j then (1:ℚ) else 0)/2) -
      (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, D.feeEntry S 𝟙 π.scale i j k) -
      ∑ i ∈ S, ∑ j ∈ free D S i,
        credit π (free D S i).card (D.hitRate S 𝟙 i j) (D.pathBias S 𝟙 i j) := by
    simp only [free,sum_filter,sum_div,← sum_sub_distrib]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j hj ↦ ?_
    rw [fee D S π i j hj]
    by_cases g : D.gap i j
    · rw [D.diagonal_exact S 𝟙 π.scale i j hz g]
      simp only [chargeAt,ite_eq_left g,free]
    simp [chargeAt,g,squareEntry,weightedPart]
  rw [eq]
  simp only [row,sum_sub_distrib]
  linarith only [h]

/-- Combining the charges for ij and ji uses the opposite path biases and the two gains G to
secure the target saving once per hole. -/
lemma pair (hi : i ∈ S) (hj : j ∈ S) :
    chargeAt D S π i j + chargeAt D S π j i ≤
      if D.gap i j then -π.target else 0 := by
  by_cases g : D.gap i j
  · have hz : ∀ x ∈ S, 0 ≤ (1:ℚ) := by intros; norm_num
    have hx := (Internal.path_id π.scale (D.middle_nn S 𝟙 i j hz) (D.middle_nn S 𝟙 j i hz)).1
    change D.pathBias S 𝟙 i j ^ 2 ≤ 1 at hx
    have hr := D.hitRate_bounds S 𝟙 i j hz
    have ht := D.hitRate_bounds S 𝟙 j i hz
    have hs : 1 ≤ ((free D S i).card : ℚ) := by
      exact_mod_cast card_pos.mpr (show (free D S i).Nonempty from ⟨j,mem_filter.mpr ⟨hj,g⟩⟩)
    have hs' : 1 ≤ ((free D S j).card : ℚ) := by
      exact_mod_cast card_pos.mpr (show (free D S j).Nonempty from ⟨i,mem_filter.mpr ⟨hi,D.flip g⟩⟩)
    simp only [chargeAt,ite_eq_left g,ite_eq_left (D.flip g),credit,D.pathBias_rev S 𝟙 i j,
      neg_sq,Majority.modulation]
    have p := pairedAt π.scale hr ht hx
    rw [show Majority.center π.scale = offset by cases π <;> rfl] at p
    have e := per_gap π hs hr hx
    have e' := per_gap π hs' ht hx
    unfold Majority.modulation at p e e'
    linarith only [p,e,e',numerator π]
  simp [chargeAt,g,show ¬ D.gap j i from fun u ↦ g (D.flip u)]

/-- Summing the paired charges counts each of the γ holes once and bounds the total of the pivot
rows by −cγ/p. -/
theorem aggregate : (∑ i ∈ S, row D S π i) ≤ -π.target*D.gamma S := by
  apply (accounting D S π).trans
  have h := sum_le_sum (s := S) fun i hi ↦ sum_le_sum (s := S) fun j hj ↦ pair D S π i j hi hj
  have swap : (∑ i ∈ S, ∑ j ∈ S, chargeAt D S π j i) = ∑ i ∈ S, ∑ j ∈ S, chargeAt D S π i j :=
    sum_comm
  have eq : (∑ i ∈ S, ∑ j ∈ S, if D.gap i j then -π.target else 0) =
      -π.target*D.missing S S := by simp only [missing,mul_sum,mul_ite,mul_one,mul_zero]
  rw [eq] at h
  simp only [sum_add_distrib,swap] at h
  unfold gamma
  linarith only [h]

/-- For either majority plan in Proposition 12, averaging over pivots gives a proper unit cut on
at least two vertices with saving cγ/(pn) in λe − u. -/
theorem majority (hn : 2 ≤ S.card) :
    ∃ L T, Proper S L T ∧
      π.scale.lam ℚ*(S.card : ℚ)*D.edges T L + π.target*D.gamma S ≤
        (S.card : ℚ)*D.missing T L :=
  extract D S π.scale hn π.target (by cases π <;> norm_num [Plan.target])
    (row D S π) (aggregate D S π) (fun i hi ↦ row_gt D S π i hi)

end Placement

/-- Theorem 1, equation (1), gives a proper cut on n ≥ 2 vertices whose backward arc count falls
at least 109γ/(246n) below 173/246 times the number of crossing holes. -/
theorem primary_majority_cut (hn : 2 ≤ S.card) :
    ∃ L T, Proper S L T ∧
      246*(S.card : ℚ)*D.edges T L + 109*D.gamma S ≤ 173*(S.card : ℚ)*D.missing T L := by
  obtain ⟨L,T,hp,h⟩ := Placement.majority D S .primary hn
  simp only [Plan.target,Plan.scale,Scale.lam,Scale.p,Scale.q] at h
  exact ⟨L,T,hp,by linarith only [h]⟩

/-- At slope 83/118, Proposition 12 gives a proper unit cut on n ≥ 2 vertices that saves
53γ/(118n) on the allowance for backward arcs, including the case γ = 0. -/
theorem majority_cut (hn : 2 ≤ S.card) :
    ∃ L T, Proper S L T ∧
      118*(S.card : ℚ)*D.edges T L + 53*D.gamma S ≤ 83*(S.card : ℚ)*D.missing T L := by
  obtain ⟨L,T,hp,h⟩ := Placement.majority D S .comparison hn
  simp only [Plan.target,Plan.scale,Scale.lam,Scale.p,Scale.q] at h
  exact ⟨L,T,hp,by linarith only [h]⟩
