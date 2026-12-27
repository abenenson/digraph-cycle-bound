module

public import DigraphCycleBound.Proof.MajorityAccounting

@[expose] public section

/-! For Proposition 13 in Appendix C.1, one rounding of the free vertices and one majority
decision for the pivot give a proper cut for the combined cost. Here π selects the starting row,
p gives right-side probabilities and ρ weights the cost at slope one. The paper uses πⱼ for a
probability and ρ in Appendix A for a transfer reserve. Read MajorityInterval.lean next for the
passage to real slopes. -/

open Finset CycleBound.Internal CycleBound.Internal.Majority
open scoped Classical
noncomputable section
namespace CycleBound.Graph.Placement

variable {V : Type*} (π : Plan) (D : Graph V) (S : Finset V) (i : V)
local notation "𝟙" => (fun _ ↦ (1:ℚ))

/-- For independent right-side probabilities p, the full cut has expected cost a times the mean
number of backward arcs less b times the mean number of crossing holes. -/
def blend (a b : ℚ) (p : V → ℚ) := plane S 𝟙 fun x y ↦ price D a b x y*(p x*(1-p y))

/-- Evaluating both costs at the same probabilities lets joint_gt combine the starting cost λe −
u and ρ times the endpoint cost e − u before rounding. -/
lemma blend_add (ρ : ℚ) (p : V → ℚ) :
    blend D S (π.scale.lam ℚ+ρ) (1+ρ) p = cost D S π.scale p + ρ*blend D S 1 1 p := by
  simp only [blend,cost,productCost,plane,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
  unfold price pivotCoeff
  split_ifs <;> ring

/-- Conditioning on the side of one vertex writes the cost as a mixture of the two fixed
choices, the step used to round a free probability in joint_gt. -/
lemma blend_affine (a b : ℚ) (p : V → ℚ) :
    blend D S a b p = (1-p i)*blend D S a b (Function.update p i 0) +
      p i*blend D S a b (Function.update p i 1) := by
  simp only [blend,plane,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
  by_cases hx : x = i <;> by_cases hy : y = i <;>
    simp [hx,hy,Function.update,price] <;> ring

/-- Once every probability is zero or one, the cost counts arcs from the ones in T to the zeros
in L and credits each crossing hole once. -/
lemma blend_binary (a b : ℚ) (p : V → ℚ) (bits : ∀ x ∈ S, p x = 0 ∨ p x = 1) :
    blend D S a b p = a*D.edges (S.filter fun x ↦ p x = 1) (S.filter fun x ↦ p x = 0) -
      b*D.missing (S.filter fun x ↦ p x = 1) (S.filter fun x ↦ p x = 0) := by
  simp only [blend,plane,edges,missing,sum_filter,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun x hx ↦ ?_
  rcases bits x hx with H | H
  · simp [H]
  simp only [H,ite_true,one_mul,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun y hy ↦ ?_
  rcases bits y hy with J | J
  · simp only [J,sub_zero,mul_one,ite_true,price]
    split_ifs <;> ring
  simp [J]

/-- The pivot meets only holes away from its forced neighbors, so its displacement
is charged at the hole credit alone. -/
lemma blend_move (hi : i ∈ S) (a b : ℚ) (p : V → ℚ) (hp : p i = 1/2)
    (hl : ∀ j, D.edge j i → p j = 0) (hr : ∀ j, D.edge i j → p j = 1) (c : ℚ) :
    blend D S a b (Function.update p i c) =
      blend D S a b p + b*(c-1/2)*Majority.total (free D S i) p := by
  let f (q : V → ℚ) (x y : V) := price D a b x y*(q x*(1-q y))
  have peel (q : V → ℚ) : blend D S a b q =
      (∑ x ∈ S.erase i, ∑ y ∈ S.erase i, f q x y) + ∑ x ∈ S, (f q i x + f q x i) := by
    simpa only [blend,plane,one_mul,f] using
      peel_field S i hi (f q) (by simp [f,price])
  have fixed : (∑ x ∈ S.erase i, ∑ y ∈ S.erase i, f (Function.update p i c) x y) =
      ∑ x ∈ S.erase i, ∑ y ∈ S.erase i, f p x y := by
    refine sum_congr rfl fun x hx ↦ sum_congr rfl fun y hy ↦ ?_
    unfold f
    rw [Function.update_of_ne (mem_erase.mp hx).1,Function.update_of_ne (mem_erase.mp hy).1]
  rw [peel,peel,fixed,add_assoc,Majority.total,free,sum_filter,mul_sum,← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun x _ ↦ ?_
  by_cases h : x = i
  · simp [f,h,price]
  simp only [f,Function.update_self,Function.update_of_ne h,hp,price,Majority.sign]
  by_cases g : D.gap i x
  · simp only [ite_eq_left g,ite_eq_left (D.flip g),ite_eq_right g.2.1,ite_eq_right g.2.2]
    ring
  have g' : ¬D.gap x i := fun e ↦ g (D.flip e)
  by_cases u : D.edge i x
  · simp [g,g',u,D.asymm u,hr x u]
  by_cases v : D.edge x i
  · simp [g,g',u,v,hl x v]
  simp [g,g',u,v]

/-- For a fixed sample e (the paper’s ω) and sign σ, the expected number of separated pairs in
Zᵢ bounds the minority’s contribution to the mean cost at slope one after the majority move. -/
def unitDraw (e : V × V) (σ : ℚ) :=
  let p := D.flankProb S 𝟙 π.scale i e σ
  let A := free D S i
  blend D S 1 1 p - A.card/2 + sep A p/halfUp A.card

/-- If every proper cut costs more than a negative threshold, rounding both costs together and
placing the pivot opposite the majority shows that the combined bound exceeds that threshold for
each sample and sign. -/
lemma joint_gt (hi : i ∈ S) (ρ : ℚ) (hρ : 0 ≤ ρ) {c : ℚ} (hc : c < 0)
    (bad : ∀ L T, Proper S L T → c < (π.scale.lam ℚ+ρ)*D.edges T L-(1+ρ)*D.missing T L)
    (e : V × V) (σ : ℚ) (hs : σ = 1 ∨ σ = -1) :
    c < draw D S π i e σ + ρ*unitDraw π D S i e σ := by
  let p := D.flankProb S 𝟙 π.scale i e σ
  let A := free D S i
  let F (q : V → ℚ) := blend D S (π.scale.lam ℚ+ρ) (1+ρ) q + ρ*(sep A q/halfUp A.card)
  obtain ⟨q,hb,hf,h⟩ := realize π A p F
    (fun j _ q ↦ by
      unfold F
      rw [blend_affine D S j,sep_affine A q j]
      ring)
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
  have moved : blend D S (π.scale.lam ℚ+ρ) (1+ρ) r =
      blend D S (π.scale.lam ℚ+ρ) (1+ρ) q - (1+ρ)*(|Majority.total A q|/2) := by
    rw [show blend D S _ _ r = _ from blend_move D S i hi _ _ q fair left right b]
    change _ + (1+ρ)*(b-1/2)*Majority.total A q = _
    unfold b
    split
    next a => rw [abs_of_nonneg a]; ring
    next a => rw [abs_of_neg (lt_of_not_ge a)]; ring
  have lower : c < blend D S (π.scale.lam ℚ+ρ) (1+ρ) r := by
    rw [blend_binary D S _ _ r bits]
    let L := S.filter fun x ↦ r x = 0
    let T := S.filter fun x ↦ r x = 1
    change c < _*D.edges T L-_*D.missing T L
    by_cases hl : L = ∅
    · simpa [hl,edges,missing] using hc
    by_cases ht : T = ∅
    · simpa [ht,edges,missing] using hc
    refine bad L T ⟨nonempty_iff_ne_empty.mpr hl,nonempty_iff_ne_empty.mpr ht,
      disjoint_left.mpr fun _ a b ↦
        zero_ne_one ((mem_filter.mp a).2.symm.trans (mem_filter.mp b).2),?_⟩
    ext x
    simp only [L,T,mem_union,mem_filter,← and_or_left]
    exact and_iff_left_of_imp (bits x)
  have count := mul_le_mul_of_nonneg_left (sep_binary A q hb) hρ
  have split : F p = cost D S π.scale p + ρ*blend D S 1 1 p + ρ*(sep A p/halfUp A.card) := by
    unfold F
    rw [blend_add]
  have eq : draw D S π i e σ + ρ*unitDraw π D S i e σ =
      F p - (majorSlope π A.card*σ*Majority.total A p + majorWeight π A.card*noise A p) -
        ρ*((A.card : ℚ)/2) := by
    rw [split]
    simp only [draw,unitDraw,bonus,sum_add_distrib,← mul_sum,noise,Majority.total,p,A]
    ring
  rw [eq]
  rw [moved] at lower
  unfold F at h ⊢
  linarith only [lower,h,count]

/-- To bound the mean cost e − u at pivot i, credit all sᵢ incident holes and add back the
expected number of separated pairs divided by K as in Appendix C.1. -/
def unitRow := unitCost π D S i - (free D S i).card/2 +
  offSum (free D S i) (jointCross π D S i)/halfUp (free D S i).card

/-- Averaging the starting cost and its majority saving over the sign and the unit-mass path
sample gives the starting row for pivot i. -/
lemma draw_mean :
    D.flankMean S 𝟙 i (fun e ↦ (draw D S π i e 1 + draw D S π i e (-1))/2) = row D S π i := by
  have splitCost (a b c d : ℚ) : (a-b+(c-d))/2 = (a+c)/2-(b+d)/2 := by ring
  simp only [draw,cost,splitCost,flankMean_sub,flankMean_cost,← sum_add_distrib,sum_div]
  have swap (f : V × V → V → ℚ) :
      D.flankMean S 𝟙 i (fun e ↦ ∑ j ∈ free D S i, f e j) =
        ∑ j ∈ free D S i, D.flankMean S 𝟙 i (fun e ↦ f e j) := by
    simp only [free,sum_filter,flankMean_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    by_cases g : D.gap i j <;> simp [g,flankMean_const]
  rw [swap]
  exact congrArg (_ - ·) (sum_congr rfl fun j hj ↦ bonus_mean D S π i j _ (mem_filter.mp hj).2)

/-- Averaging unitDraw over the sample and sign gives unitRow because jointCross averages the
ordered crossings in both the cost and the separated-pair count. -/
lemma unit_mean :
    D.flankMean S 𝟙 i (fun e ↦ (unitDraw π D S i e 1 + unitDraw π D S i e (-1))/2) =
      unitRow π D S i := by
  let f := fun e σ ↦ blend D S 1 1 (D.flankProb S 𝟙 π.scale i e σ)
  let g := fun e σ ↦ sep (free D S i) (D.flankProb S 𝟙 π.scale i e σ)
  have total : D.flankMean S 𝟙 i (fun e ↦ (f e 1 + f e (-1))/2) = unitCost π D S i := by
    let u := fun j k e σ ↦ D.flankProb S 𝟙 π.scale i e σ j*(1-D.flankProb S 𝟙 π.scale i e σ k)
    have eq (e : V × V) : (f e 1 + f e (-1))/2 =
        plane S 𝟙 fun j k ↦ price D 1 1 j k*((u j k e 1 + u j k e (-1))/2) := by
      simp only [f,u,blend,plane,← sum_add_distrib,sum_div]
      exact sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ by ring
    simp only [eq,plane,flankMean_sum,flankMean_scale,unitCost]
    exact sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦
      congrArg (fun x ↦ 1*1*(price D 1 1 j k*x)) (jointCross_mean π D S i j k)
  have eq (e : V × V) : (unitDraw π D S i e 1 + unitDraw π D S i e (-1))/2 =
      (f e 1 + f e (-1))/2 - (free D S i).card/2 +
        (1/halfUp (free D S i).card)*((g e 1 + g e (-1))/2) := by
    simp only [unitDraw,f,g]
    ring
  simp only [eq,flankMean_add,flankMean_sub,flankMean_const,flankMean_scale,total]
  rw [show D.flankMean S 𝟙 i (fun e ↦ (g e 1 + g e (-1))/2) = _ from sep_mean π D S i,unitRow]
  ring

/-- Averaging joint_gt over the sign and sample preserves the strict lower bound at each pivot,
so joint_cut can sum it over all pivots. -/
lemma joint_row_gt (hi : i ∈ S) (ρ : ℚ) (hρ : 0 ≤ ρ) {c : ℚ} (hc : c < 0)
    (bad : ∀ L T, Proper S L T → c < (π.scale.lam ℚ+ρ)*D.edges T L-(1+ρ)*D.missing T L) :
    c < row D S π i + ρ*unitRow π D S i := by
  have h := D.flankMean_gt S 𝟙 i (by intros; norm_num)
    (fun e ↦ (draw D S π i e 1 + draw D S π i e (-1))/2 +
      ρ*((unitDraw π D S i e 1 + unitDraw π D S i e (-1))/2)) (c := c)
    (fun e ↦ by
      linarith only [joint_gt π D S i hi ρ hρ hc bad e 1 (Or.inl rfl),
        joint_gt π D S i hi ρ hρ hc bad e (-1) (Or.inr rfl)])
  rwa [flankMean_add,flankMean_scale,draw_mean,unit_mean] at h

/-- At slope one, summing the pair allowances and balancing the outer costs over all pivots
gives the total saving of at least 8γ/5 used in Proposition 13. -/
theorem unit_aggregate : (∑ i ∈ S, unitRow π D S i) ≤ -(8/5)*D.gamma S := by
  have size : (∑ i ∈ S, ((free D S i).card : ℚ)) = 2*D.gamma S := by
    simp only [free_card,gamma,missing]
    ring
  have h : (∑ i ∈ S, unitRow π D S i) ≤ ∑ i ∈ S, ((unitCost π D S i + (free D S i).card/2 +
      offSum (free D S i) (pay π D S i)) - (4/5)*(free D S i).card) :=
    sum_le_sum fun i _ ↦ by unfold unitRow; linarith only [total_budget π D S i]
  rw [sum_sub_distrib,← mul_sum,size] at h
  linarith only [h,unit_balance π D S]

/-- For each nonnegative rational weight ρ and n ≥ 2, the selection step of Proposition 13 gives
one proper cut for the combined cost at slope (1 + ρ)/(λ + ρ), with the saving interpolated from
the starting row and 8/5. -/
theorem joint_cut (hn : 2 ≤ S.card) (ρ : ℚ) (hρ : 0 ≤ ρ) :
    ∃ L T, Proper S L T ∧
      (π.scale.lam ℚ+ρ)*(S.card : ℚ)*D.edges T L + (π.target+8/5*ρ)*D.gamma S ≤
        (1+ρ)*(S.card : ℚ)*D.missing T L := by
  by_cases hg : 0 < D.gamma S
  · have hpos : 0 < (S.card : ℚ) := by exact_mod_cast (show 0 < S.card by omega)
    have hδ : 0 < π.target+8/5*ρ :=
      add_pos_of_pos_of_nonneg (by cases π <;> norm_num [Plan.target]) (by linarith only [hρ])
    let c := -((π.target+8/5*ρ)*D.gamma S)/S.card
    have hc : c < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos hδ hg)) hpos
    have he : (S.card : ℚ)*c = -((π.target+8/5*ρ)*D.gamma S) := mul_div_cancel₀ _ hpos.ne'
    by_contra! bad
    have b (L T) (pr : Proper S L T) :
        c < (π.scale.lam ℚ+ρ)*D.edges T L-(1+ρ)*D.missing T L := by
      unfold c
      rw [div_lt_iff₀ hpos]
      linarith only [bad L T pr]
    have h := sum_lt_sum_of_nonempty (card_pos.mp (show 0 < S.card by omega))
      (fun i hi ↦ joint_row_gt π D S i hi ρ hρ hc b)
    rw [sum_const,nsmul_eq_mul,he,sum_add_distrib,← mul_sum] at h
    linarith only [h,aggregate D S π,mul_le_mul_of_nonneg_left (unit_aggregate π D S) hρ]
  have hz : D.gamma S = 0 :=
    le_antisymm (le_of_not_gt hg) (div_nonneg (D.missing_nn S S) (by norm_num))
  obtain ⟨L,T,pr,he,hm⟩ := D.cut_zero S hn hz
  exact ⟨L,T,pr,by simp [hz,he,hm]⟩

end CycleBound.Graph.Placement
