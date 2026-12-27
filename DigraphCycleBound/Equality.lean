module

public import DigraphCycleBound.OneArc

@[expose] public section

/-! This file proves Proposition 9 of Section 6 on equality in the finite bound for the minimum
feedback price β_z at three rational slopes. It then proves the classification in Appendix B.3
for the whole interval of Theorem 10. Read TwoCycles.lean next for the example in Appendix G
where every first pivot split attains its bound but the minimum feedback price falls strictly
below its bound. -/

open Finset
open scoped Classical
noncomputable section
namespace CycleBound.Graph
open CycleBound.Internal

variable {V : Type*} (D : Graph V) (S : Finset V) (z : V → ℝ) (τ : Scale)

/-- For the row τ of Appendix A with slope p/q, TightFeedback means that the minimum feedback
price β_z attains the finite bound in (7), written using λ = q/p and μ = λ − 1 as in Section
2.2. -/
def TightFeedback : Prop :=
  vertexMass S z * (τ.lam ℝ * D.weightedBeta S z - D.weightedGamma S z) =
    (τ.mu ℝ-1)*D.holeMoment S z

/-- At pivot i, the expected outer cost 𝔼 Cᵢ averages (14) over the sampled pair and shared sign
with i left out of both outer blocks. -/
def sampledMean (i : V) :=
  D.outerMean S z i (D.pivotScore S z τ (D.flankJoint S z))

variable (hz : ∀ i ∈ S, 0 ≤ z i)
include hz

/-- A child with a positive hole saves strictly against its uniform allowance. -/
lemma child_rank :
    ∃ r : V → ℚ, (∀ x, CycleBound.UnitFrac (r x)) ∧
      τ.lam ℝ * D.prodLoss z r S S ≤ D.weightedGamma S z ∧
      (τ.lam ℝ * D.prodLoss z r S S = D.weightedGamma S z → D.holeMoment S z = 0) := by
  obtain ⟨r,hr,hu,hf⟩ := D.ranks_of_outer S z τ hz
    (fun A ha ↦ D.outer_estimate A z τ (fun x hx ↦ hz x (ha hx)))
  refine ⟨r,hr,?_,?_⟩
  · cases τ <;> simp only [Scale.lam,Scale.p,Scale.q] at hu ⊢ <;> linarith only [hu]
  intro e
  have h := congrArg (vertexMass S z * ·) e
  have nn := D.moment_nn S z hz
  cases τ <;> simp only [Scale.lam,Scale.p,Scale.q] at h hf <;> linarith only [h,hf,nn]

/-- After crediting the incident holes Iᵢ, the expected outer cost bounds λβ_z − γ_z from above,
and equality gives a choice of outer blocks with no positive-price hole in either block. -/
lemma pivot_floor (i : V) (hi : i ∈ S) :
    D.weightedBeta S z * τ.lam ℝ - D.weightedGamma S z ≤
      D.sampledMean S z τ i - D.incidentMass S z i ∧
    (D.weightedBeta S z * τ.lam ℝ - D.weightedGamma S z =
      D.sampledMean S z τ i - D.incidentMass S z i →
      ∃ L T, D.Flanks S i L T ∧ D.holeMoment L z = 0 ∧ D.holeMoment T z = 0) := by
  obtain ⟨L,T,f,c⟩ := D.rounded_flanks S z τ i hz hi
  have sub : L ∪ T ⊆ S := by rw [f.2.1]; exact erase_subset _ _
  obtain ⟨p,hp,pl,el⟩ := D.child_rank L z τ (fun x hx ↦ hz x (sub (mem_union_left _ hx)))
  obtain ⟨q,hq,pt,et⟩ := D.child_rank T z τ (fun x hx ↦ hz x (sub (mem_union_right _ hx)))
  obtain ⟨r,_,hr⟩ := D.prod_flanks S i z hi L T f p q hp hq
  have e := D.weightedBeta_le S z _ (D.is_feedback S r)
  rw [← D.prodLoss_back,hr] at e
  have le := mul_le_mul_of_nonneg_left e (τ.positive (K := ℝ)).2.2.1.le
  have g := D.weightedGamma_erase S i z hi
  rw [← f.2.1,D.weightedGamma_split z L T f.1] at g
  unfold outerCost at c
  unfold sampledMean
  refine ⟨by linarith only [pl,pt,le,g,c],fun h ↦ ⟨L,T,f,el ?_,et ?_⟩⟩ <;>
    linarith only [pl,pt,le,g,c,h]

/-- Equality for β_z forces the diagonal bound in (21) to be exact and the weighted triple sum
to vanish, and lets each positive-mass pivot split the other vertices so that every
positive-price hole among them crosses. -/
lemma tight_losses (ht : D.TightFeedback S z τ) :
    (∀ i ∈ S, 0 < z i → ∃ L T, D.Flanks S i L T ∧
      D.holeMoment L z = 0 ∧ D.holeMoment T z = 0) ∧
    D.diagonalTotal S z τ = τ.mu ℝ * D.holeMoment S z ∧
    cube S z (D.pivotTotal S z τ (D.flankJoint S z)) = 0 := by
  let b := D.weightedBeta S z * τ.lam ℝ - D.weightedGamma S z
  let loss := fun i ↦ z i * (D.sampledMean S z τ i - D.incidentMass S z i - b)
  have nn (i : V) (hi : i ∈ S) : 0 ≤ loss i :=
    mul_nonneg (hz i hi) (sub_nonneg.mpr (D.pivot_floor S z τ hz i hi).1)
  let J := D.flankJoint S z
  have hc : cube S z (D.pivotTotal S z τ J) ≤ 0 :=
    cube_nonpos S z _ hz (fun i hi j hj k hk ↦
      D.pivot_nonpos S z τ J i j k hz (D.sampled_inputs S z τ hz) hi hj hk)
  have h := D.outer_identity S z τ (D.pivotScore S z τ J) hz
  change (∑ i ∈ S, z i * D.sampledMean S z τ i) + cube S z (D.feeEntry S z τ) =
    D.diagonalTotal S z τ - τ.mu ℝ * D.squareLoss S z τ +
      cube S z (D.pivotTotal S z τ J)/6 at h
  have sum : (∑ i ∈ S, loss i) =
      (∑ i ∈ S, z i * D.sampledMean S z τ i) - τ.mu ℝ * D.holeMoment S z := by
    have hb : vertexMass S z * b = (τ.mu ℝ-1)*D.holeMoment S z := by
      unfold b; rw [mul_comm (D.weightedBeta S z)]; exact ht
    simp only [loss,mul_sub,sum_sub_distrib,← sum_mul]
    unfold vertexMass holeMoment at hb
    unfold holeMoment
    linarith only [hb]
  have d := D.diagonal_total_le S z τ hz
  have f := D.fee_nonneg S z τ hz
  have s := mul_nonneg (τ.positive (K := ℝ)).1.le (D.squareLoss_nonneg S z τ hz)
  have n := sum_nonneg nn
  have eq : (∑ i ∈ S, loss i) = 0 := by linarith only [n,h,sum,d,f,s,hc]
  refine ⟨?_,by linarith only [eq,h,sum,d,f,s,hc],?_⟩
  · intro i hi pi
    have t := (sum_eq_zero_iff_of_nonneg nn).mp eq i hi
    exact (D.pivot_floor S z τ hz i hi).2
      (sub_eq_zero.mp ((mul_eq_zero.mp t).resolve_left pi.ne')).symm
  change cube S z (D.pivotTotal S z τ J) = 0
  linarith only [eq,h,sum,d,f,s,hc]

variable (ht : D.TightFeedback S z τ)
include ht

/-- Under equality, the strict loss in (22) for a triple with two or more holes forces the holes
on the positive support to form a matching. -/
lemma tight_matching {i j k : V} (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S)
    (pi : 0 < z i) (pj : 0 < z j) (pk : 0 < z k) (g : D.gap i j) (h : D.gap i k) : j = k := by
  by_contra ne
  let J := D.flankJoint S z
  have t (a) (ha : a ∈ S) (b) (hb : b ∈ S) (c) (hc : c ∈ S) :
      z a*z b*z c*D.pivotTotal S z τ J a b c ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (mul_nonneg (hz a ha) (hz b hb)) (hz c hc))
      (D.pivot_nonpos S z τ J a b c hz (D.sampled_inputs S z τ hz) ha hb hc)
  have e := (D.tight_losses S z τ hz ht).2.2
  have a := (sum_eq_zero_iff_of_nonpos (fun x hx ↦ sum_nonpos fun y hy ↦
    sum_nonpos (t x hx y hy))).mp e i hi
  have b := (sum_eq_zero_iff_of_nonpos (fun y hy ↦ sum_nonpos (t i hi y hy))).mp a j hj
  have c := (sum_eq_zero_iff_of_nonpos (t i hi j hj)).mp b k hk
  exact (ne_of_lt (mul_neg_of_pos_of_neg (mul_pos (mul_pos pi pj) pk)
    (D.pivot_two S z τ J i j k hz (D.sampled_inputs S z τ hz) hi hj hk g h ne))) c

/-- For a positive-price hole ij, equality in the diagonal bound forces the two middle masses
mᵢⱼ and mⱼᵢ to agree and supplies a positive-mass vertex on a two-step path from i to j. -/
lemma tight_middle {i j : V} (hi : i ∈ S) (hj : j ∈ S) (pi : 0 < z i) (pj : 0 < z j)
    (g : D.gap i j) :
    D.middleMass S z i j = D.middleMass S z j i ∧
    ∃ x ∈ S, 0 < z x ∧ D.edge i x ∧ D.edge x j := by
  have e := (D.tight_losses S z τ hz ht).2.1
  rw [← D.moment_reverse] at e
  simp only [diagonalTotal,mul_sum] at e
  have le (x) (hx : x ∈ S) (y : V) (_ : y ∈ S) :
      z x*z y^2*D.squareEntry S z τ x y y ≤
        τ.mu ℝ * (if D.gap x y then z x*z y^2 else 0) := by
    have l := mul_le_mul_of_nonneg_left (D.diagonal_bound S z τ x y hz)
      (mul_nonneg (hz x hx) (sq_nonneg (z y)))
    split <;> rename_i f
    · rw [ite_eq_left f] at l
      exact l.trans_eq (mul_comm _ _)
    rw [ite_eq_right f] at l
    simpa using l
  have row := (sum_eq_sum_iff_of_le (fun x hx ↦ sum_le_sum (le x hx))).mp e i hi
  have d := (sum_eq_sum_iff_of_le (le i hi)).mp row j hj
  rw [ite_eq_left g,mul_comm (τ.mu ℝ)] at d
  have eq := mul_left_cancel₀ (mul_pos pi (pow_pos pj 2)).ne' d
  rw [D.diagonal_exact S z τ i j hz g,mul_assoc] at eq
  have a := mul_left_cancel₀ (τ.positive (K := ℝ)).1.ne' (eq.trans (mul_one _).symm)
  have pos : 0 < D.middleMass S z i j := by
    refine lt_of_le_of_ne (D.middle_nn S z i j hz) ?_
    intro zero
    simp [Internal.R,hitRate,← zero] at a
  have u := D.hitRate_bounds S z i j hz
  have l : Internal.R τ (D.hitRate S z i j) (D.hitRate S z j i) ≤ 1 := by
    apply (u.adjust τ (D.hitRate_bounds S z j i hz)).2.trans
    cases τ <;> simp only [Scale.theta] <;> linarith only [u.hi]
  have s := (Internal.path_id .primary (D.middle_nn S z i j hz)
    (D.middle_nn S z j i hz)).1
  have nn : 0 ≤ 1-D.pathBias S z i j ^ 2 := sub_nonneg.mpr s
  have b : D.pathBias S z i j = 0 := by
    have h := mul_le_of_le_one_left nn l
    rw [a] at h
    exact sq_eq_zero_iff.mp (le_antisymm (by linarith only [h]) (sq_nonneg _))
  unfold pathBias Internal.bias at b
  have m := sub_eq_zero.mp ((div_eq_zero_iff.mp b).resolve_right
    (add_pos_of_pos_of_nonneg pos (D.middle_nn S z j i hz)).ne')
  obtain ⟨x,hx,px⟩ := (sum_pos_iff_of_nonneg
    (fun x (hx : x ∈ D.paths S i j) ↦ hz x (mem_filter.mp hx).1)).mp pos
  exact ⟨m,x,(mem_filter.mp hx).1,px,(mem_filter.mp hx).2⟩

/-- Under equality, every other positive-mass vertex lies on a two-step path between the ends of
a positive-price hole because its pivot split must separate them and the holes form a matching. -/
lemma tight_opposite {i j k : V} (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S)
    (pi : 0 < z i) (pj : 0 < z j) (pk : 0 < z k) (g : D.gap i j)
    (ni : k ≠ i) (nj : k ≠ j) :
    (D.edge i k ∧ D.edge k j) ∨ (D.edge j k ∧ D.edge k i) := by
  have a : D.edge i k ∨ D.edge k i := by
    by_contra! e
    exact nj (D.tight_matching S z τ hz ht hi hk hj pi pk pj ⟨ni.symm,e⟩ g)
  have b : D.edge j k ∨ D.edge k j := by
    by_contra! e
    exact ni (D.tight_matching S z τ hz ht hj hk hi pj pk pi ⟨nj.symm,e⟩ (D.flip g))
  obtain ⟨L,T,f,l,t⟩ := (D.tight_losses S z τ hz ht).1 k hk pk
  have no (A : Finset V) (sub : A ⊆ L ∪ T) (h : D.holeMoment A z = 0)
      (u : i ∈ A) (v : j ∈ A) : False := by
    rw [f.2.1] at sub
    have p := (D.moment_pos_iff A z (fun x hx ↦ hz x (mem_erase.mp (sub hx)).2)).mpr
      ⟨i,u,j,v,g,pi,pj⟩
    exact p.ne' h
  have u : i ∈ L ∨ i ∈ T := mem_union.mp (f.2.1.symm ▸ mem_erase.mpr ⟨ni.symm,hi⟩)
  have v : j ∈ L ∨ j ∈ T := mem_union.mp (f.2.1.symm ▸ mem_erase.mpr ⟨nj.symm,hj⟩)
  rcases u with u | u <;> rcases v with v | v
  · exact (no L subset_union_left l u v).elim
  · exact .inl ⟨a.resolve_right (f.2.2.1 i u),b.resolve_left (f.2.2.2 j v)⟩
  · exact .inr ⟨b.resolve_right (f.2.2.1 j v),a.resolve_left (f.2.2.2 i u)⟩
  exact (no T subset_union_right t u v).elim

omit hz ht in
/-- Opposite vertices of a directed four-cycle form a hole because an arc in either direction
would close a directed triangle. -/
lemma cycle_gap {a b c d : V} (ab : D.edge a b) (bc : D.edge b c)
    (cd : D.edge c d) (da : D.edge d a) : D.gap a c :=
  ⟨fun e ↦ D.asymm ab (e.symm ▸ bc),D.triangle cd da,D.triangle ab bc⟩

/-- The support is a directed four-cycle. Asymmetry and triangle
exclusion force the four vertices to be distinct and the diagonals absent. -/
structure CycleSupport (a b c d : V) : Prop where
  ha : a ∈ S ∧ 0 < z a
  hb : b ∈ S ∧ 0 < z b
  hc : c ∈ S ∧ 0 < z c
  hd : d ∈ S ∧ 0 < z d
  cover : ∀ x ∈ S, 0 < z x → x = a ∨ x = b ∨ x = c ∨ x = d
  ab : D.edge a b
  bc : D.edge b c
  cd : D.edge c d
  da : D.edge d a

/-- When equality holds and H is positive, two paths in opposite directions across one
positive-price hole form a directed four-cycle that exhausts the positive support. -/
lemma tight_cycle (hm : 0 < D.holeMoment S z) :
    ∃ a b c d, D.CycleSupport S z a b c d := by
  obtain ⟨a,ha,c,hc,g,pa,pc⟩ := (D.moment_pos_iff S z hz).mp hm
  obtain ⟨_,b,hb,pb,ab,bc⟩ := D.tight_middle S z τ hz ht ha hc pa pc g
  obtain ⟨_,d,hd,pd,cd,da⟩ := D.tight_middle S z τ hz ht hc ha pc pa (D.flip g)
  have h := D.cycle_gap bc cd da ab
  refine ⟨a,b,c,d,⟨ha,pa⟩,⟨hb,pb⟩,⟨hc,pc⟩,⟨hd,pd⟩,?_,ab,bc,cd,da⟩
  intro x hx px
  by_cases u : x = a
  · exact .inl u
  by_cases v : x = c
  · exact .inr (.inr (.inl v))
  rcases D.tight_opposite S z τ hz ht ha hc hx pa pc px g u v with ⟨ax,xc⟩ | ⟨cx,xa⟩
  · exact .inr (.inl (D.tight_matching S z τ hz ht hd hx hb pd px pb
      (D.flip (D.cycle_gap xc cd da ax)) (D.flip h)))
  exact .inr (.inr (.inr (D.tight_matching S z τ hz ht hb hx hd pb px pd
    (D.cycle_gap bc cx xa ab) h)))

omit ht
variable {a b c d : V}

omit hz in
/-- The ends of an arc are distinct, which rules out a path endpoint as its own middle vertex
and keeps adjacent cycle vertices separate in sums. -/
lemma edge_ne {x y : V} (h : D.edge x y) : x ≠ y :=
  fun e ↦ D.loop y (e ▸ h)

omit hz in
/-- Starting the same directed cycle at b lets the calculation for one ordered diagonal apply to
the other diagonal and, after a second rotation, to the reverse direction. -/
lemma cycle_rotate (s : D.CycleSupport S z a b c d) :
    D.CycleSupport S z b c d a :=
  ⟨s.hb,s.hc,s.hd,s.ha,fun x hx px ↦ by
    rcases s.cover x hx px with h | h | h | h <;> simp [h],s.bc,s.cd,s.da,s.ab⟩

/-- On the positive support a → b → c → d → a, only b contributes to the middle mass m_ac of
two-step paths from a to c. -/
lemma cycle_middle (s : D.CycleSupport S z a b c d) : D.middleMass S z a c = z b := by
  apply sum_eq_single_of_mem b (mem_filter.mpr ⟨s.hb.1,s.ab,s.bc⟩)
  intro x hx ne
  obtain ⟨h,ax,xc⟩ := mem_filter.mp hx
  rcases (hz x h).eq_or_lt with p | p
  · exact p.symm
  rcases s.cover x h p with e | e | e | e
  · exact ((D.edge_ne ax) e.symm).elim
  · exact (ne e).elim
  · exact ((D.edge_ne xc) e).elim
  exact (D.asymm s.da (e ▸ ax)).elim

include ht in
/-- Under equality, comparing the middle masses in both directions across the hole ac shows that
the opposite vertices b and d have equal mass. -/
lemma tight_opposite_mass (s : D.CycleSupport S z a b c d) : z b = z d := by
  have g := D.cycle_gap s.ab s.bc s.cd s.da
  have e := (D.tight_middle S z τ hz ht s.ha.1 s.hc.1 s.ha.2 s.hc.2 g).1
  rw [D.cycle_middle S z hz s,
    D.cycle_middle S z hz (D.cycle_rotate S z (D.cycle_rotate S z s))] at e
  exact e

/-- A sum over S whose terms vanish at zero-mass vertices reduces to the four cycle terms, as
needed to compute W. -/
lemma cycle_sum (s : D.CycleSupport S z a b c d) (f : V → ℝ)
    (zero : ∀ x ∈ S, z x = 0 → f x = 0) :
    ∑ x ∈ S, f x = f a + (f b + (f c + f d)) := by
  have sub : ({a,b,c,d} : Finset V) ⊆ S := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact s.ha.1
    · exact s.hb.1
    · exact s.hc.1
    exact s.hd.1
  rw [← sum_subset sub (fun x hx h ↦ zero x hx (le_antisymm (le_of_not_gt fun p ↦
    h (by simpa using s.cover x hx p)) (hz x hx)))]
  have ac := D.cycle_gap s.ab s.bc s.cd s.da
  have bd := D.cycle_gap s.bc s.cd s.da s.ab
  simp [sum_insert,D.edge_ne s.ab,ac.1,(D.edge_ne s.da).symm,D.edge_ne s.bc,bd.1,D.edge_ne s.cd]

/-- Restricting both indices to the four cycle vertices gives the ordered pair sums for γ_z, H
and the cost of deleting arcs whose ranks fail to increase, since zero-mass endpoints contribute
nothing. -/
lemma cycle_plane (s : D.CycleSupport S z a b c d) (f : V → V → ℝ)
    (zero : ∀ x y, z x = 0 ∨ z y = 0 → f x y = 0) :
    (∑ x ∈ S, ∑ y ∈ S, f x y) =
      let row := fun x ↦ f x a + (f x b + (f x c + f x d))
      row a + (row b + (row c + row d)) := by
  have row (x : V) := D.cycle_sum S z hz s (f x) (fun y _ h ↦ zero x y (.inr h))
  rw [D.cycle_sum S z hz s _ (fun x _ h ↦ sum_eq_zero fun y _ ↦ zero x y (.inl h))]
  simp only [row]

/-- Prices on a cycle with opposite masses equal. Zero-mass vertices can
remain in the ambient set. -/
lemma cycle_prices (s : D.CycleSupport S z a b c d) (u : z a = z c) (v : z b = z d) :
    vertexMass S z = 2*(z a+z b) ∧ D.weightedGamma S z = z a^2+z b^2 ∧
      D.holeMoment S z = 2*(z a^3+z b^3) := by
  have ac := D.cycle_gap s.ab s.bc s.cd s.da
  have bd := D.cycle_gap s.bc s.cd s.da s.ab
  refine ⟨?_,?_,?_⟩
  · unfold vertexMass
    rw [D.cycle_sum S z hz s z (fun _ _ h ↦ h),← u,← v]
    ring
  · have h := D.prodHoles_weighted S z
    unfold prodHoles at h
    rw [D.cycle_plane S z hz s _ (by
      intro x y e; rcases e with e | e <;> simp [e])] at h
    simp [D.ng s.ab,D.ng s.bc,D.ng s.cd,D.ng s.da,D.gn' s.ab,D.gn' s.bc,
      D.gn' s.cd,D.gn' s.da,ac,bd,D.flip ac,D.flip bd,← u,← v] at h
    linarith only [h]
  rw [← D.moment_reverse,D.cycle_plane S z hz s _ (by
    intro x y e; rcases e with e | e <;> simp [e])]
  simp [D.ng s.ab,D.ng s.bc,D.ng s.cd,D.ng s.da,D.gn' s.ab,D.gn' s.bc,
    D.gn' s.cd,D.gn' s.da,ac,bd,D.flip ac,D.flip bd,← u,← v]
  ring

/-- With equal masses at opposite vertices, every feedback set must pay for at least one cycle
arc, and ranking a, b, c, d in order attains that price because d → a is the only deleted arc of
positive price. -/
lemma cycle_minimum (s : D.CycleSupport S z a b c d) (u : z a = z c) (v : z b = z d) :
    D.weightedBeta S z = z a*z b := by
  apply le_antisymm
  · let p : V → ℚ := fun x ↦ if x = a then 0 else if x = b then 1 else if x = c then 2 else 3
    have le := D.weightedBeta_le S z _ (D.is_feedback S p)
    rw [← D.prodLoss_back] at le
    refine le.trans_eq ?_
    have ac := D.cycle_gap s.ab s.bc s.cd s.da
    have bd := D.cycle_gap s.bc s.cd s.da s.ab
    unfold prodLoss
    rw [D.cycle_plane S z hz s _ (by intro x y e; rcases e with e | e <;> simp [e])]
    norm_num [p,(D.edge_ne s.ab).symm,ac.1.symm,(D.edge_ne s.bc).symm,D.edge_ne s.da,
      bd.1.symm,(D.edge_ne s.cd).symm,s.da,ac.2.2,bd.2.2,D.asymm s.ab,D.asymm s.bc,
      D.asymm s.cd,← v,mul_comm]
  obtain ⟨F,⟨sub,acyc⟩,cost⟩ := D.weighted_minimum S z
  have keep (x y : V) (hx : x ∈ S) (hy : y ∈ S) (e : D.edge x y)
      (price : z x*z y = z a*z b) (bad : D.weightedBeta S z < z a*z b) :
      (x,y) ∈ D.arcs S ∧ (x,y) ∉ F := by
    refine ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,e⟩,fun he ↦ ?_⟩
    have h : z x*z y ≤ pairWeight z F :=
      single_le_sum (f := fun r : V × V ↦ z r.1*z r.2) (fun r hr ↦ by
        obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_filter.mp (sub hr)).1
        exact mul_nonneg (hz _ h₁) (hz _ h₂)) he
    exact (not_le.mpr bad) (price ▸ cost ▸ h)
  by_contra! bad
  apply acyc a
  exact .tail (.tail (.tail (.single (keep a b s.ha.1 s.hb.1 s.ab rfl bad))
    (keep b c s.hb.1 s.hc.1 s.bc (by rw [← u,mul_comm]) bad))
    (keep c d s.hc.1 s.hd.1 s.cd (by rw [← u,← v]) bad))
    (keep d a s.hd.1 s.ha.1 s.da (by rw [← v,mul_comm]) bad)

/-- Once opposite masses agree on the support cycle, the finite feedback bound at any of the
three rational slopes is tight exactly when the two adjacent masses agree as well. -/
lemma cycle_tight_iff (s : D.CycleSupport S z a b c d) (u : z a = z c) (v : z b = z d) :
    D.TightFeedback S z τ ↔ z a = z b := by
  obtain ⟨m,g,h⟩ := D.cycle_prices S z hz s u v
  unfold TightFeedback
  rw [m,g,h,D.cycle_minimum S z hz s u v]
  constructor
  · intro eq
    have z0 : (z a+z b)*(z a-z b)^2 = 0 := by
      cases τ <;> simp only [Scale.mu,Scale.lam,Scale.p,Scale.q] at eq <;> linarith only [eq]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp z0).resolve_left
      (add_pos s.ha.2 s.hb.2).ne'))
  intro e
  rw [e]
  unfold Scale.mu
  ring

/-- The positive support of z on S induces a directed four-cycle whose four vertices have equal
mass, as in Proposition 9. -/
def EqualCycle : Prop :=
  ∃ a b c d, D.CycleSupport S z a b c d ∧ z a = z b ∧ z b = z c ∧ z c = z d

/-- The hole moment H vanishes exactly when the total hole price γ_z vanishes, so either
quantity identifies the zero-price case of Proposition 9. -/
lemma moment_zero_iff : D.holeMoment S z = 0 ↔ D.weightedGamma S z = 0 := by
  have nn (i : V) (hi : i ∈ S) := D.incident_nn S z hz hi
  have e : (∑ i ∈ S, D.incidentMass S z i) = 2*D.weightedGamma S z := by
    rw [← D.prodHoles_weighted]
    simp only [prodHoles,incident_eq]
  constructor
  · intro h
    have r := (sum_eq_zero_iff_of_nonneg (fun i hi ↦ mul_nonneg (hz i hi) (nn i hi))).mp h
    have step (i : V) (hi : i ∈ S) : D.incidentMass S z i = 0 := by
      rcases mul_eq_zero.mp (r i hi) with a | a
      · simp [incident_eq,a]
      exact a
    linarith only [e,sum_eq_zero step]
  intro h
  rw [h,mul_zero] at e
  exact sum_eq_zero fun i hi ↦ by rw [(sum_eq_zero_iff_of_nonneg nn).mp e i hi,mul_zero]

/-- Proposition 9 states that at each of the three rational slopes the minimum feedback price
attains the finite bound exactly when γ_z is zero or the positive support is a directed
four-cycle with equal masses. -/
theorem tight_feedback_iff :
    D.TightFeedback S z τ ↔ D.weightedGamma S z = 0 ∨ D.EqualCycle S z := by
  constructor
  · intro h
    rcases (D.moment_nn S z hz).eq_or_lt with e | e
    · exact .inl ((D.moment_zero_iff S z hz).mp e.symm)
    obtain ⟨a,b,c,d,s⟩ := D.tight_cycle S z τ hz h e
    have v := D.tight_opposite_mass S z τ hz h s
    have u := (D.tight_opposite_mass S z τ hz h (D.cycle_rotate S z s)).symm
    have w := (D.cycle_tight_iff S z τ hz s u v).mp h
    exact .inr ⟨a,b,c,d,s,w,w.symm.trans u,u.symm.trans (w.trans v)⟩
  rintro (e | ⟨a,b,c,d,s,x,y,t⟩)
  · have r := (D.feedback_of_outer S z τ hz (fun A ha ↦
      D.outer_estimate A z τ (fun i hi ↦ hz i (ha hi)))).1
    obtain ⟨F,hf,cost⟩ := D.weighted_minimum S z
    have n : 0 ≤ D.weightedBeta S z := by
      rw [← cost]
      exact sum_nonneg fun p hp ↦ by
        obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_filter.mp (hf.1 hp)).1
        exact mul_nonneg (hz _ h₁) (hz _ h₂)
    have b : D.weightedBeta S z = 0 := by
      rw [e,mul_zero] at r
      cases τ <;> simp only [Scale.q] at r <;> linarith only [r,n]
    simp [TightFeedback,b,e,(D.moment_zero_iff S z hz).mpr e]
  exact (D.cycle_tight_iff S z τ hz s (x.trans y) (y.trans t)).mpr x

/-- At 173/246, Proposition 9 gives equality in the finite bound of Theorem 2 (4) exactly when
γ_z is zero or the positive support is a directed four-cycle with equal masses. -/
theorem primary_equality :
    246*vertexMass S z*D.weightedBeta S z + 100*D.holeMoment S z =
      173*vertexMass S z*D.weightedGamma S z ↔
        D.weightedGamma S z = 0 ∨ D.EqualCycle S z := by
  rw [← D.tight_feedback_iff S z .primary hz]
  simp only [TightFeedback,Scale.mu,Scale.lam,Scale.p,Scale.q]
  constructor <;> intro e <;> linarith only [e]

/-- At 83/118, Proposition 9 gives equality in the finite feedback bound of Appendix A.3 exactly
when γ_z is zero or the positive support is a directed four-cycle with equal masses. -/
theorem comparison_equality :
    118*vertexMass S z*D.weightedBeta S z + 48*D.holeMoment S z =
      83*vertexMass S z*D.weightedGamma S z ↔
        D.weightedGamma S z = 0 ∨ D.EqualCycle S z := by
  rw [← D.tight_feedback_iff S z .comparison hz]
  simp only [TightFeedback,Scale.mu,Scale.lam,Scale.p,Scale.q]
  constructor <;> intro e <;> linarith only [e]

omit hz in
/-- With unit masses, W = n and H = 2γ, so Proposition 9 gives the same equality cases at every
order for the finite bounds with numerator 200 in Theorem 1 (2) and numerator 96 in Appendix
A.3. -/
theorem unit_equality_iff :
    246*(S.card : ℚ)*(D.beta S : ℚ) + 200*D.gamma S = 173*(S.card : ℚ)*D.gamma S ↔
      118*(S.card : ℚ)*(D.beta S : ℚ) + 96*D.gamma S = 83*(S.card : ℚ)*D.gamma S := by
  have e := (D.primary_equality S (fun _ ↦ 1) (by simp)).trans
    (D.comparison_equality S (fun _ ↦ 1) (by simp)).symm
  rw [D.holeMoment_unit,D.weightedBeta_unit,D.weightedGamma_unit] at e
  simp only [vertexMass,sum_const,nsmul_eq_mul,mul_one] at e
  have r : 246*(S.card : ℝ)*(D.beta S : ℝ) + 200*(D.gamma S : ℝ) =
      173*(S.card : ℝ)*(D.gamma S : ℝ) ↔
      118*(S.card : ℝ)*(D.beta S : ℝ) + 96*(D.gamma S : ℝ) =
      83*(S.card : ℝ)*(D.gamma S : ℝ) := by
    convert e using 2 <;> ring
  exact_mod_cast r

open OneArc

-- At slope one the primary child allowances leave a strict margin
-- whenever either side contains a positive hole.
private lemma endpoint_pivots
    (eq : vertexMass S z*D.weightedBeta S z + D.holeMoment S z =
      vertexMass S z*D.weightedGamma S z) (i : V) (hi : i ∈ S) (pi : 0 < z i) :
    D.prodEdges z (right D S i) (left D S i) = D.weightedBeta S z ∧
      ∀ j ∈ S, ∀ k ∈ S, 0 < z j → 0 < z k → D.gap j k →
        ¬ (before D i j ↔ before D i k) := by
  have nn (x : V) (hx : x ∈ S) :
      0 ≤ z x * (D.weightedGamma S z + OneArc.cost D S z x - D.weightedBeta S z) :=
    mul_nonneg (hz x hx) (sub_nonneg.mpr (OneArc.concat D S z hz x))
  have zero : (∑ x ∈ S, z x *
      (D.weightedGamma S z + OneArc.cost D S z x - D.weightedBeta S z)) = 0 := by
    refine le_antisymm ?_ (sum_nonneg nn)
    simp only [mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,← sum_mul]
    unfold vertexMass at eq
    linarith only [eq,D.slope_one_identity S z,D.oneArcMass_nonneg S z hz]
  have tight := sub_eq_zero.mp ((mul_eq_zero.mp
    ((sum_eq_zero_iff_of_nonneg nn).mp zero i hi)).resolve_left pi.ne')
  have rank (A : Finset V) (sub : A ⊆ S) :
      ∃ p : V → ℚ, (∀ x, CycleBound.UnitFrac (p x)) ∧ 246*D.prodLoss z p A A ≤ 173*D.weightedGamma A z := by
    obtain ⟨p,hp,u,_⟩ := D.ranks_of_outer A z .primary (fun x hx ↦ hz x (sub hx))
      (fun B hb ↦ D.outer_estimate B z .primary (fun x hx ↦ hz x (sub (hb hx))))
    simp only [Scale.p,Scale.q] at u
    exact ⟨p,hp,u⟩
  obtain ⟨hd,hu⟩ := OneArc.partition D S i
  have hl : ∀ x ∈ left D S i, 0 ≤ z x := fun x hx ↦ hz x (mem_filter.mp hx).1
  have hr : ∀ x ∈ right D S i, 0 ≤ z x := fun x hx ↦ hz x (mem_filter.mp hx).1
  obtain ⟨p,hp,l⟩ := rank (left D S i) (filter_subset _ _)
  obtain ⟨q,hq,r⟩ := rank (right D S i) (filter_subset _ _)
  have e := D.prod_concat z _ _ hd p q hp hq
  have g := D.weightedGamma_split z _ _ hd
  rw [hu] at e g
  have u := D.weightedBeta_le S z _ (D.is_feedback S (joinRank (left D S i) p q))
  rw [← D.prodLoss_back,e] at u
  unfold OneArc.cost at tight
  have nl := Interpolation.gamma_nonneg D _ z hl
  have nr := Interpolation.gamma_nonneg D _ z hr
  have zl : D.holeMoment (left D S i) z = 0 :=
    (D.moment_zero_iff _ z hl).mpr (by linarith only [u,l,r,g,tight,nr,nl])
  have zr : D.holeMoment (right D S i) z = 0 :=
    (D.moment_zero_iff _ z hr).mpr (by linarith only [u,l,r,g,tight,nr,nl])
  refine ⟨by linarith only [u,l,r,g,tight,nr,nl],?_⟩
  intro j hj k hk pj pk gap same
  by_cases b : before D i j
  · exact ((D.moment_pos_iff _ z hl).mpr ⟨j,mem_filter.mpr ⟨hj,b⟩,k,
      mem_filter.mpr ⟨hk,same.mp b⟩,gap,pj,pk⟩).ne' zl
  exact ((D.moment_pos_iff _ z hr).mpr ⟨j,mem_filter.mpr ⟨hj,b⟩,k,
    mem_filter.mpr ⟨hk,fun h ↦ b (same.mpr h)⟩,gap,pj,pk⟩).ne' zr

-- A positive hole fixes the only possible positive tail of a backward arc.
private lemma endpoint_shape
    (eq : vertexMass S z*D.weightedBeta S z + D.holeMoment S z =
      vertexMass S z*D.weightedGamma S z) (pos : 0 < D.holeMoment S z) :
    (∃ i ∈ S, ∃ j ∈ S, D.gap i j ∧ 0 < z i ∧ 0 < z j ∧
      ∀ x ∈ S, 0 < z x → x = i ∨ x = j) ∨
    ∃ i j k l, D.CycleSupport S z i j k l ∧ z i = z k ∧ z j = z l := by
  have piv := endpoint_pivots D S z hz eq
  have unique {i j k : V} (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S)
      (pi : 0 < z i) (pj : 0 < z j) (pk : 0 < z k)
      (g : D.gap i j) (f : D.gap i k) : j = k := by
    by_contra ne
    change j ≠ k at ne
    have nj : ¬ before D i j := not_or.mpr ⟨g.1.symm,g.2.2⟩
    have nk : ¬ before D i k := not_or.mpr ⟨f.1.symm,f.2.2⟩
    have jk : ¬ D.edge j k := by
      intro e
      exact (piv j hj pj).2 i hi k hk pi pk f
        (iff_of_false (not_or.mpr ⟨g.1,g.2.1⟩) (not_or.mpr ⟨ne.symm,D.asymm e⟩))
    have kj : ¬ D.edge k j := by
      intro e
      exact (piv k hk pk).2 i hi j hj pi pj g
        (iff_of_false (not_or.mpr ⟨f.1,f.2.1⟩) (not_or.mpr ⟨ne,D.asymm e⟩))
    exact (piv i hi pi).2 j hj k hk pj pk ⟨ne,jk,kj⟩ (iff_of_false nj nk)
  have price {i j : V} (hi : i ∈ S) (hj : j ∈ S) (pi : 0 < z i) (pj : 0 < z j)
      (g : D.gap i j) : D.weightedBeta S z = z j * D.middleMass S z j i := by
    rw [← (piv i hi pi).1,prodEdges,← OneArc.row D S z D.edge i,plane,
      sum_eq_single_of_mem j hj]
    · rw [middleMass,paths,sum_filter,mul_sum]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [OneArc.backward]
      by_cases p : D.edge j k ∧ D.edge k i
      · rw [ite_eq_left (And.intro g p),ite_eq_left p,mul_one]
      have no : ¬ (D.gap i j ∧ D.edge j k ∧ D.edge k i) := fun h ↦ p h.2
      simp only [ite_eq_right no,ite_eq_right p,mul_zero]
    intro k hk ne
    rcases (hz k hk).eq_or_lt with e | pk
    · simp [← e]
    have ng : ¬ D.gap i k := fun f ↦ ne (unique hi hk hj pi pk pj f g)
    simp [OneArc.backward,ng]
  obtain ⟨a,ha,c,hc,g,pa,pc⟩ := (D.moment_pos_iff S z hz).mp pos
  have middle {x : V} (hx : x ∈ S) (px : 0 < z x) (na : x ≠ a) (nc : x ≠ c) :
      (D.edge a x ∧ D.edge x c) ∨ (D.edge c x ∧ D.edge x a) := by
    have sep := (piv x hx px).2 a ha c hc pa pc g
    by_cases ax : D.edge a x
    · have cx : ¬ D.edge c x := fun e ↦ sep (iff_of_true (Or.inr ax) (Or.inr e))
      exact .inl ⟨ax,by
        by_contra xc
        exact na (unique hc hx ha pc px pa ⟨nc.symm,cx,xc⟩ (D.flip g))⟩
    have cx : D.edge c x := by
      by_contra e
      exact sep (iff_of_false (not_or.mpr ⟨na.symm,ax⟩) (not_or.mpr ⟨nc.symm,e⟩))
    exact .inr ⟨cx,by
      by_contra xa
      exact nc (unique ha hx hc pa px pc ⟨na.symm,ax,xa⟩ g)⟩
  by_cases pair : ∀ x ∈ S, 0 < z x → x = a ∨ x = c
  · exact .inl ⟨a,ha,c,hc,g,pa,pc,pair⟩
  obtain ⟨x,hx,px,na,nc⟩ : ∃ x ∈ S, 0 < z x ∧ x ≠ a ∧ x ≠ c := by
    by_contra none
    apply pair
    intro x hx px
    by_cases e : x = a
    · exact Or.inl e
    apply Or.inr
    by_contra f
    exact none ⟨x,hx,px,e,f⟩
  have positive {i j : V} (ij : D.edge i x) (xj : D.edge x j) :
      0 < D.middleMass S z i j :=
    sum_pos' (fun k (hk : k ∈ D.paths S i j) ↦ hz k (mem_filter.mp hk).1)
      ⟨x,mem_filter.mpr ⟨hx,ij,xj⟩,px⟩
  have ac := price ha hc pa pc g
  have ca := price hc ha pc pa (D.flip g)
  have pbeta : 0 < D.weightedBeta S z := by
    rcases middle hx px na nc with ⟨ax,xc⟩ | ⟨cx,xa⟩
    · rw [ca]; exact mul_pos pa (positive ax xc)
    rw [ac]; exact mul_pos pc (positive cx xa)
  have path {i j : V} (p : 0 < D.middleMass S z i j) :
      ∃ y ∈ S, 0 < z y ∧ D.edge i y ∧ D.edge y j := by
    obtain ⟨y,hy,py⟩ := (sum_pos_iff_of_nonneg
      (fun y (hy : y ∈ D.paths S i j) ↦ hz y (mem_filter.mp hy).1)).mp p
    exact ⟨y,(mem_filter.mp hy).1,py,(mem_filter.mp hy).2⟩
  obtain ⟨b,hb,pb,ab,bc⟩ := path (pos_of_mul_pos_right (pbeta.trans_eq ca) pa.le)
  obtain ⟨d,hd,pd,cd,da⟩ := path (pos_of_mul_pos_right (pbeta.trans_eq ac) pc.le)
  have bd := D.cycle_gap bc cd da ab
  have s : D.CycleSupport S z a b c d := by
    refine ⟨⟨ha,pa⟩,⟨hb,pb⟩,⟨hc,pc⟩,⟨hd,pd⟩,?_,ab,bc,cd,da⟩
    intro y hy py
    by_cases u : y = a
    · exact .inl u
    by_cases v : y = c
    · exact .inr (.inr (.inl v))
    rcases middle hy py u v with ⟨ay,yc⟩ | ⟨cy,ya⟩
    · exact .inr (.inl (unique hd hy hb pd py pb
        (D.flip (D.cycle_gap yc cd da ay)) (D.flip bd)))
    exact .inr (.inr (.inr (unique hb hy hd pb py pd (D.cycle_gap bc cy ya ab) bd)))
  have db := price hd hb pd pb (D.flip bd)
  have s' := D.cycle_rotate S z s
  rw [D.cycle_middle S z hz s] at ca
  rw [D.cycle_middle S z hz s'] at db
  rw [D.cycle_middle S z hz (D.cycle_rotate S z s')] at ac
  refine .inr ⟨a,b,c,d,s,?_,?_⟩
  · apply mul_right_cancel₀ pb.ne'
    exact ca.symm.trans (db.trans (mul_comm (z b) (z c)))
  apply mul_left_cancel₀ pc.ne'
  exact (mul_comm (z c) (z b)).trans (db.symm.trans ac)

private lemma endpoint_pair {i j : V} (hi : i ∈ S) (hj : j ∈ S) (g : D.gap i j)
    (cover : ∀ x ∈ S, 0 < z x → x = i ∨ x = j) :
    vertexMass S z*D.weightedBeta S z + D.holeMoment S z =
      vertexMass S z*D.weightedGamma S z := by
  have two (f : V → ℝ) (zero : ∀ x ∈ S, z x = 0 → f x = 0) :
      ∑ x ∈ S, f x = f i + f j := by
    have sub : ({i,j} : Finset V) ⊆ S := by
      intro x hx
      rcases mem_insert.mp hx with rfl | e
      · exact hi
      exact (mem_singleton.mp e).symm ▸ hj
    have ne : i ∉ ({j} : Finset V) := fun e ↦ g.1 (mem_singleton.mp e)
    rw [← sum_subset sub (fun x hx h ↦ zero x hx (le_antisymm (le_of_not_gt fun p ↦
      h (by simpa using cover x hx p)) (hz x hx))),sum_insert ne,sum_singleton]
  have mass : vertexMass S z = z i + z j := two z fun _ _ e ↦ e
  have row (x : V) : D.incidentMass S z x =
      (if D.gap x i then z x*z i else 0) + (if D.gap x j then z x*z j else 0) := by
    rw [D.incident_eq]
    exact two (fun y ↦ if D.gap x y then z x*z y else 0) fun y _ e ↦ by simp [e]
  have count : (∑ x ∈ S, D.incidentMass S z x) = 2*D.weightedGamma S z := by
    rw [← D.prodHoles_weighted]
    simp only [incident_eq,prodHoles]
  rw [two (D.incidentMass S z) (fun x _ e ↦ by simp [row,e])] at count
  have moment : D.holeMoment S z = vertexMass S z*D.weightedGamma S z := by
    rw [holeMoment,two (fun x ↦ z x * D.incidentMass S z x) (fun x _ e ↦ by simp [e]),mass]
    simp [row,g,D.flip g] at count ⊢
    linarith only [congrArg ((z i + z j) * ·) count]
  obtain ⟨F,hf,cost⟩ := D.weighted_minimum S z
  have nn : 0 ≤ D.weightedBeta S z := by
    rw [← cost]
    exact sum_nonneg fun p hp ↦ by
      obtain ⟨u,v⟩ := mem_product.mp (mem_filter.mp (hf.1 hp)).1
      exact mul_nonneg (hz _ u) (hz _ v)
  exact le_antisymm (D.fair_weighted_feedback S z hz)
    (by linarith only [moment,mul_nonneg (show 0 ≤ vertexMass S z from sum_nonneg hz) nn])

/-- Appendix B.3 classifies equality in the finite feedback bound of Theorem 10. Zero hole price
always gives equality. For positive hole price and 173/246 ≤ t < 1, equality holds exactly when
the positive support is a directed four-cycle with equal masses. At t = 1 and positive hole
price, equality holds exactly when the positive support is a single missing pair or a directed
four-cycle with equal opposite masses. -/
theorem weighted_feedback_equality_at (t : ℝ) (lo : 173/246 ≤ t) (hi : t ≤ 1) :
    vertexMass S z*D.weightedBeta S z + (2*t-1)*D.holeMoment S z =
      t*vertexMass S z*D.weightedGamma S z ↔
    D.weightedGamma S z = 0 ∨ D.EqualCycle S z ∨
      t = 1 ∧ ((∃ i ∈ S, ∃ j ∈ S, D.gap i j ∧ 0 < z i ∧ 0 < z j ∧
        ∀ x ∈ S, 0 < z x → x = i ∨ x = j) ∨
        ∃ i j k l, D.CycleSupport S z i j k l ∧ z i = z k ∧ z j = z l) := by
  constructor
  · intro eq
    rcases hi.eq_or_lt with e | lt
    · subst t
      rcases (D.moment_nn S z hz).eq_or_lt with zero | pos
      · exact .inl ((D.moment_zero_iff S z hz).mp zero.symm)
      exact .inr (.inr ⟨rfl,endpoint_shape D S z hz (by linarith only [eq]) pos⟩)
    have primary := (D.primary_weighted_feedback S z hz).2
    have rev := mul_le_mul_of_nonneg_left (D.fair_weighted_feedback S z hz)
      (sub_nonneg.mpr lo)
    have tight := le_antisymm primary (by
      apply le_of_mul_le_mul_left _ (sub_pos.mpr lt)
      linarith only [eq,rev])
    rcases (D.primary_equality S z hz).mp tight with zero | cycle
    · exact .inl zero
    exact .inr (.inl cycle)
  rintro (zero | cycle | ⟨rfl,pair | alt⟩)
  · have h := (D.primary_equality S z hz).mpr (.inl zero)
    rw [zero,(D.moment_zero_iff S z hz).mpr zero] at h ⊢
    linarith only [h]
  · obtain ⟨i,j,k,l,s,x,y,w⟩ := cycle
    obtain ⟨m,g,h⟩ := D.cycle_prices S z hz s (x.trans y) (y.trans w)
    rw [m,g,h,D.cycle_minimum S z hz s (x.trans y) (y.trans w),x]
    ring
  · obtain ⟨i,hi',j,hj,g,_,_,cover⟩ := pair
    linarith only [endpoint_pair D S z hz hi' hj g cover]
  obtain ⟨i,j,k,l,s,x,y⟩ := alt
  obtain ⟨m,g,h⟩ := D.cycle_prices S z hz s x y
  rw [m,g,h,D.cycle_minimum S z hz s x y]
  ring

end CycleBound.Graph
