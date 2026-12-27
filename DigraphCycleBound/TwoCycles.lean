module

public import DigraphCycleBound.BetaRecursion
public import DigraphCycleBound.OrderedCycles
public import DigraphCycleBound.Proof.WeightedRecursion
import DigraphCycleBound.Equality
import Mathlib.Data.Rat.BigOperators

@[expose] public section

/-! Appendix G joins two directed four-cycles by sending every arc between them from the first
to the second. At unit masses either placement of the vertex opposite any pivot gives equality
in the three-block split (8), yet the minimum of two deletions leaves slack at all three slopes
of Appendix A. Read Equality.lean next for the equality cases of Proposition 9. -/

open Finset
open scoped Classical
noncomputable section
namespace CycleBound.Graph.OrderedCycles.TwoCycles

open CycleBound.Internal (Scale)

/-- A single copy of the cycle in the ordered join. -/
def layer (k : ℕ) : Finset Vertex := ({k} : Finset ℕ) ×ˢ FourCycle.vertices

/-- Restricting a ranking to copy k gives exactly the same count of arcs whose ranks fail to
increase as on the four-cycle alone. -/
lemma layer_losses (k : ℕ) (p : Vertex → ℚ) :
    graph.losses p (layer k) (layer k) =
      FourCycle.four.losses (fun a ↦ p (k,a)) FourCycle.vertices FourCycle.vertices := by
  simp only [losses,layer,sum_product,sum_singleton,same,FourCycle.four]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ if_congr Iff.rfl rfl rfl

/-- Each copy needs exactly one deletion, so each side of the cut between intact copies
contributes one to the minimum. -/
lemma layer_beta (k : ℕ) : (graph.beta (layer k) : ℚ) = 1 := by
  apply le_antisymm
  · obtain ⟨p,_,he⟩ := FourCycle.four.beta_rank FourCycle.vertices
    have le := graph.beta_le_losses (layer k) (fun v ↦ p v.2)
    rw [layer_losses] at le
    change (graph.beta (layer k) : ℚ) ≤
      FourCycle.four.losses p FourCycle.vertices FourCycle.vertices at le
    rw [he,FourCycle.beta_eq] at le
    simpa using le
  obtain ⟨p,_,he⟩ := graph.beta_rank (layer k)
  rw [layer_losses] at he
  have le := FourCycle.four.beta_le_losses FourCycle.vertices (fun a ↦ p (k,a))
  rw [FourCycle.beta_eq,he] at le
  simpa using le

/-- The intact layers form a proper cut with no backward crossing arcs. -/
lemma layer_cut : Proper (vertices 2) (layer 0) (layer 1) ∧
    graph.edges (layer 1) (layer 0) = 0 := by
  refine ⟨⟨⟨(0,0),?_⟩,⟨(1,0),?_⟩,?_,?_⟩,?_⟩
  · simp [layer,FourCycle.vertices]
  · simp [layer,FourCycle.vertices]
  · apply disjoint_left.mpr
    rintro ⟨i,a⟩ hx hy
    simp only [layer,mem_product,mem_singleton] at hx hy
    omega
  · ext x
    by_cases h : x.2 ∈ FourCycle.vertices
    · simp only [vertices,layer,mem_product,mem_range,mem_union,mem_singleton,h,and_true]
      omega
    simp only [vertices,layer,mem_product,mem_union,h,and_false,or_false]
  simp only [edges,layer,sum_product,sum_singleton]
  exact sum_eq_zero fun _ _ ↦ sum_eq_zero fun _ _ ↦ by simp [graph,arc]

/-- Each child requires one deletion and the cut adds nothing. -/
theorem beta_eq : graph.beta (vertices 2) = 2 := by
  obtain ⟨hp,zero⟩ := layer_cut
  have lo := graph.add_beta_le (vertices 2) hp
  have hi := graph.beta_le_cut (vertices 2) hp
  rw [layer_beta,layer_beta] at lo
  rw [zero,layer_beta,layer_beta] at hi
  have h : (graph.beta (vertices 2) : ℚ) = 2 := by linarith only [lo,hi]
  exact_mod_cast h

/-- The two diagonals in each copy account for all four holes of the join in Appendix G. -/
theorem gamma_eq : graph.gamma (vertices 2) = 4 := by
  norm_num [OrderedCycles.holes]

/-- Read the pivot's copy cyclically, starting at the pivot. -/
lemma around {i : Vertex} (hi : i ∈ vertices 2) :
    ∃ a b c : Vertex, a ∈ vertices 2 ∧ b ∈ vertices 2 ∧ c ∈ vertices 2 ∧
      graph.edge i a ∧ graph.edge a b ∧ graph.edge b c ∧ graph.edge c i ∧
      ∀ x ∈ vertices 2, x.1 = i.1 → x = i ∨ x = a ∨ x = b ∨ x = c := by
  rcases i with ⟨k,d⟩
  obtain ⟨hk,hd⟩ := mem_product.mp hi
  change d ∈ FourCycle.vertices at hd
  have rot : ∃ a b c : ℕ,
      (∀ x ∈ FourCycle.vertices, x = d ∨ x = a ∨ x = b ∨ x = c) ∧
      a ∈ FourCycle.vertices ∧ b ∈ FourCycle.vertices ∧ c ∈ FourCycle.vertices ∧
      FourCycle.E d a ∧ FourCycle.E a b ∧ FourCycle.E b c ∧ FourCycle.E c d := by
    simp only [FourCycle.vertices,mem_insert,mem_singleton] at hd
    simp only [FourCycle.vertices,mem_insert,mem_singleton,FourCycle.E]
    rcases hd with rfl | rfl | rfl | rfl
    · exact ⟨1,2,3,fun x hx ↦ by omega,by omega⟩
    · exact ⟨2,3,0,fun x hx ↦ by omega,by omega⟩
    · exact ⟨3,0,1,fun x hx ↦ by omega,by omega⟩
    exact ⟨0,1,2,fun x hx ↦ by omega,by omega⟩
  obtain ⟨a,b,c,cover,ha,hb,hc,ia,ab,bc,ci⟩ := rot
  refine ⟨(k,a),(k,b),(k,c),mem_product.mpr ⟨hk,ha⟩,mem_product.mpr ⟨hk,hb⟩,
    mem_product.mpr ⟨hk,hc⟩,(same k _ _).mpr ia,(same k _ _).mpr ab,
    (same k _ _).mpr bc,(same k _ _).mpr ci,?_⟩
  rintro ⟨l,x⟩ hx e
  change l = k at e
  subst l
  rcases cover x (mem_product.mp hx).2 with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  exact Or.inr (Or.inr (Or.inr rfl))

/-- A vertex lies on one of the two flanks exactly when it belongs to S and differs from the
pivot. -/
lemma flank_mem {V : Type*} {D : Graph V} {S L T : Finset V} {i : V}
    (hf : D.Flanks S i L T) (x : V) :
    x ∈ L ∨ x ∈ T ↔ x ≠ i ∧ x ∈ S := by
  rw [← mem_union,hf.2.1,mem_erase]

/-- Every vertex in an earlier copy lies on the left, and every vertex
in a later copy lies on the right. -/
theorem forced_layers {i : Vertex} {L T : Finset Vertex}
    (hf : graph.Flanks (vertices 2) i L T) :
    (∀ x ∈ vertices 2, x.1 < i.1 → x ∈ L) ∧
    (∀ x ∈ vertices 2, i.1 < x.1 → x ∈ T) := by
  constructor
  · intro x hx h
    have side := (flank_mem hf x).mpr ⟨fun e ↦ h.ne (congrArg Prod.fst e),hx⟩
    exact side.resolve_right (fun u ↦ hf.2.2.2 x u (Or.inl h))
  intro x hx h
  have side := (flank_mem hf x).mpr ⟨fun e ↦ h.ne' (congrArg Prod.fst e),hx⟩
  exact side.resolve_left (fun u ↦ hf.2.2.1 x u (Or.inl h))

/-- Putting all nonneighbors on the left or all on the right realizes
both placements for any specified nonneighbor. -/
lemma place_gap {V : Type*} {D : Graph V} {S : Finset V} {i b : V}
    (hb : b ∈ S) (ib : D.gap i b) :
    (∃ L T, D.Flanks S i L T ∧ b ∈ L) ∧ (∃ L T, D.Flanks S i L T ∧ b ∈ T) := by
  let A := S.erase i
  have mem : b ∈ A := mem_erase.mpr ⟨ib.1.symm,hb⟩
  have build (P : V → Prop) (l : ∀ x, D.edge x i → P x)
      (r : ∀ x, D.edge i x → ¬P x) :
      ∃ L T, D.Flanks S i L T ∧ (P b → b ∈ L) ∧ (¬P b → b ∈ T) := by
    refine ⟨A.filter P,A.filter (fun x ↦ ¬P x),?_,fun h ↦ mem_filter.mpr ⟨mem,h⟩,
      fun h ↦ mem_filter.mpr ⟨mem,h⟩⟩
    refine ⟨disjoint_left.mpr ?_,?_,?_,?_⟩
    · intro x hx hy
      exact (mem_filter.mp hy).2 (mem_filter.mp hx).2
    · change _ = A
      ext x
      by_cases h : P x <;> simp [h]
    · exact fun x hx e ↦ r x e (mem_filter.mp hx).2
    exact fun x hx e ↦ (mem_filter.mp hx).2 (l x e)
  obtain ⟨L,T,hf,h,_⟩ := build (fun x ↦ ¬D.edge i x) (fun _ e ↦ D.asymm e) (fun _ e f ↦ f e)
  obtain ⟨U,W,hg,_,g⟩ := build (fun x ↦ D.edge x i) (fun _ e ↦ e) (fun _ e ↦ D.asymm e)
  exact ⟨⟨L,T,hf,h ib.2.1⟩,⟨U,W,hg,g ib.2.2⟩⟩

/-- Both choices of side for the opposite vertex are feasible at every pivot. -/
theorem both_placements {i : Vertex} (hi : i ∈ vertices 2) :
    ∃ b ∈ vertices 2, graph.gap i b ∧
      (∃ L T, graph.Flanks (vertices 2) i L T ∧ b ∈ L) ∧
      (∃ L T, graph.Flanks (vertices 2) i L T ∧ b ∈ T) := by
  obtain ⟨a,b,c,_,hb,_,ia,ab,bc,ci,_⟩ := around hi
  have ib := graph.cycle_gap ia ab bc ci
  exact ⟨b,hb,ib,place_gap hb ib⟩

/-- Count a relation with just one contributing ordered pair. -/
lemma one_pair {T L : Finset Vertex} (R : Vertex → Vertex → Prop)
    {u v : Vertex} (hu : u ∈ T) (hv : v ∈ L) (e : R u v)
    (uniq : ∀ x ∈ T, ∀ y ∈ L, R x y → x = u ∧ y = v) :
    (∑ x ∈ T, ∑ y ∈ L, if R x y then (1:ℚ) else 0) = 1 := by
  rw [sum_eq_single_of_mem u hu]
  · rw [sum_eq_single_of_mem v hv]
    · exact ite_eq_left e
    intro y hy ne
    exact ite_eq_right fun h ↦ ne (uniq u hu y hy h).2
  intro x hx ne
  exact sum_eq_zero fun y hy ↦ ite_eq_right fun h ↦ ne (uniq x hx y hy h).1

/-- Every forced split has one backward arc, one outer hole and one
incident hole. The pivot is separate from both flanks. -/
theorem split_counts {i : Vertex} (hi : i ∈ vertices 2) {L T : Finset Vertex}
    (hf : graph.Flanks (vertices 2) i L T) :
    graph.edges T L = 1 ∧ graph.missing T L = 1 ∧ graph.count (vertices 2) i = 1 := by
  obtain ⟨a,b,c,ha,hb,hc,ia,ab,bc,ci,cover⟩ := around hi
  have ib := graph.cycle_gap ia ab bc ci
  have ac := graph.cycle_gap ab bc ci ia
  have mem := flank_mem hf
  obtain ⟨hd,_,hl,ht⟩ := hf
  have sides (x : Vertex) (hx : x ∈ vertices 2) (ne : x ≠ i) : x ∈ L ∨ x ∈ T :=
    (mem x).mpr ⟨ne,hx⟩
  have at' : a ∈ T :=
    (sides a ha (graph.edge_ne ia).symm).resolve_left (fun h ↦ hl a h ia)
  have cl : c ∈ L := (sides c hc (graph.edge_ne ci)).resolve_right (fun h ↦ ht c h ci)
  have possible (x : Vertex) (hx : x ∈ T) (y : Vertex) (hy : y ∈ L)
      (h : ¬graph.edge y x) : (x = a ∨ x = b) ∧ (y = b ∨ y = c) := by
    have mx := (mem x).mp (Or.inr hx)
    have my := (mem y).mp (Or.inl hy)
    have ix : i.1 ≤ x.1 := le_of_not_gt fun lt ↦ ht x hx (Or.inl lt)
    have yi : y.1 ≤ i.1 := le_of_not_gt fun lt ↦ hl y hy (Or.inl lt)
    have xy : x.1 ≤ y.1 := le_of_not_gt fun lt ↦ h (Or.inl lt)
    have xs := (cover x mx.2 (by omega)).resolve_left mx.1
    have ys := (cover y my.2 (by omega)).resolve_left my.1
    have xc : x ≠ c := fun e ↦ ht x hx (e.symm ▸ ci)
    have ya : y ≠ a := fun e ↦ hl y hy (e.symm ▸ ia)
    exact ⟨xs.elim Or.inl (fun z ↦ Or.inr (z.resolve_right xc)),ys.resolve_left ya⟩
  have gap : graph.missing T L = 1 := by
    refine one_pair graph.gap at' cl ac ?_
    intro x hx y hy g
    rcases possible x hx y hy g.2.2 with ⟨rfl | rfl,rfl | rfl⟩
    · exact (g.2.1 ab).elim
    · exact ⟨rfl,rfl⟩
    · exact (g.1 rfl).elim
    exact (g.2.1 bc).elim
  have cost : graph.edges T L = 1 := by
    rcases sides b hb ib.1.symm with bl | bt
    · refine one_pair graph.edge at' bl ab ?_
      intro x hx y hy e
      obtain ⟨xa,yb⟩ := possible x hx y hy (graph.asymm e)
      have ex := xa.resolve_right (fun eq ↦ disjoint_left.mp hd bl (eq ▸ hx))
      refine ⟨ex,yb.resolve_right ?_⟩
      intro ey
      rw [ex,ey] at e
      exact ac.2.1 e
    refine one_pair graph.edge bt cl bc ?_
    intro x hx y hy e
    obtain ⟨xa,yb⟩ := possible x hx y hy (graph.asymm e)
    have ey := yb.resolve_left (fun eq ↦ disjoint_left.mp hd (show b ∈ L from eq ▸ hy) bt)
    refine ⟨xa.resolve_left ?_,ey⟩
    intro ex
    rw [ex,ey] at e
    exact ac.2.1 e
  refine ⟨cost,gap,?_⟩
  unfold Graph.count
  rw [sum_eq_single_of_mem b hb]
  · exact ite_eq_left ib
  intro x hx ne
  apply ite_eq_right
  intro g
  have sameLayer : x.1 = i.1 :=
    le_antisymm (le_of_not_gt fun lt ↦ g.2.1 (Or.inl lt))
      (le_of_not_gt fun lt ↦ g.2.2 (Or.inl lt))
  rcases cover x hx sameLayer with rfl | rfl | rfl | rfl
  · exact g.1 rfl
  · exact g.2.1 ia
  · exact ne rfl
  exact g.2.2 ci

/-- With unit masses the eight vertices give W = 8, the four holes give γ_z = 4 and H = 8, and
the minimum deletion price β_z is two. -/
theorem prices :
    vertexMass (vertices 2) (fun _ ↦ (1:ℝ)) = 8 ∧
    graph.holeMoment (vertices 2) (fun _ ↦ (1:ℝ)) = 8 ∧
    graph.weightedBeta (vertices 2) (fun _ ↦ 1) = 2 ∧
    graph.weightedGamma (vertices 2) (fun _ ↦ 1) = 4 := by
  rw [graph.holeMoment_unit,graph.weightedBeta_unit,graph.weightedGamma_unit,beta_eq,gamma_eq]
  norm_num [vertexMass,order]

/-- For every pivot in the join, the backward arc and the two separated holes give equality in
(8) for all real p and q. -/
theorem split_eq (p q : ℝ) {i : Vertex} (hi : i ∈ vertices 2) {L T : Finset Vertex}
    (hf : graph.Flanks (vertices 2) i L T) :
    let z := fun _ : Vertex ↦ (1:ℝ)
    q*vertexMass (vertices 2) z*graph.prodEdges z T L + (2*p-q)*graph.holeMoment (vertices 2) z =
      p*vertexMass (vertices 2) z*(graph.prodHoles z T L+graph.incidentMass (vertices 2) z i) := by
  obtain ⟨e,u,h⟩ := split_counts hi hf
  have E : graph.prodEdges (fun _ ↦ (1:ℝ)) T L = (graph.edges T L : ℝ) := by
    simp only [prodEdges,edges,Rat.cast_sum,one_mul]
    exact sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ by
      by_cases a : graph.edge x y <;> simp [a]
  have U : graph.prodHoles (fun _ ↦ (1:ℝ)) T L = (graph.missing T L : ℝ) := by
    simp only [prodHoles,missing,Rat.cast_sum,one_mul]
    exact sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ by
      by_cases a : graph.gap x y <;> simp [a]
  have I : graph.incidentMass (vertices 2) (fun _ ↦ (1:ℝ)) i =
      (graph.count (vertices 2) i : ℝ) := by
    simp only [incident_eq,Graph.count,Rat.cast_sum,one_mul]
    exact sum_congr rfl fun x _ ↦ by by_cases a : graph.gap i x <;> simp [a]
  dsimp only
  rw [prices.1,prices.2.1,E,U,I,e,u,h]
  push_cast
  ring

/-- The same equation in the rational unit counts, with H = 2γ. -/
theorem unit_split_eq (p q : ℚ) {i : Vertex} (hi : i ∈ vertices 2) {L T : Finset Vertex}
    (hf : graph.Flanks (vertices 2) i L T) :
    q*((vertices 2).card : ℚ)*graph.edges T L + (4*p-2*q)*graph.gamma (vertices 2) =
      p*((vertices 2).card : ℚ)*(graph.missing T L+graph.count (vertices 2) i) := by
  obtain ⟨e,u,h⟩ := split_counts hi hf
  rw [order,e,u,h,gamma_eq]
  push_cast
  ring

/-- At each of the three slopes in Appendix A, the minimum price of two deletions makes the
finite feedback bound (7) strict despite equality in every split (8). -/
theorem strict_minimum (τ : Scale) :
    let z := fun _ : Vertex ↦ (1:ℝ)
    τ.q ℝ*vertexMass (vertices 2) z*graph.weightedBeta (vertices 2) z +
      (2*τ.p ℝ-τ.q ℝ)*graph.holeMoment (vertices 2) z <
      τ.p ℝ*vertexMass (vertices 2) z*graph.weightedGamma (vertices 2) z := by
  dsimp only
  rw [prices.1,prices.2.1,prices.2.2.1,prices.2.2.2]
  cases τ <;> norm_num [Scale.p,Scale.q]

/-- The two deletions and four holes in Appendix G give strict inequalities in both feedback
bounds (2) of Theorem 1. -/
theorem feedback_strict :
    246*((vertices 2).card : ℚ)*(graph.beta (vertices 2) : ℚ)+200*graph.gamma (vertices 2) <
      173*((vertices 2).card : ℚ)*graph.gamma (vertices 2) ∧
    246*(graph.beta (vertices 2) : ℚ) < 173*graph.gamma (vertices 2) := by
  rw [order,beta_eq,gamma_eq]
  norm_num

end CycleBound.Graph.OrderedCycles.TwoCycles
