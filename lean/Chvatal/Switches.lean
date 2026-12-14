import Chvatal.Hamiltonian

/-!
# Assembling the terminal paths and the two states of each switch

The input to `SwitchAssembly.isHamiltonian` is the configuration just before
the states are chosen in Section 10. Supply both pairs of paths in each
switch, disjoint paths pairing all terminals outside the switches, and a
connected graph on the switches whose edges are witnessed by these exterior
paths. Each exterior path must have an internal vertex, and their interiors
must partition the vertices outside the switches.

The proof constructs every state as a subgraph of the host. It checks the
degrees using the two path families and proves that changing one Boolean
choice has exactly the path data needed by `SwitchChange`.
-/

namespace Chvatal

open SimpleGraph

variable {V I J K : Type*} {G H : SimpleGraph V}

/-- A nontrivial simple path, with an orientation for naming its ends. -/
structure SwitchPath (G : SimpleGraph V) where
  src : V
  dst : V
  walk : G.Walk src dst
  simple : walk.IsPath
  ne : src ≠ dst

namespace SwitchPath

variable (p : SwitchPath G)

def vertices : Set V := {x | x ∈ p.walk.support}

def ends : Set V := {x | x = p.src ∨ x = p.dst}

def graph : SimpleGraph V := p.walk.toSubgraph.spanningCoe

lemma ends_subset : p.ends ⊆ p.vertices := by
  rintro x (rfl | rfl)
  · exact p.walk.start_mem_support
  · exact p.walk.end_mem_support

lemma vertex_of_adj {x y : V} (e : p.graph.Adj x y) : x ∈ p.vertices :=
  Walk.mem_support_of_adj_toSubgraph e

lemma degree_end {x : V} (hx : x ∈ p.ends) : (p.graph.neighborSet x).ncard = 1 := by
  change (p.walk.toSubgraph.neighborSet x).ncard = 1
  have hn : ¬p.walk.Nil := Walk.not_nil_of_ne p.ne
  rcases hx with rfl | rfl
  · rw [p.simple.neighborSet_toSubgraph_startpoint hn, Set.ncard_singleton]
  · rw [p.simple.neighborSet_toSubgraph_endpoint hn, Set.ncard_singleton]

lemma degree_internal {x : V} (hx : x ∈ p.vertices) (hn : x ∉ p.ends) :
    (p.graph.neighborSet x).ncard = 2 := by
  obtain ⟨i, hi, hl⟩ := Walk.mem_support_iff_exists_getVert.mp hx
  have hi₀ : i ≠ 0 := by
    rintro rfl
    exact hn (.inl (by simpa using hi.symm))
  have hi₁ : i ≠ p.walk.length := by
    intro he
    rw [he, Walk.getVert_length] at hi
    exact hn (.inr hi.symm)
  rw [← hi]
  exact p.simple.ncard_neighborSet_toSubgraph_internal_eq_two hi₀ (lt_of_le_of_ne hl hi₁)

lemma not_adj_ends (hl : 2 ≤ p.walk.length) {x y : V} (hx : x ∈ p.ends) (hy : y ∈ p.ends) :
    ¬p.graph.Adj x y := by
  have h : ¬p.graph.Adj p.src p.dst := by
    intro e
    have he := p.simple.length_eq_one_of_mem_edges (Walk.adj_toSubgraph_iff_mem_edges.mp e)
    omega
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact p.graph.irrefl
  · exact h
  · exact fun e ↦ h e.symm
  · exact p.graph.irrefl

/-- View the path in any graph containing its edges. -/
def inGraph (h : p.graph ≤ H) : H.Walk p.src p.dst :=
  p.walk.transfer H fun _ he ↦ edgeSet_mono h (by
    rw [graph, Subgraph.edgeSet_spanningCoe, Walk.mem_edges_toSubgraph]
    exact he)

lemma inGraph_support (h : p.graph ≤ H) : (p.inGraph h).support = p.walk.support :=
  Walk.support_transfer _ _

lemma inGraph_adj (h : p.graph ≤ H) {x y : V} :
    (p.inGraph h).toSubgraph.Adj x y ↔ p.graph.Adj x y := by
  change (p.inGraph h).toSubgraph.Adj x y ↔ p.walk.toSubgraph.Adj x y
  rw [Walk.adj_toSubgraph_iff_mem_edges, Walk.adj_toSubgraph_iff_mem_edges,
    inGraph, Walk.edges_transfer]

lemma inGraph_path (h : p.graph ≤ H) : (p.inGraph h).IsPath :=
  (Walk.isPath_transfer _).mpr p.simple

lemma reaches (h : p.graph ≤ H) {x y : V} (hx : x ∈ p.vertices) (hy : y ∈ p.vertices) :
    H.Reachable x y := by
  classical
  have hr (z) (hz : z ∈ p.vertices) : H.Reachable p.src z :=
    ((p.inGraph h).takeUntil z (by rw [p.inGraph_support]; exact hz)).reachable
  exact (hr x hx).symm.trans (hr y hy)

/-- Edge union on the host vertex type, including vertices on no path. -/
def unionGraph (P : K → SwitchPath G) : SimpleGraph V := ⨆ k, (P k).graph

def Separated (P : K → SwitchPath G) : Prop :=
  Pairwise fun i j ↦ Disjoint (P i).vertices (P j).vertices

variable {P : K → SwitchPath G}

lemma unionGraph_le (P : K → SwitchPath G) : unionGraph P ≤ G :=
  iSup_le fun k ↦ (P k).walk.toSubgraph.spanningCoe_le

lemma le_unionGraph (P : K → SwitchPath G) (k) : (P k).graph ≤ unionGraph P :=
  le_iSup (fun i ↦ (P i).graph) k

lemma Separated.neighbors (h : Separated P) {k : K} {x : V} (hx : x ∈ (P k).vertices) :
    (unionGraph P).neighborSet x = (P k).graph.neighborSet x := by
  ext y
  change (unionGraph P).Adj x y ↔ (P k).graph.Adj x y
  refine ⟨fun e ↦ ?_, fun e ↦ le_unionGraph P k e⟩
  obtain ⟨j, he⟩ := iSup_adj.mp e
  have hj : k = j := by
    by_contra hn
    exact Set.disjoint_left.mp (h hn) hx ((P j).vertex_of_adj he)
  exact hj.symm ▸ he

lemma Separated.degree_end (h : Separated P) {x : V} (hx : ∃ k, x ∈ (P k).ends) :
    ((unionGraph P).neighborSet x).ncard = 1 := by
  obtain ⟨k, hk⟩ := hx
  rw [h.neighbors ((P k).ends_subset hk)]
  exact (P k).degree_end hk

lemma Separated.degree_internal (h : Separated P) {x : V} (hx : ∃ k, x ∈ (P k).vertices)
    (hn : ¬∃ k, x ∈ (P k).ends) : ((unionGraph P).neighborSet x).ncard = 2 := by
  obtain ⟨k, hk⟩ := hx
  rw [h.neighbors hk]
  exact (P k).degree_internal hk fun he ↦ hn ⟨k, he⟩

lemma degree_outside {x : V} (hn : ¬∃ k, x ∈ (P k).vertices) :
    ((unionGraph P).neighborSet x).ncard = 0 := by
  have h : (unionGraph P).neighborSet x = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro y e
    obtain ⟨j, he⟩ := iSup_adj.mp e
    exact hn ⟨j, (P j).vertex_of_adj he⟩
  rw [h, Set.ncard_empty]

/-- Two disjoint families of paths with matching end sets and complementary
interiors form a two-factor. Length at least two on one side prevents an
edge from being counted in both families. -/
theorem degree_two [Finite V] {Q : J → SwitchPath G} (hp : Separated P) (hq : Separated Q)
    (he : ∀ x, (∃ j, x ∈ (Q j).ends) ↔ ∃ k, x ∈ (P k).ends)
    (hi : ∀ x, (∃ j, x ∈ (Q j).vertices ∧ x ∉ (Q j).ends) ↔ ¬∃ k, x ∈ (P k).vertices)
    (hl : ∀ j, 2 ≤ (Q j).walk.length) (x : V) :
    ((unionGraph P ⊔ unionGraph Q).neighborSet x).ncard = 2 := by
  have outsideEnd (j z) (hz : z ∈ (Q j).vertices) (hk : ∃ k, z ∈ (P k).vertices) :
      z ∈ (Q j).ends := by
    by_contra hn
    exact (hi z).mp ⟨j, hz, hn⟩ hk
  have hd : Disjoint ((unionGraph P).neighborSet x) ((unionGraph Q).neighborSet x) := by
    refine Set.disjoint_left.mpr fun y e f ↦ ?_
    obtain ⟨k, ek⟩ := iSup_adj.mp e
    obtain ⟨j, ej⟩ := iSup_adj.mp f
    exact (Q j).not_adj_ends (hl j)
      (outsideEnd j x ((Q j).vertex_of_adj ej) ⟨k, (P k).vertex_of_adj ek⟩)
      (outsideEnd j y ((Q j).vertex_of_adj ej.symm) ⟨k, (P k).vertex_of_adj ek.symm⟩) ej
  rw [neighborSet_sup, Set.ncard_union_eq hd]
  by_cases hend : ∃ j, x ∈ (Q j).ends
  · rw [hq.degree_end hend, hp.degree_end ((he x).mp hend)]
  have hn := mt (he x).mpr hend
  by_cases h : ∃ k, x ∈ (P k).vertices
  · have hq₀ : ¬∃ j, x ∈ (Q j).vertices := by
      rintro ⟨j, hj⟩
      exact hend ⟨j, outsideEnd j x hj h⟩
    rw [hp.degree_internal h hn, degree_outside hq₀]
  · obtain ⟨j, hj, _⟩ := (hi x).mpr h
    rw [degree_outside h, hq.degree_internal ⟨j, hj⟩ hend]

end SwitchPath

/-- Let a be one terminal and b(false), b(true) its two possible partners.
The remaining terminal d is paired with the unused b. -/
structure CycleSwitch (G : SimpleGraph V) where
  a : V
  b : Bool → V
  d : V
  vertices : Set V
  left : ∀ t, G.Walk a (b t)
  right : ∀ t, G.Walk (b t) d
  leftPath : ∀ t, (left t).IsPath
  rightPath : ∀ t, (right t).IsPath
  leftNe : ∀ t, a ≠ b t
  rightNe : ∀ t, b t ≠ d
  spans : ∀ t x, x ∈ vertices ↔ x ∈ (left t).support ∨ x ∈ (right (!t)).support
  separate : ∀ t x, x ∈ (left t).support → x ∉ (right (!t)).support

namespace CycleSwitch

variable (W : CycleSwitch G)

def terminals : Set V := {x | x = W.a ∨ x = W.d ∨ x = W.b false ∨ x = W.b true}

abbrev first (t : Bool) : SwitchPath G :=
  ⟨W.a, W.b t, W.left t, W.leftPath t, W.leftNe t⟩

abbrev second (t : Bool) : SwitchPath G :=
  ⟨W.b t, W.d, W.right t, W.rightPath t, W.rightNe t⟩

/-- At state t select the first path to b(t) and the second from b(!t). -/
def pair (t : Bool) : Bool → SwitchPath G
  | false => W.first t
  | true => W.second (!t)

lemma pair_vertices (t : Bool) (x : V) :
    (∃ k, x ∈ (W.pair t k).vertices) ↔ x ∈ W.vertices := by
  rw [W.spans t x]
  constructor
  · rintro ⟨(_ | _), hx⟩
    · exact .inl hx
    · exact .inr hx
  · rintro (hx | hx)
    · exact ⟨false, hx⟩
    · exact ⟨true, hx⟩

lemma pair_ends (t : Bool) (x : V) :
    (∃ k, x ∈ (W.pair t k).ends) ↔ x ∈ W.terminals := by
  cases t <;> simp [terminals, pair, first, second, SwitchPath.ends] <;> tauto

lemma pair_separated (t : Bool) : SwitchPath.Separated (W.pair t) := by
  intro i j h
  have hd : Disjoint (W.pair t false).vertices (W.pair t true).vertices :=
    Set.disjoint_left.mpr fun x hx ↦ W.separate t x hx
  cases i <;> cases j
  · exact (h rfl).elim
  · exact hd
  · exact hd.symm
  · exact (h rfl).elim

end CycleSwitch

/-- I indexes the switches and J the exterior paths. Links can be witnessed
in either orientation. A tree is sufficient and only connectivity is used. -/
structure SwitchAssembly (G : SimpleGraph V) (I J : Type*) where
  switches : I → CycleSwitch G
  exterior : J → SwitchPath G
  separate : Pairwise fun i j ↦ Disjoint (switches i).vertices (switches j).vertices
  disjoint : SwitchPath.Separated exterior
  ends : ∀ x, (∃ j, x ∈ (exterior j).ends) ↔ ∃ i, x ∈ (switches i).terminals
  interiors : ∀ x, (∃ j, x ∈ (exterior j).vertices ∧ x ∉ (exterior j).ends) ↔
    ¬∃ i, x ∈ (switches i).vertices
  long : ∀ j, 2 ≤ (exterior j).walk.length
  links : SimpleGraph I
  connected : links.Connected
  witness : ∀ i k, links.Adj i k → ∃ j, ∃ x ∈ (switches i).vertices,
    ∃ y ∈ (switches k).vertices, x ∈ (exterior j).vertices ∧ y ∈ (exterior j).vertices

namespace SwitchAssembly

open SwitchPath

variable (M : SwitchAssembly G I J)

/-- All the paths selected inside the switches. -/
def inside (σ : I → Bool) (k : I × Bool) : SwitchPath G :=
  (M.switches k.1).pair (σ k.1) k.2

lemma inside_vertices (σ : I → Bool) (x : V) :
    (∃ k, x ∈ (M.inside σ k).vertices) ↔ ∃ i, x ∈ (M.switches i).vertices := by
  constructor
  · rintro ⟨⟨i, t⟩, hx⟩
    exact ⟨i, ((M.switches i).pair_vertices (σ i) x).mp ⟨t, hx⟩⟩
  · rintro ⟨i, hx⟩
    obtain ⟨t, ht⟩ := ((M.switches i).pair_vertices (σ i) x).mpr hx
    exact ⟨(i, t), ht⟩

lemma inside_ends (σ : I → Bool) (x : V) :
    (∃ k, x ∈ (M.inside σ k).ends) ↔ ∃ i, x ∈ (M.switches i).terminals := by
  constructor
  · rintro ⟨⟨i, t⟩, hx⟩
    exact ⟨i, ((M.switches i).pair_ends (σ i) x).mp ⟨t, hx⟩⟩
  · rintro ⟨i, hx⟩
    obtain ⟨t, ht⟩ := ((M.switches i).pair_ends (σ i) x).mpr hx
    exact ⟨(i, t), ht⟩

lemma inside_separated (σ : I → Bool) : Separated (M.inside σ) := by
  rintro ⟨i, b⟩ ⟨k, c⟩ h
  by_cases hik : i = k
  · subst k
    exact (M.switches i).pair_separated (σ i) (show b ≠ c from fun hbc ↦ h (by rw [hbc]))
  · refine Set.disjoint_left.mpr fun x hx hy ↦ ?_
    exact Set.disjoint_left.mp (M.separate hik)
      (((M.switches i).pair_vertices (σ i) x).mp ⟨b, hx⟩)
      (((M.switches k).pair_vertices (σ k) x).mp ⟨c, hy⟩)

def factor (σ : I → Bool) : SimpleGraph V :=
  unionGraph (M.inside σ) ⊔ unionGraph M.exterior

lemma factor_le (σ : I → Bool) : M.factor σ ≤ G :=
  sup_le (unionGraph_le _) (unionGraph_le _)

lemma factor_degree [Finite V] (σ : I → Bool) (x : V) :
    ((M.factor σ).neighborSet x).ncard = 2 := by
  apply degree_two (M.inside_separated σ) M.disjoint _ _ M.long
  · exact fun z ↦ (M.ends z).trans (M.inside_ends σ z).symm
  · exact fun z ↦ (M.interiors z).trans (not_congr (M.inside_vertices σ z).symm)

lemma inside_le (σ : I → Bool) (k : I × Bool) : (M.inside σ k).graph ≤ M.factor σ :=
  le_sup_of_le_left (le_unionGraph _ _)

lemma exterior_le (σ : I → Bool) (j : J) : (M.exterior j).graph ≤ M.factor σ :=
  le_sup_of_le_right (le_unionGraph _ _)

/-- Every exterior vertex can follow its path to a switch in any state. -/
lemma cover (σ : I → Bool) (x : V) :
    ∃ i, ∃ y ∈ (M.switches i).vertices, (M.factor σ).Reachable x y := by
  by_cases hx : ∃ i, x ∈ (M.switches i).vertices
  · obtain ⟨i, hi⟩ := hx
    exact ⟨i, x, hi, .rfl⟩
  obtain ⟨j, hj, _⟩ := (M.interiors x).mpr hx
  have he : (M.exterior j).src ∈ (M.exterior j).ends := .inl rfl
  obtain ⟨k, hk⟩ := (M.inside_ends σ _).mpr ((M.ends _).mp ⟨j, he⟩)
  obtain ⟨i, hi⟩ := (M.inside_vertices σ _).mp ⟨k, (M.inside σ k).ends_subset hk⟩
  exact ⟨i, _, hi, (M.exterior j).reaches (M.exterior_le σ j) hj ((M.exterior j).ends_subset he)⟩

lemma link (σ : I → Bool) (i k) (e : M.links.Adj i k) :
    ∃ x ∈ (M.switches i).vertices, ∃ y ∈ (M.switches k).vertices,
      (M.factor σ).Reachable x y := by
  obtain ⟨j, x, hx, y, hy, hx', hy'⟩ := M.witness i k e
  exact ⟨x, hx, y, hy, (M.exterior j).reaches (M.exterior_le σ j) hx' hy'⟩

/-- Toggle just the indicated switch. Neither its vertex set nor any exterior
edge changes. The new paths realize the crossed pairing of the same ends. -/
lemma change (σ : I → Bool) (i) :
    ∃ τ, Nonempty (SwitchChange (M.factor σ) (M.factor τ) (M.switches i).vertices) := by
  classical
  let τ := Function.update σ i (!(σ i))
  have hi : τ i = !(σ i) := Function.update_self ..
  let W := M.switches i
  have hp : (W.first (σ i)).graph ≤ M.factor σ := M.inside_le σ (i, false)
  have hq : (W.second (!(σ i))).graph ≤ M.factor σ := M.inside_le σ (i, true)
  have hr : (W.first (!(σ i))).graph ≤ M.factor τ := by
    rw [← hi]
    exact M.inside_le τ (i, false)
  have hs : (W.second (σ i)).graph ≤ M.factor τ := by
    have h : (W.second (!(τ i))).graph ≤ M.factor τ := M.inside_le τ (i, true)
    rwa [hi, Bool.not_not] at h
  refine ⟨τ, ⟨{
    a := W.a
    b := W.b (σ i)
    c := W.b (!(σ i))
    d := W.d
    p := (W.first (σ i)).inGraph hp
    q := (W.second (!(σ i))).inGraph hq
    r := (W.first (!(σ i))).inGraph hr
    s := (W.second (σ i)).inGraph hs
    path_p := (W.first (σ i)).inGraph_path hp
    old := ?_
    new := ?_
    keep := ?_
  }⟩⟩
  · intro x
    rw [inGraph_support, inGraph_support]
    exact W.spans (σ i) x
  · intro x
    rw [inGraph_support, inGraph_support]
    have h := W.spans (!(σ i)) x
    rwa [Bool.not_not] at h
  · intro x y e ep eq
    rcases (sup_adj _ _ _ _).mp e with ein | eout
    · obtain ⟨⟨k, b⟩, ek⟩ := iSup_adj.mp ein
      by_cases hk : k = i
      · subst k
        cases b
        · exact (ep (((W.first (σ i)).inGraph_adj hp).mpr ek)).elim
        · exact (eq (((W.second (!(σ i))).inGraph_adj hq).mpr ek)).elim
      · apply M.inside_le τ (k, b)
        have hk' : τ k = σ k := Function.update_of_ne hk _ _
        change ((M.switches k).pair (τ k) b).graph.Adj x y
        rw [hk']
        exact ek
    · exact (sup_adj _ _ _ _).mpr (.inr eout)

include M in
/-- The concrete configuration at the end of Section 10 gives a Hamiltonian
cycle in the original host. -/
theorem isHamiltonian [Fintype V] [DecidableEq V] : G.IsHamiltonian :=
  isHamiltonian_of_switches M.factor (fun i ↦ (M.switches i).vertices) M.links
    M.connected M.factor_le M.factor_degree M.change M.cover M.link

end SwitchAssembly

end Chvatal
