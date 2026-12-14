import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Order.Preorder.Finite

/-!
# The complete graph and the last switch choices in Section 10

For each state of the switches, the chosen edges form a spanning two-factor.
We maximize the reachability relation over the states. If two paths of one
switch lie in different components, changing its pairing strictly enlarges
this relation. A connected graph of links between switches then suffices,
provided every component meets a switch.
-/

namespace Chvatal

open SimpleGraph

variable {V : Type*} {F G H : SimpleGraph V}

/-- In a connected finite two-factor the cycle through any vertex is spanning. -/
theorem exists_spanning_cycle [Finite V] (hc : F.Connected)
    (hdeg : ∀ v, (F.neighborSet v).ncard = 2) (v : V) :
    ∃ p : F.Walk v v, p.IsCycle ∧ ∀ x, x ∈ p.support := by
  have hcyc : F.IsCycles := fun {_} _ ↦ hdeg _
  have hn : (F.neighborSet v).Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by rw [hdeg]; decide)
  obtain ⟨p, hp, he⟩ := hcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (c := F.connectedComponentMk v) (v := v) rfl hn
  refine ⟨p, hp, fun x ↦ ?_⟩
  rw [← p.mem_verts_toSubgraph, he, ConnectedComponent.mem_supp_iff]
  exact ConnectedComponent.sound (hc x v)

/-- The repeated vertex of a closed walk is still present after removing its
first occurrence. This converts the spanning cycle into Mathlib's witness. -/
theorem exists_isHamiltonianCycle [Finite V] [DecidableEq V] (hc : F.Connected)
    (hdeg : ∀ v, (F.neighborSet v).ncard = 2) (v : V) :
    ∃ p : F.Walk v v, p.IsHamiltonianCycle := by
  obtain ⟨p, hp, hspan⟩ := exists_spanning_cycle hc hdeg v
  refine ⟨p, hp, hp.isPath_tail.isHamiltonian_of_mem (fun x ↦ ?_)⟩
  rw [Walk.support_tail_of_not_nil _ hp.not_nil]
  rcases (p.mem_support_iff).mp (hspan x) with rfl | hx
  · exact p.end_mem_tail_support hp.not_nil
  · exact hx

/-- A spanning two-factor is represented by a graph on the same vertex type. -/
theorem isHamiltonian_of_connected_twoFactor [Fintype V] [DecidableEq V]
    (hFG : F ≤ G) (hc : F.Connected) (hdeg : ∀ v, (F.neighborSet v).ncard = 2) :
    G.IsHamiltonian := by
  obtain ⟨v⟩ := hc.nonempty
  exact SimpleGraph.IsHamiltonian.mono hFG fun _ ↦ ⟨v, exists_isHamiltonianCycle hc hdeg v⟩

/-- Complete graphs of order at least three contain the cycle in any
enumeration of their vertices. -/
theorem isHamiltonian_top [Fintype V] [DecidableEq V] (hn : 3 ≤ Fintype.card V) :
    (⊤ : SimpleGraph V).IsHamiltonian := by
  have h : cycleGraph (Fintype.card V) ⊑ completeGraph V :=
    isContained_top_iff.mpr ⟨(Fintype.equivFin V).symm.toEmbedding⟩
  obtain ⟨v, p, hp, hl⟩ := (cycleGraph_isContained_iff hn).mp h
  exact fun _ ↦ ⟨v, p, Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨hp, hl⟩⟩

/-- Endpoints can be named so that the old pairs are ab, cd and the new
pairs are ac, bd. Only the first old path must be simple for the argument.
Edges outside the old paths are retained. -/
structure SwitchChange (F H : SimpleGraph V) (U : Set V) where
  a : V
  b : V
  c : V
  d : V
  p : F.Walk a b
  q : F.Walk c d
  r : H.Walk a c
  s : H.Walk b d
  path_p : p.IsPath
  old : ∀ x, x ∈ U ↔ x ∈ p.support ∨ x ∈ q.support
  new : ∀ x, x ∈ U ↔ x ∈ r.support ∨ x ∈ s.support
  keep : ∀ ⦃x y⦄, F.Adj x y → ¬p.toSubgraph.Adj x y → ¬q.toSubgraph.Adj x y → H.Adj x y

private lemma reachable_of_mem {x y z : V} {p : F.Walk x y} (hz : z ∈ p.support) :
    F.Reachable x z := by
  classical
  exact (p.takeUntil z hz).reachable

private lemma lift_reachable {I : Type*} {K : SimpleGraph I} {x y : I}
    (f : I → V) (hadj : ∀ i j, K.Adj i j → F.Reachable (f i) (f j))
    (h : K.Reachable x y) : F.Reachable (f x) (f y) := by
  rw [reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact .rfl
  | tail _ e ih => exact ih.trans (hadj _ _ e)

namespace SwitchChange

variable {U : Set V} (t : SwitchChange F H U)

include t in
lemma nonempty : U.Nonempty := ⟨t.a, (t.old _).mpr (.inl t.p.start_mem_support)⟩

lemma joined (h : F.Reachable t.a t.c) : ∀ x ∈ U, ∀ y ∈ U, F.Reachable x y := by
  have ha (x) (hx : x ∈ U) : F.Reachable t.a x := by
    rcases (t.old _).mp hx with hp | hq
    · exact reachable_of_mem hp
    · exact h.trans (reachable_of_mem hq)
  exact fun x hx y hy ↦ (ha x hx).symm.trans (ha y hy)

/-- If the old paths are on separate cycles, the rest of the first cycle
joins b to a without using any edge of either path. -/
lemma bypass [Finite V] (hcyc : F.IsCycles) (h : ¬F.Reachable t.a t.c) :
    H.Reachable t.b t.a := by
  suffices ∀ z, (F \ t.p.toSubgraph.spanningCoe).Reachable t.b z → H.Reachable t.b z from
    this _ (hcyc.reachable_sdiff_toSubgraph_spanningCoe t.p t.path_p)
  intro z hb
  rw [reachable_iff_reflTransGen] at hb
  induction hb with
  | refl => exact .rfl
  | @tail x y hbx e ih =>
    have hfx : F.Reachable t.b x :=
      ((reachable_iff_reflTransGen _ _).mpr hbx).mono sdiff_le
    rw [sdiff_adj, Subgraph.spanningCoe_adj] at e
    refine ih.trans (t.keep e.1 e.2 ?_).reachable
    intro eq
    have hcx : F.Reachable t.c x := reachable_of_mem (Walk.mem_support_of_adj_toSubgraph eq)
    exact h (t.p.reachable.trans (hfx.trans hcx.symm))

/-- The bypass and the two new paths put the entire switch in one component.
Every old edge thus still has connected ends, and a and c are newly joined. -/
theorem merges [Finite V] (hcyc : F.IsCycles) (h : ¬F.Reachable t.a t.c) :
    F.Reachable < H.Reachable := by
  have hab := (t.bypass hcyc h).symm
  have ha (x) (hx : x ∈ U) : H.Reachable t.a x := by
    rcases (t.new _).mp hx with hr | hs
    · exact reachable_of_mem hr
    · exact hab.trans (reachable_of_mem hs)
  have he (x y) (e : F.Adj x y) : H.Reachable x y := by
    by_cases ep : t.p.toSubgraph.Adj x y
    · have hp := Walk.mem_support_of_adj_toSubgraph ep
      have hp' := Walk.mem_support_of_adj_toSubgraph ep.symm
      exact (ha x ((t.old _).mpr (.inl hp))).symm.trans (ha y ((t.old _).mpr (.inl hp')))
    by_cases eq : t.q.toSubgraph.Adj x y
    · have hq := Walk.mem_support_of_adj_toSubgraph eq
      have hq' := Walk.mem_support_of_adj_toSubgraph eq.symm
      exact (ha x ((t.old _).mpr (.inr hq))).symm.trans (ha y ((t.old _).mpr (.inr hq')))
    exact (t.keep e ep eq).reachable
  exact lt_of_le_not_ge (fun _ _ hxy ↦ lift_reachable id he hxy)
    (fun hle ↦ h (hle _ _ t.r.reachable))

end SwitchChange

variable {S I : Type*} [Nonempty S]

/-- Every component must meet a switch, and a connected graph on the
switches records links in every state. The state space itself need not be
finite since only finitely many reachability relations occur. -/
theorem exists_connected_switch_state [Finite V] (A : S → SimpleGraph V)
    (U : I → Set V) (T : SimpleGraph I) (ht : T.Connected)
    (hcyc : ∀ σ, (A σ).IsCycles)
    (change : ∀ σ i, ∃ τ, Nonempty (SwitchChange (A σ) (A τ) (U i)))
    (cover : ∀ σ x, ∃ i, ∃ y ∈ U i, (A σ).Reachable x y)
    (link : ∀ σ i j, T.Adj i j → ∃ x ∈ U i, ∃ y ∈ U j, (A σ).Reachable x y) :
    ∃ σ, (A σ).Connected := by
  classical
  obtain ⟨σ, _, hmax⟩ := Set.Finite.exists_maximalFor'
    (fun σ ↦ (A σ).Reachable) Set.univ (Set.toFinite _) Set.univ_nonempty
  have joined (i) : ∀ x ∈ U i, ∀ y ∈ U i, (A σ).Reachable x y := by
    obtain ⟨τ, ⟨t⟩⟩ := change σ i
    apply t.joined
    by_contra hn
    have hlt := t.merges (hcyc σ) hn
    exact hlt.not_ge (hmax (Set.mem_univ τ) hlt.le)
  have hne (i) : (U i).Nonempty := by
    obtain ⟨_, ⟨t⟩⟩ := change σ i
    exact t.nonempty
  choose z hz using hne
  have hedge (i j) (e : T.Adj i j) : (A σ).Reachable (z i) (z j) := by
    obtain ⟨x, hx, y, hy, hxy⟩ := link σ i j e
    exact (joined i _ (hz i) x hx).trans (hxy.trans (joined j y hy _ (hz j)))
  obtain ⟨i⟩ := ht.nonempty
  refine ⟨σ, (connected_iff_exists_forall_reachable _).mpr ⟨z i, fun x ↦ ?_⟩⟩
  obtain ⟨j, y, hy, hxy⟩ := cover σ x
  exact (lift_reachable z hedge (ht i j)).trans ((joined j _ (hz j) y hy).trans hxy.symm)

/-- The last step of Section 10, starting from the family of two-factors. -/
theorem isHamiltonian_of_switches [Fintype V] [DecidableEq V]
    (A : S → SimpleGraph V) (U : I → Set V) (T : SimpleGraph I) (ht : T.Connected)
    (hsub : ∀ σ, A σ ≤ G) (hdeg : ∀ σ v, ((A σ).neighborSet v).ncard = 2)
    (change : ∀ σ i, ∃ τ, Nonempty (SwitchChange (A σ) (A τ) (U i)))
    (cover : ∀ σ x, ∃ i, ∃ y ∈ U i, (A σ).Reachable x y)
    (link : ∀ σ i j, T.Adj i j → ∃ x ∈ U i, ∃ y ∈ U j, (A σ).Reachable x y) :
    G.IsHamiltonian := by
  obtain ⟨σ, hσ⟩ := exists_connected_switch_state A U T ht
    (fun σ {_} _ ↦ hdeg σ _) change cover link
  exact isHamiltonian_of_connected_twoFactor (hsub σ) hσ (hdeg σ)

end Chvatal
