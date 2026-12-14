import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Data.Set.Card

/-!
# Minimal Tutte obstructions

In a graph of even order, a smallest set violating Tutte's condition has
at least three surviving components adjacent to each of its vertices.
We use this in the proof of the regular factor lemma.
-/

namespace Chvatal

open SimpleGraph

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A set closed under adjacency contains every component it meets. -/
theorem mem_of_closed {A : Set V} (h : ∀ x ∈ A, ∀ y, G.Adj x y → y ∈ A)
    {x y : V} (hx : x ∈ A) (hr : G.Reachable x y) : y ∈ A := by
  rw [reachable_iff_reflTransGen] at hr
  induction hr with
  | refl => exact hx
  | tail _ he ih => exact h _ ih _ he

theorem supp_map_eq_of_closed (f : G →g H) (C : G.ConnectedComponent)
    (h : ∀ x ∈ C.supp, ∀ y, H.Adj (f x) y → y ∈ f '' C.supp) :
    (C.map f).supp = f '' C.supp := by
  have hm : f '' C.supp ⊆ (C.map f).supp := by
    rintro _ ⟨x, hx, rfl⟩
    rw [ConnectedComponent.mem_supp_iff] at hx ⊢
    rw [← hx, ConnectedComponent.map_mk]
  refine Set.Subset.antisymm ?_ hm
  obtain ⟨x, hx⟩ := C.nonempty_supp
  have hx' : f x ∈ f '' C.supp := ⟨x, hx, rfl⟩
  intro y hy
  refine mem_of_closed ?_ hx' ((C.map f).reachable_of_mem_supp (hm hx') hy)
  rintro _ ⟨z, hz, rfl⟩
  exact h z hz

namespace TutteCut

/-- The survivor graph and its vertex type use the convention in Mathlib's
Tutte theorem. -/
abbrev Live (G : SimpleGraph V) (S : Set V) :=
  ↥(((⊤ : G.Subgraph).deleteVerts S).verts)

abbrev graph (G : SimpleGraph V) (S : Set V) : SimpleGraph (Live G S) :=
  ((⊤ : G.Subgraph).deleteVerts S).coe

variable {S : Set V} {v : V}

abbrev live (G : SimpleGraph V) (hv : v ∉ S) : Live G S := ⟨v, trivial, hv⟩

lemma adj {x y : Live G S} : (graph G S).Adj x y ↔ G.Adj x.val y.val := by
  constructor
  · intro h
    exact (Subgraph.deleteVerts_adj.mp h).2.2.2.2
  · exact fun h ↦ Subgraph.deleteVerts_adj.mpr
      ⟨trivial, x.property.2, trivial, y.property.2, h⟩

def touching (G : SimpleGraph V) (S : Set V) (v : V) :
    Set (graph G S).ConnectedComponent :=
  {C | ∃ x ∈ C.supp, G.Adj v x.val}

/-- Every old odd component which misses the restored vertex survives intact. -/
lemma restore [Finite V] :
    (graph G S).oddComponents.ncard - (touching G S v).ncard ≤
      (graph G (S \ {v})).oddComponents.ncard := by
  let f : graph G S →g graph G (S \ {v}) :=
    ⟨fun x ↦ live G (v := x.val) (fun h ↦ x.property.2 h.1),
      fun {_ _} he ↦ adj.mpr ((adj (S := S)).mp he)⟩
  have hi : Function.Injective f :=
    fun _ _ e ↦ Subtype.ext (congrArg (fun z : Live G (S \ {v}) ↦ z.val) e)
  have heq : ∀ C ∉ touching G S v, (C.map f).supp = f '' C.supp := by
    intro C hc
    apply supp_map_eq_of_closed
    intro x hx y hxy
    have e : G.Adj x.val y.val := adj.mp hxy
    have hy : y.val ∉ S := by
      intro hy
      have hy' : y.val = v := by
        by_contra hn
        exact y.property.2 ⟨hy, hn⟩
      exact hc ⟨x, hx, hy' ▸ e.symm⟩
    exact ⟨live G hy, (C.mem_supp_congr_adj (adj.mpr e)).mp hx, rfl⟩
  refine (Set.le_ncard_sdiff _ _).trans
    (Set.ncard_le_ncard_of_injOn (ConnectedComponent.map f) ?_ ?_)
  · intro C hC
    change Odd (C.map f).supp.ncard
    rw [heq C hC.2, hi.injOn.ncard_image]
    exact hC.1
  · intro C hC D hD h
    apply ConnectedComponent.supp_injective
    apply (Set.image_injective.mpr hi)
    rw [← heq C hC.2, ← heq D hD.2, h]

/-- The gap at any Tutte obstruction in a graph of even order is at least two. -/
lemma gap [Finite V] (he : Even (Nat.card V)) (hv : G.IsTutteViolator S) :
    S.ncard + 2 ≤ (graph G S).oddComponents.ncard := by
  have hp : Odd (graph G S).oddComponents.ncard ↔ Odd Sᶜ.ncard := by
    rw [odd_ncard_oddComponents, Nat.card_coe_set_eq]
    simp [Set.compl_eq_univ_sdiff]
  have hs := S.ncard_add_ncard_compl
  rw [Nat.even_iff] at he
  rw [Nat.odd_iff, Nat.odd_iff] at hp
  change S.ncard < (graph G S).oddComponents.ncard at hv
  omega

/-- A smallest violating set is already sufficient, since a gap of two
permits the loss of two odd components when we put one vertex back. -/
theorem exists_obstruction [Finite V] (he : Even (Nat.card V))
    (h : ¬ ∃ M : G.Subgraph, M.IsPerfectMatching) :
    ∃ S : Set V, S.ncard + 2 ≤ (graph G S).oddComponents.ncard ∧
      ∀ v ∈ S, 3 ≤ (touching G S v).ncard := by
  classical
  rw [tutte] at h
  push Not at h
  obtain ⟨S, hS⟩ := h
  have hex : ∃ n, ∃ U : Set V, G.IsTutteViolator U ∧ U.ncard = n := ⟨_, S, hS, rfl⟩
  obtain ⟨U, hU, hcard⟩ := Nat.find_spec hex
  have hu := gap he hU
  refine ⟨U, hu, ?_⟩
  intro v hv
  by_contra! hsmall
  have hb := restore (G := G) (S := U) (v := v)
  have hc := Set.ncard_sdiff_singleton_of_mem hv
  have hp : 0 < U.ncard := (Set.ncard_pos (s := U)).mpr ⟨v, hv⟩
  have hbad : G.IsTutteViolator (U \ {v}) := by
    change (U \ {v}).ncard < (graph G (U \ {v})).oddComponents.ncard
    omega
  have hmin := Nat.find_min' hex ⟨_, hbad, rfl⟩
  omega

end TutteCut

end Chvatal
