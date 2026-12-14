import Chvatal.Access.Rooted
import Chvatal.MakeSwitch.Volume
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# An edge set with prescribed odd vertices

Taking the symmetric difference with a path toggles the parities at
its two ends. This gives a direct proof of the parity construction in
Section 9.4 for any connected graph.
-/

namespace Chvatal

open SimpleGraph

variable {V : Type*} {G H : SimpleGraph V} {x y : V}

namespace SwitchPath

variable (p : SwitchPath G)

lemma degree_zero (hx : x ∉ p.vertices) : (p.graph.neighborSet x).ncard = 0 := by
  have he : p.graph.neighborSet x = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ e ↦ hx (p.vertex_of_adj e)
  rw [he, Set.ncard_empty]

lemma degree_pos (hx : x ∈ p.vertices) : 0 < (p.graph.neighborSet x).ncard := by
  by_cases h : x ∈ p.ends
  · rw [p.degree_end h]; decide
  · rw [p.degree_internal hx h]; decide

lemma odd_iff (x : V) : (p.graph.neighborSet x).ncard % 2 = 1 ↔ x ∈ p.ends := by
  by_cases h : x ∈ p.ends
  · rw [p.degree_end h]; exact iff_of_true rfl h
  · refine iff_of_false ?_ h
    by_cases hx : x ∈ p.vertices
    · rw [p.degree_internal hx h]; decide
    · rw [p.degree_zero hx]; decide

lemma promote (h : H ≤ G) (p : SwitchPath H) :
    ∃ q : SwitchPath G, q.src = p.src ∧ q.dst = p.dst ∧ q.graph = p.graph := by
  refine ⟨⟨p.src, p.dst, p.walk.mapLe h, p.simple.mapLe h, p.ne⟩, rfl, rfl, ?_⟩
  ext x y
  exact Walk.adj_toSubgraph_mapLe h

end SwitchPath

namespace Access

def xorGraph (G H : SimpleGraph V) := (G \ H) ⊔ (H \ G)

variable [Finite V] {D : Set V}

lemma degree_xor (G H : SimpleGraph V) (x : V) :
    ((xorGraph G H).neighborSet x).ncard % 2 = 1 ↔
      ((G.neighborSet x).ncard % 2 = 1 ↔ (H.neighborSet x).ncard % 2 ≠ 1) := by
  let A := G.neighborSet x
  let B := H.neighborSet x
  have hd : Disjoint (A \ B) (B \ A) := Set.disjoint_left.mpr fun _ h h' ↦ h.2 h'.1
  have h₁ := Set.ncard_sdiff_add_ncard A B
  have h₂ := Set.ncard_sdiff_add_ncard B A
  rw [Set.union_comm B] at h₂
  rw [xorGraph, neighborSet_sup, neighborSet_sdiff, neighborSet_sdiff, Set.ncard_union_eq hd]
  change ((A \ B).ncard + (B \ A).ncard) % 2 = 1 ↔ (A.ncard % 2 = 1 ↔ B.ncard % 2 ≠ 1)
  omega

lemma remove_pair (hx : x ∈ D) (hy : y ∈ D) (hne : x ≠ y) :
    (D \ {x, y}).ncard + 2 = D.ncard := by
  have h : ({x, y} : Set V) ⊆ D := Set.insert_subset hx (Set.singleton_subset_iff.mpr hy)
  have he := Set.ncard_sdiff_add_ncard_of_subset h
  rw [Set.ncard_insert_of_notMem (show x ∉ ({y} : Set V) from hne), Set.ncard_singleton] at he
  exact he

def Boundary (G : SimpleGraph V) (D : Set V) : Prop :=
  ∀ x, (G.neighborSet x).ncard % 2 = 1 ↔ x ∈ D

theorem parity_graph (G : SimpleGraph V) (D : Set V) (even : Even D.ncard)
    (connected : ∀ x ∈ D, ∀ y ∈ D, G.Reachable x y) :
    ∃ H ≤ G, Boundary H D := by
  rcases D.eq_empty_or_nonempty with h | hn
  · subst D
    exact ⟨⊥, bot_le, fun x ↦ by simp⟩
  obtain ⟨x, hx⟩ := hn
  obtain ⟨y, hy, hne⟩ := Set.exists_ne_of_one_lt_ncard
    (Set.one_lt_ncard_of_nonempty_of_even (Set.toFinite _) ⟨x, hx⟩ even) x
  have he := remove_pair hx hy hne.symm
  have heven : Even (D \ {x, y}).ncard := by
    rw [Nat.even_iff] at even ⊢
    omega
  obtain ⟨H, hl, hb⟩ := parity_graph G (D \ {x, y}) heven
    (fun u hu v hv ↦ connected u hu.1 v hv.1)
  obtain ⟨w, hw⟩ := (connected x hx y hy).exists_isPath
  let p : SwitchPath G := ⟨x, y, w, hw, hne.symm⟩
  have hp : p.graph ≤ G := w.toSubgraph.spanningCoe_le
  refine ⟨xorGraph H p.graph, sup_le (sdiff_le.trans hl) (sdiff_le.trans hp), fun z ↦ ?_⟩
  rw [degree_xor, hb, ne_eq, p.odd_iff]
  change ((z ∈ D \ {x, y} ↔ ¬ (z = x ∨ z = y)) ↔ z ∈ D)
  by_cases h₁ : z = x
  · subst z; simp [hx]
  by_cases h₂ : z = y
  · subst z; simp [hy]
  simp [h₁, h₂]
termination_by D.ncard

end Access

end Chvatal
