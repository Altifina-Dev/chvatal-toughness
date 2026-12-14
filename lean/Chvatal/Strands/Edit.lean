import Chvatal.Strands.Input

/-!
# Cutting and inserting a single strand edge

The degree identity is stated pointwise on the ambient vertex type.
A cut removes one incidence at each of its ends and leaves every other
neighbor set unchanged.
-/

namespace Chvatal.Strands

open SimpleGraph
open scoped Classical

variable {V : Type*} {H G : SimpleGraph V} {x y z a b : V}

noncomputable def hit (x a : V) : ℕ := if x = a then 1 else 0

@[simp] lemma hit_self (a : V) : hit a a = 1 := by simp [hit]

lemma hit_zero (h : x ≠ a) : hit x a = 0 := by simp [hit, h]

abbrev cut (H : SimpleGraph V) (x y : V) := H.deleteEdges {s(x,y)}

lemma cut_eq (H : SimpleGraph V) (a b : V) : cut H a b = H \ edge a b := rfl

lemma unchanged (hx : x ≠ a) (hy : x ≠ b) :
    (edge a b).neighborSet x = ∅ := by
  ext z
  simp [mem_neighborSet, edge_adj, hx, hy]

lemma edge_degree (hn : a ≠ b) (x : V) :
    ((edge a b).neighborSet x).ncard = hit x a + hit x b := by
  by_cases ha : x = a
  · subst x
    have eq : (edge a b).neighborSet a = {b} := by
      ext z
      simp [mem_neighborSet, edge_adj, hn]
      exact fun he ↦ he ▸ hn
    rw [eq, Set.ncard_singleton, hit_self, hit_zero hn]
  by_cases hb : x = b
  · subst x
    have eq : (edge a b).neighborSet b = {a} := by
      ext z
      simp [mem_neighborSet, edge_adj, hn.symm]
      exact fun he ↦ he ▸ hn.symm
    rw [eq, Set.ncard_singleton, hit_self, hit_zero ha]
  rw [unchanged ha hb, hit_zero ha, hit_zero hb, Set.ncard_empty]

lemma cut_degree [Finite V] (e : H.Adj a b) (x : V) :
    ((cut H a b).neighborSet x).ncard + (hit x a + hit x b) = (H.neighborSet x).ncard := by
  have sub : edge a b ≤ H := (edge_le_iff H).mpr (.inr e)
  rw [cut_eq, neighborSet_sdiff, ← edge_degree e.ne]
  exact Set.ncard_sdiff_add_ncard_of_subset (fun _ h ↦ sub h)

lemma add_degree [Finite V] (hn : a ≠ b) (he : ¬ H.Adj a b) (x : V) :
    ((H ⊔ edge a b).neighborSet x).ncard = (H.neighborSet x).ncard + (hit x a + hit x b) := by
  rw [neighborSet_sup, ← edge_degree hn, Set.ncard_union_eq]
  refine Set.disjoint_left.mpr fun y h h' ↦ ?_
  rcases ((edge_adj ..).mp h').1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact he h
  · exact he (Adj.symm h)

lemma cut_neighbors (H : SimpleGraph V) (ha : x ≠ a) (hb : x ≠ b) :
    (cut H a b).neighborSet x = H.neighborSet x := by
  rw [cut_eq, neighborSet_sdiff, unchanged ha hb, Set.sdiff_empty]

lemma add_neighbors (H : SimpleGraph V) (ha : x ≠ a) (hb : x ≠ b) :
    (H ⊔ edge a b).neighborSet x = H.neighborSet x := by
  rw [neighborSet_sup, unchanged ha hb, Set.union_empty]

lemma not_touched (H : SimpleGraph V) (ha : ¬ H.Reachable x a) (hb : ¬ H.Reachable x b)
    (hr : (H ⊔ edge a b).Reachable x y) : H.Reachable x y := by
  rw [reachable_iff_reflTransGen] at hr
  induction hr with
  | refl => exact Reachable.rfl
  | tail _ e ih =>
    rcases e with e | e
    · exact ih.trans e.reachable
    · rcases ((edge_adj ..).mp e).1 with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact (ha ih).elim
      · exact (hb ih).elim

end Chvatal.Strands
