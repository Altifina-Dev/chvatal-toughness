import Chvatal.Strands.Input

/-!
# Pasting graphs that agree along their own edges

At vertex x use the neighbor set in F x. If F x and F y agree as graphs
whenever y is one of these neighbors, this is a graph, and each component
is contained in one of the chosen graphs. The same holds after deletion
of edges, so a bridge cannot cease to be a bridge.
-/

namespace Chvatal.Strands

open SimpleGraph

variable {V : Type*} {F : V → SimpleGraph V} {x y : V}

def ConstantAlong (F : V → SimpleGraph V) := ∀ x y, (F x).Adj x y → F x = F y

namespace ConstantAlong

variable (h : ConstantAlong F)
include h

def paste : SimpleGraph V where
  Adj x y := (F x).Adj x y
  symm := ⟨fun x y e ↦ h x y e ▸ e.symm⟩
  loopless := ⟨fun _ e ↦ e.ne rfl⟩

lemma neighbors (x) : h.paste.neighborSet x = (F x).neighborSet x := rfl

lemma sub {G : SimpleGraph V} (hs : ∀ u, F u ≤ G) : h.paste ≤ G :=
  fun x _ e ↦ hs x e

lemma after_delete {D : Set (Sym2 V)} (hr : (h.paste.deleteEdges D).Reachable x y) :
    F x = F y ∧ ((F x).deleteEdges D).Reachable x y := by
  rw [reachable_iff_reflTransGen] at hr
  induction hr with
  | refl => exact ⟨rfl, Reachable.rfl⟩
  | @tail a b _ e ih =>
    have he := (deleteEdges_adj.mp e).1
    have hab : ((F a).deleteEdges D).Adj a b := e
    rw [← ih.1] at hab
    exact ⟨ih.1.trans (h _ _ he), ih.2.trans hab.reachable⟩

lemma reach (hr : h.paste.Reachable x y) : F x = F y ∧ (F x).Reachable x y := by
  have hr' : (h.paste.deleteEdges ∅).Reachable x y := by rw [deleteEdges_empty]; exact hr
  simpa only [deleteEdges_empty] using h.after_delete hr'

lemma acyclic (ha : ∀ u, (F u).IsAcyclic) : h.paste.IsAcyclic := by
  rw [isAcyclic_iff_forall_adj_isBridge]
  intro x y he
  rw [isBridge_iff]
  intro h'
  exact isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp (ha x) he) (h.after_delete h').2

end ConstantAlong

end Chvatal.Strands
