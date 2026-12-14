import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Compressing old paths to their ends

Suppose L consists of new edges within Y. Any walk in the old graph
with these edges added projects to a walk between the same endpoints
in Y. The intermediate assertion remembers the last vertex of Y where
a new edge was used.
-/

namespace Chvatal.Sequence

open SimpleGraph

variable {V : Type*} {H P L : SimpleGraph V} {Y : Set V} {x y : V}

def Within (L : SimpleGraph V) (Y : Set V) := ∀ ⦃x y⦄, L.Adj x y → x ∈ Y

def Compress (H P : SimpleGraph V) (Y : Set V) :=
  ∀ x ∈ Y, ∀ y ∈ Y, H.Reachable x y → x ≠ y → P.Adj x y

lemma Compress.lift (h : Compress H P Y) (hx : x ∈ Y) (hy : y ∈ Y)
    (hr : H.Reachable x y) : (P ⊔ L).Reachable x y := by
  by_cases hn : x = y
  · subst y
    exact .rfl
  · exact (h x hx y hy hr hn).reachable.mono le_sup_left

lemma Compress.last (h : Compress H P Y) (hl : Within L Y)
    (hx : x ∈ Y) (hr : (H ⊔ L).Reachable x y) :
    ∃ z ∈ Y, (P ⊔ L).Reachable x z ∧ H.Reachable z y := by
  rw [reachable_iff_reflTransGen] at hr
  induction hr with
  | refl => exact ⟨x,hx,.rfl,.rfl⟩
  | @tail u v _ e ih =>
    obtain ⟨z,hz,hp,hh⟩ := ih
    rcases e with e|e
    · exact ⟨z,hz,hp,hh.trans e.reachable⟩
    · exact ⟨v,hl e.symm,(hp.trans (h.lift hz (hl e) hh)).trans
        (e.reachable.mono le_sup_right),.rfl⟩

lemma Compress.project (h : Compress H P Y) (hl : Within L Y)
    (hx : x ∈ Y) (hy : y ∈ Y) (hr : (H ⊔ L).Reachable x y) :
    (P ⊔ L).Reachable x y := by
  obtain ⟨z,hz,hp,hh⟩ := h.last hl hx hr
  exact hp.trans (h.lift hz hy hh)

end Chvatal.Sequence
