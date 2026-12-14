import Chvatal.Covers.Orient

/-!
# The successors of two cuts are in different segments

Starting at a successor, every surviving simple path has to follow
the chosen direction. At the other successor this would require an
edge already deleted.
-/

namespace Chvatal.Covers

open Finset SimpleGraph Strands
open scoped Classical

variable {V : Type*} [Finite V] {G H : SimpleGraph V} {x y z u v : V}

lemma two_neighbors (d : Linear G) (h : G.Adj y x) (h' : G.Adj y z) (hne : x ≠ z) :
    y ∈ full G ∧ G.neighborSet y = {x,z} := by
  have hs : ({x,z} : Set V) ⊆ G.neighborSet y := by
    rintro a (rfl | rfl)
    · exact h
    · exact h'
  have hc : ({x,z} : Set V).ncard = 2 := Set.ncard_pair hne
  have he := Set.eq_of_subset_of_ncard_le hs ((d y).trans_eq hc.symm)
  exact ⟨show (G.neighborSet y).ncard = 2 from he ▸ hc,he.symm⟩

namespace Direction

variable {D : Direction G}

lemma follow (d : Linear G) (hx : x ∈ full G) (he : D.next x = y)
    (hy : G.Adj y z) (hn : x ≠ z) : y ∈ full G ∧ D.next y = z := by
  subst y
  obtain ⟨hh,hg⟩ := two_neighbors d (D.edge _ hx).symm hy hn
  have ha : D.next (D.next x) ∈ G.neighborSet (D.next x) := D.edge _ hh
  rw [hg] at ha
  exact ⟨hh,ha.resolve_left (D.forward x hx hh)⟩

lemma injective (d : Linear G) (hx : x ∈ full G) (hz : z ∈ full G)
    (he : D.next x = D.next z) : x = z := by
  by_contra hn
  have hh := D.follow d hx he (D.edge z hz).symm hn
  exact D.forward z hz hh.1 hh.2

lemma trace (d : Linear G) (hh : H ≤ G) (p : H.Walk y v) (hp : p.IsPath)
    (hx : x ∈ full G) (he : D.next x = y) (hn : ¬ H.Adj x y ∨ x ∉ p.support) :
    y = v ∨ ∃ u ∈ full G, D.next u = v ∧ H.Adj u v := by
  induction p generalizing x with
  | nil => exact .inl rfl
  | @cons y z v e p ih =>
    obtain ⟨hp',hy⟩ := (Walk.cons_isPath_iff _ _).mp hp
    have hne : x ≠ z := by
      intro h
      subst x
      exact hn.elim (fun h ↦ h e.symm)
        (fun h ↦ h (by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ p.start_mem_support))
    obtain ⟨h₁,h₂⟩ := D.follow d hx he (hh e) hne
    right
    rcases ih hp' h₁ h₂ (.inr hy) with rfl|hs
    · exact ⟨_,h₁,h₂,e⟩
    · exact hs

lemma separated (d : Linear G) (hh : H ≤ G)
    (hx : x ∈ full G) (hz : z ∈ full G) (hn : D.next x ≠ D.next z)
    (h₁ : ¬ H.Adj x (D.next x)) (h₂ : ¬ H.Adj z (D.next z)) :
    ¬ H.Reachable (D.next x) (D.next z) := by
  intro hr
  obtain ⟨p,hp⟩ := hr.exists_isPath
  obtain ⟨u,hu,he,ha⟩ := (D.trace d hh p hp hx rfl (.inl h₁)).resolve_left hn
  exact h₂ (D.injective d hu hz he ▸ ha)

end Direction
end Chvatal.Covers
