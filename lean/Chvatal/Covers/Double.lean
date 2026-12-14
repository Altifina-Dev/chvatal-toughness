import Chvatal.Covers.Segments
import Chvatal.Covers.Best

/-!
# Joining the successors of two directed cuts

The two cuts are distinct even when a successor is itself the
other pivot. The join can put back an edge just removed.
-/

namespace Chvatal.Covers

open SimpleGraph Strands
open scoped Classical

variable {V : Type*} [Fintype V] {T : Setup V} {G H : SimpleGraph V}
    {X : Set V} {x y u v : V} {D : Direction G}

omit [Fintype V] in
lemma Legal.cut_at (h : Legal T G) (hx : T.fixed.neighborSet x = ∅) (u : V) :
    Legal T (cut G x u) := by
  refine ⟨le_trans (deleteEdges_le _) h.sub,?_,h.safe.anti (deleteEdges_le _)⟩
  intro v w e
  apply deleteEdges_adj.mpr
  refine ⟨h.keep e,?_⟩
  have hn : ∀ z, ¬ T.fixed.Adj x z := by
    intro z h
    exact (show z ∉ T.fixed.neighborSet x by rw [hx]; simp) h
  intro h'
  have he : s(v,w) = s(x,u) := h'
  rcases Sym2.eq_iff.mp he with ⟨rfl,_⟩|⟨_,rfl⟩
  · exact hn _ e
  · exact hn _ e.symm

omit [Fintype V] in
lemma not_cut (G : SimpleGraph V) (x v : V) : ¬ (cut G x v).Adj x v :=
  fun h ↦ (deleteEdges_adj.mp h).2 rfl

omit [Fintype V] in
lemma Direction.distinct (hx : x ∈ full G) (hy : y ∈ full G)
    (hu : D.next x = u) (hv : D.next y = v) (hn : u ≠ v) :
    (cut G x u).Adj y v := by
  subst u v
  apply deleteEdges_adj.mpr
  refine ⟨D.edge _ hy,?_⟩
  intro h
  have hh : s(y,D.next y) = s(x,D.next x) := h
  rcases Sym2.eq_iff.mp hh with h|h
  · exact hn h.2.symm
  · exact D.forward x hx (h.1 ▸ hy) (by rw [← h.1,h.2])

theorem Best.double (h : Best T G)
    (hx : x ∈ full G) (hy : y ∈ full G)
    (hu : D.next x = u) (hv : D.next y = v)
    (hx' : T.fixed.neighborSet x = ∅) (hy' : T.fixed.neighborSet y = ∅)
    (ha : x ∈ X) (hb : y ∈ X) (hc : u ∈ X) (hd : v ∈ X)
    (e : T.graph.Adj u v) :
    ∃ K, Legal T K ∧ Edit G K X ∧
      ∀ w, deg K w + (hit w x + hit w y) = deg G w := by
  subst u v
  let A := cut G x (D.next x)
  let B := cut A y (D.next y)
  have hl : B ≤ A := deleteEdges_le _
  have hn : ¬ B.Reachable (D.next x) (D.next y) :=
    D.separated h.linear (hl.trans (deleteEdges_le _)) hx hy e.ne
      (fun he ↦ not_cut _ _ _ (hl he)) (not_cut _ _ _)
  have he : Edit G B X :=
    ((edit_cut G _ _ ha hc).trans (edit_cut A _ _ hb hd)).mono (Set.union_subset
      (Set.Subset.refl _) (Set.Subset.refl _))
  refine ⟨B ⊔ edge (D.next x) (D.next y),((h.toLegal.cut_at hx' _).cut_at hy' _).join e
    (fun hr ↦ hn hr.1), (he.trans (edit_join B _ _ hc hd)).mono
      (Set.union_subset (Set.Subset.refl _) (Set.Subset.refl _)),?_⟩
  intro w
  have h₁ := cut_degree (D.edge _ hx) w
  have h₂ := cut_degree (D.distinct hx hy rfl rfl e.ne) w
  have h₃ := add_degree e.ne (fun he ↦ hn he.reachable) w
  unfold deg
  unfold B A at h₃ ⊢
  omega

end Chvatal.Covers
