import Chvatal.LocalHall.Duos
import Chvatal.LocalHall.Subdivision

/-! # Subdivision of the whole matching of reserved pairs -/

noncomputable section

namespace Chvatal.LocalHall.Triples

open SimpleGraph Finset Strands
open scoped Classical

variable {V : Type*} [Finite V] {F H J P : SimpleGraph V} {B C : Set V} {β : ℝ} {f : ℕ}
    (T : Triples F B C β f)

structure Part (J P H : SimpleGraph V) (S : Finset T.centers) (G : SimpleGraph V) : Prop where
  sub : G ≤ J ⊔ T.duos
  prescribed : P ≤ G
  acyclic : G.IsAcyclic
  degree : ∀ x ∉ T.centers, (G.neighborSet x).ncard = (H.neighborSet x).ncard
  done : ∀ a ∈ S, T.Fresh G a ∧ ¬ G.Adj (T.left a) (T.right a)
  todo : ∀ a ∉ S, G.neighborSet a.val = ∅ ∧ G.Adj (T.left a) (T.right a)

theorem restore_step {S : Finset T.centers} {G : SimpleGraph V} (hle : F ≤ J)
    (hp : ∀ x ∈ C, P.neighborSet x = ∅) (h : T.Part J P H S G)
    (c : T.centers) (hc : c ∉ S) :
    T.Part J P H (insert c S) (insertCenter G (T.left c) (T.right c) c.val) := by
  let G' := insertCenter G (T.left c) (T.right c) c.val
  obtain ⟨hi,he⟩ := h.todo _ hc
  have nl (a b : T.centers) : a.val ≠ T.left b := fun he =>
    T.out (T.left_mem b) (he ▸ a.property)
  have nr (a b : T.centers) : a.val ≠ T.right b := fun he =>
    T.out (T.right_mem b) (he ▸ a.property)
  have no (x y) (hx : x ∉ C) : s(x,y) ≠ s(T.left c,T.right c) := by
    intro he
    rcases Sym2.eq_iff.mp he with h | h
    · exact hx (h.1.symm ▸ T.left_mem _)
    · exact hx (h.1.symm ▸ T.right_mem _)
  have other (a : T.centers) (ha : a ≠ c) :
      G'.neighborSet a.val = G.neighborSet a.val :=
    insertCenter_other (fun he => ha (Subtype.ext he)) (nl _ _) (nr _ _)
  have adj (a : T.centers) :
      G'.Adj (T.left a) (T.right a) ↔ G.Adj (T.left a) (T.right a) ∧ a ≠ c := by
    rw [show G' = insertCenter G (T.left c) (T.right c) c.val from rfl,
      insertCenter_old (nl _ _).symm (nr _ _).symm]
    refine and_congr_right fun _ => not_congr ⟨?_,fun h => h ▸ rfl⟩
    intro he
    rcases Sym2.eq_iff.mp he with h | h
    · exact T.ll h.1
    · exact (T.lr _ _ h.1).elim
  refine ⟨sup_le (sup_le ((deleteEdges_le _).trans h.sub)
      ((edge_le_iff _).mpr (.inr (.inl (hle (T.adjacent (c,0)))))))
    ((edge_le_iff _).mpr (.inr (.inl (hle (T.adjacent (c,1)))))),
    ?_, insertCenter_acyclic he h.acyclic hi (nl _ _) (nr _ _), ?_, ?_, ?_⟩
  · intro x y he
    have hx : x ∉ C := by
      intro hx
      have hh : y ∈ P.neighborSet x := he
      rw [hp x hx] at hh
      exact hh
    exact Or.inl (Or.inl (deleteEdges_adj.mpr ⟨h.prescribed he,no _ _ hx⟩))
  · intro x hx
    rw [insertCenter_degree he h.acyclic hi (nl _ _) (nr _ _)
      x (fun he => hx (he.symm ▸ c.property))]
    exact h.degree _ hx
  · intro a ha
    change T.Fresh G' a ∧ ¬ G'.Adj (T.left a) (T.right a)
    rcases mem_insert.mp ha with rfl | ha
    · rw [adj]
      exact ⟨(T.fresh_iff _ _).mpr (insertCenter_neighbors hi (nl _ _) (nr _ _)),
        fun h => h.2 rfl⟩
    have hne : a ≠ c := fun he => hc (he ▸ ha)
    obtain ⟨hf,hn⟩ := h.done _ ha
    rw [T.fresh_iff, other _ hne, adj]
    exact ⟨(T.fresh_iff _ _).mp hf,fun h => hn h.1⟩
  · intro a ha
    obtain ⟨hne,hn⟩ := not_or.mp (mt mem_insert.mpr ha)
    obtain ⟨hi,he⟩ := h.todo _ hn
    change G'.neighborSet a.val = ∅ ∧ G'.Adj (T.left a) (T.right a)
    rw [other _ hne, adj]
    exact ⟨hi,he,hne⟩

theorem restore (hle : F ≤ J) (hp : ∀ x ∈ C, P.neighborSet x = ∅)
    (hs : H ≤ J ⊔ T.duos) (hP : P ⊔ T.duos ≤ H)
    (ha : H.IsAcyclic) (hi : ∀ c : T.centers, H.neighborSet c.val = ∅) :
    ∃ G : SimpleGraph V, G ≤ J ∧ P ≤ G ∧ G.IsAcyclic ∧
      (∀ x ∉ T.centers, (G.neighborSet x).ncard = (H.neighborSet x).ncard) ∧
      ∀ c, T.Fresh G c := by
  have aux (S : Finset T.centers) : ∃ G, T.Part J P H S G := by
    induction S using Finset.induction_on with
    | empty =>
      exact ⟨H,hs,le_sup_left.trans hP,ha,fun _ _ => rfl,by simp,
        fun c _ => ⟨hi c,hP (Or.inr (T.duo c))⟩⟩
    | @insert c S hc ih =>
      obtain ⟨G,hG⟩ := ih
      exact ⟨_,T.restore_step hle hp hG _ hc⟩
  let := Fintype.ofFinite V
  obtain ⟨G,h⟩ := aux univ
  refine ⟨G,?_,h.prescribed,h.acyclic,h.degree,fun c => (h.done c (mem_univ c)).1⟩
  intro x y e
  rcases h.sub e with hJ | ⟨c,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
  · exact hJ
  · exact ((h.done c (mem_univ c)).2 e).elim
  · exact ((h.done c (mem_univ c)).2 e.symm).elim

end Chvatal.LocalHall.Triples
