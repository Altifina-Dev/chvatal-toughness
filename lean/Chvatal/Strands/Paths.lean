import Chvatal.Strands.Activation

/-!
# Original strands as paths

In a forest without singletons the end set agrees with the odd vertices.
It has even cardinality, and the paths recovered from the forest cover all
vertices in the prepared set.
-/

namespace Chvatal.Strands

open SimpleGraph

variable {V : Type*} [Finite V] {G B F : SimpleGraph V} {A U W : Set V} {l t s j n : ℕ}

lemma Original.odd (h : Original G U B) : oddEnds B = tips B U := by
  classical
  ext x
  have hd := h.degree x
  change (B.neighborSet x).ncard % 2 = 1 ↔ x ∈ tips B U
  split_ifs at hd <;> first | omega | grind

lemma Original.even (h : Original G U B) : Even (tips B U).ncard := by
  classical
  let := Fintype.ofFinite V
  have he : oddEnds B = (↑(Finset.univ.filter fun v ↦ Odd (B.degree v)) : Set V) := by
    ext x
    simp [oddEnds, Nat.odd_iff, ncard_neighborSet]
  rw [← h.odd, he, Set.ncard_coe_finset]
  exact B.even_card_odd_degree_vertices

lemma Original.nonempty (h : Original G U B) (hu : U.Nonempty) : (tips B U).Nonempty := by
  obtain ⟨x, hx⟩ := hu
  obtain ⟨y, he⟩ := h.positive x hx
  obtain ⟨z, hz, _⟩ := h.linear.reaches_tip h.acyclic (show B.Adj x y from he)
  rw [← h.odd]
  exact ⟨z, hz⟩

theorem Plan.paths (P : Plan G F A W l t s j n) :
    ∃ Q : Set (SwitchPath G), Components P.strands Q ∧
      Access.Pairs Q (tips P.strands P.U) ∧ (∀ x, (∃ p ∈ Q, x ∈ p.vertices) ↔ x ∈ P.U) ∧
      (∀ p ∈ Q, 1 ≤ p.walk.length ∧ p.walk.length ≤ l) := by
  classical
  obtain ⟨Q, hQ⟩ := P.valid.linear.components P.valid.acyclic P.valid.sub
  have hc (x) : (∃ p ∈ Q, x ∈ p.vertices) ↔ x ∈ P.U :=
    (hQ.covers x).trans ⟨fun ⟨_, e⟩ ↦ P.valid.support _ _ e, P.valid.positive x⟩
  refine ⟨Q, hQ, P.valid.odd ▸ hQ.pairs, hc, ?_⟩
  intro p hp
  have hx : p.src ∈ p.vertices := p.ends_subset (.inl rfl)
  have he : p.vertices = (p.walk.support.toFinset : Set V) := by ext; simp [SwitchPath.vertices]
  have sub : p.vertices ⊆ {v | P.strands.Reachable p.src v} :=
    fun _ hv ↦ p.reaches (hQ.sub _ hp) hx hv
  have size := (Set.ncard_le_ncard sub).trans (P.short _ ((hc _).mp ⟨p, hp, hx⟩))
  rw [he, Set.ncard_coe_finset, List.toFinset_card_of_nodup p.simple.support_nodup,
    Walk.length_support] at size
  refine ⟨Nat.pos_of_ne_zero ?_, by omega⟩
  intro hn
  have eq := p.walk.getVert_length
  rw [hn, Walk.getVert_zero] at eq
  exact p.ne eq

end Chvatal.Strands
