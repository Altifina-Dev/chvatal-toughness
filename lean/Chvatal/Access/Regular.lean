import Chvatal.Access.Copies

/-!
# Degrees and cuts of the four hundred trees

A cut separating labels contains an edge of every tree. The same
argument on a single leaf supplies its incident edge in each tree.
-/

namespace Chvatal.Access.LabelTrees

open SimpleGraph

variable {V A : Type*} {G : SimpleGraph V} {X : Set V} {x z : V}

lemma cross (h : G.Reachable x z) {B : Set V} (hx : x ∈ B) (hz : z ∉ B) :
    ∃ u v, G.Adj u v ∧ u ∈ B ∧ v ∉ B := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact (hz hx).elim
  | @cons u v w e _ ih =>
    by_cases h : v ∈ B
    · exact ih h hz
    · exact ⟨_, _, e, hx, h⟩

variable (T : LabelTrees G X A)

lemma nontrivial [Nontrivial A] : T.net.term.Nontrivial := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne A
  exact ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, fun h ↦ hab (Sum.inr.inj h)⟩

lemma cuts [Finite V] (B : Set (Vertex V A)) (h : T.net.split B) : 400 ≤ (T.net.cut B).ncard := by
  obtain ⟨⟨_, ⟨a, rfl⟩, ha⟩, _, ⟨b, rfl⟩, hb⟩ := h
  have eq : Prod.fst '' T.net.cut B = Set.univ := by
    refine Set.eq_univ_of_forall fun i ↦ ?_
    have hr := (T.tree i).connected _ (T.mem i a) _ (T.mem i b)
    have h₁ : T.leaf i a ∈ T.mark i ⁻¹' B := by rw [Set.mem_preimage, T.mark_leaf]; exact ha
    have h₂ : T.leaf i b ∉ T.mark i ⁻¹' B := by rw [Set.mem_preimage, T.mark_leaf]; exact hb
    obtain ⟨u, v, he, hu, hv⟩ := cross hr h₁ h₂
    exact ⟨(i, s(u, v)), ⟨⟨he, _, ⟨u, Sym2.mem_mk_left _ _, rfl⟩, hu⟩,
      he, _, ⟨v, Sym2.mem_mk_right _ _, rfl⟩, hv⟩, rfl⟩
  have hi : (Prod.fst '' T.net.cut B).ncard ≤ (T.net.cut B).ncard := Set.ncard_image_le
  rwa [eq, Set.ncard_univ, Nat.card_fin] at hi

lemma large [Finite V] [Nontrivial A] (a : A) : (T.net.inc (.inr a)).ncard = 400 := by
  obtain ⟨b, hn⟩ := exists_ne a
  have eq : Prod.fst '' T.net.inc (.inr a) = Set.univ := by
    refine Set.eq_univ_of_forall fun i ↦ ?_
    have hr := (T.tree i).connected _ (T.mem i a) _ (T.mem i b)
    obtain ⟨u, v, he, hu, _⟩ := cross (B := {T.leaf i a}) hr rfl ((T.leaf i).injective.ne hn)
    exact ⟨(i, s(u, v)), ⟨he, u, Sym2.mem_mk_left _ _, T.mark_inr.mpr hu⟩, rfl⟩
  have hi : Set.InjOn Prod.fst (T.net.inc (.inr a)) := by
    rintro ⟨i, e⟩ he ⟨j, f⟩ hf eq
    change i = j at eq
    subst j
    obtain ⟨u, hu, rfl⟩ := T.at_label he
    obtain ⟨v, hv, rfl⟩ := T.at_label hf
    have h₁ := Set.ncard_le_one_iff_subsingleton.mp ((T.tree i).leaves _ (T.mem i a))
    rw [show u = v from h₁ hu hv]
  rw [← hi.ncard_image, eq, Set.ncard_univ, Nat.card_fin]

lemma small [Finite V] (i : Fin 400) (x : V) : (T.net.inc (.inl (i, x))).ncard ≤ 3 := by
  let f (z : V) := (i, s(x, z))
  have sub : T.net.inc (.inl (i, x)) ⊆ f '' (T.tree i).graph.neighborSet x := by
    rintro ⟨j, e⟩ he
    obtain ⟨rfl, z, hz, rfl⟩ := T.at_copy he
    exact ⟨z, hz, rfl⟩
  exact (Set.ncard_le_ncard sub).trans ((Set.ncard_image_le).trans ((T.tree i).degree x))

lemma regular [Finite V] [Nontrivial A] : T.net.Regular := by
  refine ⟨T.pair, ?_, ?_, T.cuts⟩
  · rintro _ ⟨a, rfl⟩
    exact T.large a
  · rintro (⟨i,x⟩ | a) hn
    · exact T.small i x
    · exact (hn ⟨a, rfl⟩).elim

end Chvatal.Access.LabelTrees
