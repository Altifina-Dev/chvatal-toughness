import Chvatal.Access.Network
import Chvatal.Access.Groups
import Mathlib.Basic.Finite.Sum

/-!
# Four hundred labelled trees

Use a separate copy of the vertex set for each tree. An occurrence of
a designated leaf maps to the terminal of its label. Each tree embeds
in this multigraph, with all edge labels retained separately.
-/

namespace Chvatal.Access

open SimpleGraph
open scoped Classical

variable {V A : Type*} {G : SimpleGraph V} {X : Set V}

structure LabelTrees (G : SimpleGraph V) (X : Set V) (A : Type*) where
  core : Fin 400 → Set V
  tree : ∀ i, ExitTree G X (core i)
  leaf : Fin 400 → A ↪ V
  mem : ∀ i a, leaf i a ∈ X

namespace LabelTrees

abbrev Vertex (V A : Type*) := (Fin 400 × V) ⊕ A

abbrev Edge (V : Type*) := Fin 400 × Sym2 V

variable (T : LabelTrees G X A) {x z : V} {i j : Fin 400} {a : A}

noncomputable def mark (i : Fin 400) (x : V) : Vertex V A :=
  if h : x ∈ Set.range (T.leaf i) then .inr h.choose else .inl (i, x)

lemma mark_leaf (i : Fin 400) (a : A) : T.mark i (T.leaf i a) = .inr a := by
  have hm : T.leaf i a ∈ Set.range (T.leaf i) := ⟨a, rfl⟩
  rw [mark, dite_eq_left hm, (T.leaf i).injective hm.choose_spec]

lemma mark_inr : T.mark i x = .inr a ↔ x = T.leaf i a := by
  refine ⟨?_, fun eq ↦ eq.symm ▸ T.mark_leaf i a⟩
  unfold mark
  split
  · rename_i h
    intro he
    exact h.choose_spec.symm.trans (congrArg (T.leaf i) (Sum.inr.inj he))
  · simp

lemma mark_inl (h : T.mark j z = .inl (i, x)) : j = i ∧ z = x := by
  unfold mark at h
  split at h
  · contradiction
  · exact Prod.mk.inj (Sum.inl.inj h)

lemma mark_inj (i : Fin 400) : Function.Injective (T.mark i) := by
  intro x z eq
  cases h : T.mark i z with
  | inl v => exact (T.mark_inl (eq.trans h)).2.trans (T.mark_inl h).2.symm
  | inr a => exact (T.mark_inr.mp (eq.trans h)).trans (T.mark_inr.mp h).symm

noncomputable def net : Network (Vertex V A) (Edge V) where
  active := {p | p.2 ∈ (T.tree p.1).graph.edgeSet}
  ends p := T.mark p.1 '' (p.2 : Set V)
  term := Set.range Sum.inr

lemma ends (i : Fin 400) (x z : V) :
    T.net.ends (i, s(x, z)) = {T.mark i x, T.mark i z} := by
  change T.mark i '' (s(x, z) : Set V) = _
  rw [Sym2.coe_mk, Set.image_pair]

lemma pair (e : Edge V) (h : e ∈ T.net.active) :
    ∃ u v, u ≠ v ∧ T.net.ends e = {u, v} := by
  obtain ⟨i, e⟩ := e
  induction e using Sym2.ind with
  | _ x z =>
    have he : (T.tree i).graph.Adj x z := h
    exact ⟨_, _, (T.mark_inj i).ne he.ne, T.ends i x z⟩

lemma at_label {e : Sym2 V} (h : (i, e) ∈ T.net.inc (.inr a)) :
    ∃ z, (T.tree i).graph.Adj (T.leaf i a) z ∧ e = s(T.leaf i a, z) := by
  obtain ⟨ha, x, hx, hx'⟩ := h
  change T.mark i x = .inr a at hx'
  obtain rfl := T.mark_inr.mp hx'
  obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.mp hx
  exact ⟨z, ha, rfl⟩

lemma at_copy {e : Sym2 V} (h : (j, e) ∈ T.net.inc (.inl (i, x))) :
    j = i ∧ ∃ z, (T.tree i).graph.Adj x z ∧ e = s(x, z) := by
  obtain ⟨ha, u, hu, he⟩ := h
  obtain ⟨rfl, rfl⟩ := T.mark_inl he
  obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.mp hu
  exact ⟨rfl, z, ha, rfl⟩

end LabelTrees

end Chvatal.Access
