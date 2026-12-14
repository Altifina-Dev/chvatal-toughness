import Chvatal.Assembly

/-!
# Chvátal's toughness conjecture

The construction uses one threshold for all graphs. We also name
a single natural number obtained from the statement in universe zero.
Relabeling by a finite ordinal gives the very same threshold for
vertex types in every universe.
-/

namespace Chvatal

open SimpleGraph

universe u

/-- Theorem 1.1 with the graph predicate from Mathlib. -/
theorem conjecture : Conjecture.{u} :=
  conjecture_of_spanningConstruction spanningConstruction

/-- Fix one absolute threshold, independently of the vertex type. -/
noncomputable def threshold : ℕ := Classical.choose conjecture.{0}

theorem threshold_pos : 0 < threshold := (Classical.choose_spec conjecture.{0}).1

/-- Relabeling preserves the component count of each vertex deletion. -/
lemma Tough.relabel {V W : Type*} {G : SimpleGraph V} {t : ℕ} (h : Tough G t)
    (e : W ≃ V) : Tough (G.comap e) t := by
  intro S hs
  let f : (↥(Sᶜ : Set W)) ≃ (↥((e '' S)ᶜ : Set V)) := e.subtypeEquiv (by
    intro x
    simp)
  let g : (G.comap e).induce Sᶜ ≃g G.induce (e '' S)ᶜ :=
    { toEquiv := f, map_rel_iff' := Iff.rfl }
  have hc := Nat.card_congr g.connectedComponentEquiv
  rw [hc] at hs ⊢
  simpa only [Set.ncard_image_of_injective S e.injective] using h (e '' S) hs

theorem isHamiltonian {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hn : 3 ≤ Fintype.card V) (ht : Tough G threshold) : G.IsHamiltonian := by
  let e := (Fintype.equivFin V).symm
  have hn' : 3 ≤ Fintype.card (Fin (Fintype.card V)) := by simpa
  have h := (Classical.choose_spec conjecture.{0}).2 (G.comap e) hn' (ht.relabel e)
  obtain ⟨x,p,hp⟩ := h (by omega)
  let f : G.comap e →g G := ⟨e,fun h ↦ h⟩
  exact fun _ ↦ ⟨f x,p.map f,hp.map (show Function.Bijective f from e.bijective)⟩

/-- Theorem 1.1, with the deletion inequality and the cycle written out.
No vertex enumeration or decidable equality is part of the hypothesis. -/
theorem chvatal :
    ∃ t : ℕ, 0 < t ∧ ∀ {V : Type u} [Finite V] (G : SimpleGraph V),
      3 ≤ Nat.card V →
      (∀ S : Set V, 2 ≤ Nat.card (G.induce Sᶜ).ConnectedComponent →
        t * Nat.card (G.induce Sᶜ).ConnectedComponent ≤ S.ncard) →
      ∃ v, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = Nat.card V ∧ ∀ x, x ∈ p.support := by
  classical
  refine ⟨threshold,threshold_pos,?_⟩
  intro V _ G hn ht
  let := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card] at hn ⊢
  obtain ⟨v,p,hp⟩ := isHamiltonian G hn ht (by omega)
  exact ⟨v,p,hp.isCycle,hp.length_eq,hp.mem_support⟩

end Chvatal
