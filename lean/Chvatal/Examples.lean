import Chvatal.Toughness
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-!
# Noncomplete examples for every toughness threshold

For a complete graph missing one edge, a deletion that leaves two
components must leave exactly the endpoints of that edge. Thus these
graphs attain the order bound for noncomplete tough graphs.
-/

namespace Chvatal

open SimpleGraph

variable {V : Type*} {a b : V} {t : ℕ}

private lemma few_components {G : SimpleGraph V} (h : G.Preconnected) :
    Nat.card G.ConnectedComponent ≤ 1 := by
  let := h.subsingleton_connectedComponent
  exact Finite.card_le_one_iff_subsingleton.mpr inferInstance

/-- Complete graphs satisfy every integral toughness threshold. -/
theorem tough_top (V : Type*) (t : ℕ) : Tough (⊤ : SimpleGraph V) t := by
  intro S hs
  have hc : ((⊤ : SimpleGraph V).induce Sᶜ).Preconnected := by
    intro x y
    by_cases h : x = y
    · subst y
      exact .rfl
    · exact Adj.reachable ((top_adj x.val y.val).mpr (fun e => h (Subtype.ext e)))
  have := few_components hc
  omega

theorem delete_edge_ne_top (hab : a ≠ b) :
    (⊤ : SimpleGraph V).deleteEdges {s(a,b)} ≠ ⊤ := by
  intro he
  have h : ((⊤ : SimpleGraph V).deleteEdges {s(a,b)}).Adj a b := by
    rw [he]
    exact (top_adj _ _).mpr hab
  exact (deleteEdges_adj.mp h).2 rfl

/-- Exact threshold for a complete graph with one edge missing. -/
theorem tough_delete_edge_iff [Finite V] (hab : a ≠ b) :
    Tough ((⊤ : SimpleGraph V).deleteEdges {s(a,b)}) t ↔ 2*t+2 ≤ Nat.card V := by
  refine ⟨fun h => h.order_of_not_top (delete_edge_ne_top hab),?_⟩
  intro hn S hs
  let H := ((⊤ : SimpleGraph V).deleteEdges {s(a,b)}).induce Sᶜ
  change 2 ≤ Nat.card H.ConnectedComponent at hs
  have hsub : Sᶜ ⊆ ({a,b} : Set V) := by
    intro v hv
    by_contra hv'
    let z : ↥(Sᶜ : Set V) := ⟨v,hv⟩
    have hr (x : ↥(Sᶜ : Set V)) : H.Reachable z x := by
      by_cases he : v = x.val
      · rw [show z = x from Subtype.ext he]
      apply Adj.reachable
      refine deleteEdges_adj.mpr ⟨(top_adj _ _).mpr he,?_⟩
      intro h
      rcases Sym2.eq_iff.mp (show s(v,x.val) = s(a,b) from h) with h | h
      · exact hv' (.inl h.1)
      · exact hv' (.inr h.1)
    have hc : H.Preconnected := fun x y => (hr x).symm.trans (hr y)
    have := few_components hc
    omega
  have hc : (Sᶜ : Set V).ncard ≤ 2 :=
    (Set.ncard_le_ncard hsub).trans_eq (Set.ncard_pair hab)
  have he : Nat.card H.ConnectedComponent ≤ (Sᶜ : Set V).ncard := by
    rw [← Nat.card_coe_set_eq]
    exact Nat.card_le_card_of_surjective H.connectedComponentMk (fun c => c.exists_rep)
  have := Set.ncard_compl_add_ncard S
  exact (Nat.mul_le_mul_left t (he.trans hc)).trans (by omega)

/-- Every sufficiently large order admits a noncomplete t-tough graph. -/
theorem noncomplete_tough_on_fin {n : ℕ} (hn : 2*t+2 ≤ n) :
    ∃ G : SimpleGraph (Fin n), G ≠ ⊤ ∧ Tough G t := by
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  have h : a ≠ b := fun he => Nat.zero_ne_one (congrArg Fin.val he)
  exact ⟨_,delete_edge_ne_top h,(tough_delete_edge_iff h).mpr (by rwa [Nat.card_fin])⟩

/-- The noncomplete cases of the conjecture occur at arbitrarily large orders. -/
theorem exists_noncomplete_tough (t m : ℕ) :
    ∃ n : ℕ, m ≤ n ∧ 3 ≤ n ∧ ∃ G : SimpleGraph (Fin n), G ≠ ⊤ ∧ Tough G t :=
  ⟨max m (max 3 (2*t+2)),by omega,by omega,noncomplete_tough_on_fin (by omega)⟩

end Chvatal
