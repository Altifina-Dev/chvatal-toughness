import Chvatal.Cuts.Small
import Chvatal.Factor.Expansion
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Local independence from the universal sparsity condition

In a maximal subgraph of maximum degree f, the saturated vertices
consume at least f incidences each. On the other vertices all host edges
are present. A maximal independent set there covers them by its closed
neighborhoods, of size at most f each.
-/

namespace Chvatal.Cells

open Finset SimpleGraph Cuts
open scoped Classical

variable {V : Type*} [Finite V] {G : SimpleGraph V} {f L : ℕ}

private theorem saturated_graph (G : SimpleGraph V) (f : ℕ) :
    ∃ H : SimpleGraph V, H ≤ G ∧ (∀ x, (H.neighborSet x).ncard ≤ f) ∧
      ∀ x y, (H.neighborSet x).ncard < f → (H.neighborSet y).ncard < f →
        G.Adj x y → H.Adj x y := by
  let T : Set (SimpleGraph V) := {H | H ≤ G ∧ ∀ x, (H.neighborSet x).ncard ≤ f}
  have ht : T.Nonempty := ⟨⊥, bot_le, fun _ => by simp⟩
  obtain ⟨H, ⟨hsub, hdeg⟩, hmax⟩ := T.toFinite.exists_maximal ht
  refine ⟨H, hsub, hdeg, ?_⟩
  intro x y hx hy ha
  let K : SimpleGraph V := {
    Adj u v := H.Adj u v ∨ (u = x ∧ v = y) ∨ (u = y ∧ v = x)
    symm := ⟨fun _ _ h => h.elim (fun h => Or.inl h.symm)
      (fun h => Or.inr (h.symm.imp And.symm And.symm))⟩
    loopless := ⟨by
      rintro u (hu | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hu.ne rfl
      · exact ha.ne rfl
      · exact ha.ne rfl⟩ }
  have hk : K ∈ T := by
    constructor
    · rintro u v (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hsub h
      · exact ha
      · exact ha.symm
    intro u
    by_cases h : u = x
    · subst u
      have hh : K.neighborSet x ⊆ H.neighborSet x ∪ {y} := by
        rintro v (hv | ⟨_, rfl⟩ | ⟨hn, _⟩)
        · exact Or.inl hv
        · exact Or.inr rfl
        · exact (ha.ne hn).elim
      exact (Set.ncard_le_ncard hh).trans ((Set.ncard_union_le _ _).trans
        (by rw [Set.ncard_singleton]; exact hx))
    by_cases h' : u = y
    · subst u
      have hh : K.neighborSet y ⊆ H.neighborSet y ∪ {x} := by
        rintro v (hv | ⟨hn, _⟩ | ⟨_, rfl⟩)
        · exact Or.inl hv
        · exact (h hn).elim
        · exact Or.inr rfl
      exact (Set.ncard_le_ncard hh).trans ((Set.ncard_union_le _ _).trans
        (by rw [Set.ncard_singleton]; exact hy))
    have hh : K.neighborSet u ⊆ H.neighborSet u := by
      rintro v (hv | ⟨hn, _⟩ | ⟨hn, _⟩)
      · exact hv
      · exact (h hn).elim
      · exact (h' hn).elim
    exact (Set.ncard_le_ncard hh).trans (hdeg _)
  have he : K ≤ H := hmax hk (fun _ _ h => Or.inl h)
  exact he (Or.inr (Or.inl ⟨rfl, rfl⟩))

private theorem saturated_card (G : SimpleGraph V) (f : ℕ) :
    f * {v | f ≤ (G.neighborSet v).ncard}.ncard ≤ 2 * G.edgeSet.ncard := by
  let _ := Fintype.ofFinite V
  have hh := Factor.cost_high (G := G) (X := ∅)
    (Y := {v | f ≤ (G.neighborSet v).ncard}) (k := f) (fun _ hx => by simpa using hx)
  refine hh.trans ((Set.ncard_le_card _).trans_eq ?_)
  rw [Nat.card_eq_fintype_card, G.dart_card_eq_twice_card_edges,
    ← Nat.card_coe_set_eq, edgeFinset_card, Nat.card_eq_fintype_card]

/-- Every sparse f-bounded subgraph hypothesis in this statement concerns
a spanning subgraph of the induced graph on the small set itself. -/
theorem local_independence (hf : 0 < f)
    (hs : ∀ X : Set V, X.ncard ≤ L → ∀ H : SimpleGraph X, H ≤ G.induce X →
      (∀ x, (H.neighborSet x).ncard ≤ f) → 4 * H.edgeSet.ncard ≤ f * X.ncard) :
    LocalIndependence G f L := by
  intro X hx
  obtain ⟨H, hsub, hdeg, hsaturate⟩ := saturated_graph (G.induce X) f
  let S := {v | f ≤ (H.neighborSet v).ncard}
  let T := Sᶜ
  have hs' : 2 * S.ncard ≤ X.ncard := by
    refine Nat.le_of_mul_le_mul_left ?_ hf
    have hh := saturated_card H f
    have hh' := hs X hx H hsub hdeg
    unfold S
    linarith
  obtain ⟨I, hi, hind, hcov⟩ := independent_dominating H T
  have hl (x) (hx : x ∈ T) : (H.neighborSet x).ncard < f := lt_of_not_ge hx
  have hn : (neighbors H I).ncard ≤ (f - 1) * I.ncard := by
    have hh : ∀ x ∈ I, (H.neighborSet x \ ∅).ncard ≤ f - 1 := by
      intro x hx
      rw [Set.sdiff_empty]
      exact Nat.le_sub_one_of_lt (hl x (hi hx))
    simpa using neighbors_bound hh
  have ht : T.ncard ≤ f * I.ncard := by
    have h := (Set.ncard_le_ncard hcov).trans (Set.ncard_union_le _ _)
    have he := Nat.sub_mul f 1 I.ncard
    rw [one_mul] at he
    have hu := Nat.le_mul_of_pos_left I.ncard hf
    omega
  refine ⟨Subtype.val '' I, ?_, ?_, ?_⟩
  · rintro _ ⟨x, _, rfl⟩
    exact x.property
  · apply G.isIndepSet_iff.mpr
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy ha
    exact H.isIndepSet_iff.mp hind hx hy (fun h => hxy (congrArg Subtype.val h))
      (hsaturate x y (hl _ (hi hx)) (hl _ (hi hy)) ha)
  · have hh : S.ncard + T.ncard = X.ncard := by
      rw [← Nat.card_coe_set_eq X]
      exact Set.ncard_add_ncard_compl S
    rw [Set.ncard_image_of_injective _ Subtype.val_injective, Nat.mul_assoc]
    omega

end Chvatal.Cells
