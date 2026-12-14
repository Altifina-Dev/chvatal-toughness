import Chvatal.Covers.State

/-! # Starting from the prescribed matching -/

namespace Chvatal.Covers

open Finset SimpleGraph Strands
open scoped Classical

universe u

variable {V : Type u} [Fintype V] {T : Setup V} {G : SimpleGraph V}

lemma matching_acyclic (hm : ∀ x, deg G x ≤ 1) : G.IsAcyclic := by
  apply isAcyclic_iff_forall_adj_isBridge.mpr
  intro x y he
  rw [isBridge_iff]
  rintro ⟨p⟩
  cases p with
  | nil => exact he.ne rfl
  | cons e _ =>
    obtain ⟨h,hn⟩ := deleteEdges_adj.mp e
    have hh := Set.ncard_le_one_iff_subsingleton.mp (hm x) h he
    apply hn
    rw [hh]
    exact rfl

theorem best_exists (T : Setup V) (hs : T.fixed ≤ T.graph)
    (hm : ∀ v, deg T.fixed v ≤ 1) (hd : ∀ v, 1 ≤ T.demand v) :
    ∃ G, Best T G := by
  let S := {G : SimpleGraph V | Legal T G ∧ ∀ v, deg G v ≤ T.demand v}
  have hn : S.Nonempty :=
    ⟨T.fixed,⟨hs,le_rfl,safe_of_acyclic (matching_acyclic hm) _⟩,fun v ↦ (hm v).trans (hd v)⟩
  let S' := S.toFinite.toFinset
  have hn' : S'.Nonempty := by
    obtain ⟨G,hG⟩ := hn
    exact ⟨G,(S.toFinite.mem_toFinset).mpr hG⟩
  obtain ⟨G,hG,h⟩ := S'.exists_max_image score hn'
  obtain ⟨hh,hf⟩ := (S.toFinite.mem_toFinset).mp hG
  exact ⟨G,hh,hf,fun H hH h' ↦ h H ((S.toFinite.mem_toFinset).mpr ⟨hH,h'⟩)⟩

theorem Best.named (h : Best T G) :
    ∃ (N : Type u) (_ : Fintype N), Nonempty (State T N) := by
  let m (v : V) := T.demand v - deg G v
  let N := Σ v, Fin (m v)
  have he (v : V) : ∑ i : N, hit v i.1 = m v := by
    change ∑ i : (Σ x, Fin (m x)), hit v i.1 = m v
    rw [Fintype.sum_sigma]
    rw [sum_eq_single v]
    · simp [hit]
    · intro w _ hn
      simp [hit,hn.symm]
    · simp
  refine ⟨N,inferInstance,⟨G,Sigma.fst,h,?_⟩⟩
  intro v
  rw [he]
  exact Nat.add_sub_of_le (h.fits v)

end Chvatal.Covers
