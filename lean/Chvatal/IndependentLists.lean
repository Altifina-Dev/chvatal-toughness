import Chvatal.Groups.Packing

/-!
# Lists for all independent sets (Lemma 3.3)

The indices of the lists are their generating groups. Equal lists with
different indices are counted separately.
-/

namespace Chvatal

open SimpleGraph Finset Groups
open scoped Classical

variable {V : Type*} [Finite V] {G : SimpleGraph V} {T : ℕ}

theorem independent_lists (ht : 0 < T)
    (hex : ∀ I : Set V, G.IsIndepSet I → 100 * T * I.ncard ≤ (neighbors G I).ncard) :
    ∃ (H : Finset (Set V)) (L : Set V → Set V),
      (∀ U ∈ H, 0 < U.ncard ∧ (L U).ncard = T * U.ncard ∧ L U ⊆ neighbors G U) ∧
      (∀ v (j : ℕ), 0 < j →
        #{U ∈ H | v ∈ L U ∧ (L U).ncard = T*j} ≤ 100*T*(10^16*T^2)^(2*j-1)) ∧
      ∀ I : Set V, G.IsIndepSet I → ∃ U : Finset (Set V),
        U ⊆ H ∧ (∀ D ∈ U, L D ⊆ neighbors G I) ∧
        (∀ D ∈ U, ∀ E ∈ U, D ≠ E → Disjoint (L D) (L E)) ∧
        49 * T * I.ncard ≤ 50 * ∑ D ∈ U, (L D).ncard := by
  obtain ⟨F,R,p⟩ := prepare ht (show Expansion G T from hex)
  let H := {D : Set V | 0 < D.ncard ∧ D ∈ F D.ncard}.toFinite.toFinset
  let L (D : Set V) := R D.ncard D
  have hh (D : Set V) : D ∈ H ↔ 0 < D.ncard ∧ D ∈ F D.ncard := by simp [H]
  have hl (D : Set V) (hd : D ∈ H) : (L D).ncard = T*D.ncard ∧ L D ⊆ neighbors G D :=
    p.aux _ ((hh D).mp hd).1 D ((hh D).mp hd).2
  refine ⟨H,L,fun D hd ↦ ⟨((hh D).mp hd).1,hl D hd⟩,?_,?_⟩
  · intro v j hj
    apply le_trans _ (p.load j hj v)
    apply card_le_card
    intro D hmem
    obtain ⟨hd,hv,he⟩ := mem_filter.mp hmem
    have e : D.ncard = j := Nat.eq_of_mul_eq_mul_left ht ((hl D hd).1.symm.trans he)
    subst j
    exact mem_filter.mpr ⟨((hh D).mp hd).2,hv⟩
  · intro I hi
    obtain ⟨S,hs,hS⟩ := original p I
    have hr (U : Set V) : ¬ cross R U U := fun e ↦ e.1 rfl
    have hsym (U W : Set V) (e : cross R U W) : cross R W U :=
      ⟨e.1.symm, by rw [Set.inter_comm]; exact e.2⟩
    obtain ⟨A,U,pa,_,hu,hsep,hb⟩ := merge_prune (packing_closed p hi) hr hsym
      (fun _ hp D hd ↦ (hp.1 D hd).2.1) hs
    have hU : U ⊆ H := fun D hd ↦ (hh D).mpr (pa.1 D (hu hd)).2
    refine ⟨U,hU,?_,?_,?_⟩
    · intro D hd x hx
      obtain ⟨y,hy,e⟩ := (hl D (hU hd)).2 hx
      exact ⟨y,(pa.1 D (hu hd)).1 hy,e⟩
    · intro D hd E he hn
      exact Set.disjoint_left.mpr fun x hx hy ↦ hsep D hd E he ⟨hn,x,hx,hy⟩
    · rw [hS] at hb
      have hh' : 49 * I.ncard ≤ 50 * ∑ D ∈ U, D.ncard := by omega
      rw [sum_congr rfl (g := fun D ↦ T * D.ncard) (fun D hd ↦ (hl D (hU hd)).1),
        ← mul_sum]
      convert Nat.mul_le_mul_left T hh' using 1 <;> ring

end Chvatal
