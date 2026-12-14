import Chvatal.Rotations.Private
import Chvatal.Rotations.Hybrid

/-! # The complete set of offers at a level -/

namespace Chvatal.Rotations

open Finset
open scoped Classical

variable {V P W : Type*} [Fintype V] [DecidableEq V] [Fintype P]
    {H : SimpleGraph V} {A : Set V} {t b d M : ℕ} {τ : ℝ} {block : V → P}
    {L : Level V W} {g : Copy V t → V}

structure Lists (H : SimpleGraph V) (A : Set V) (b d M : ℕ) (g : Copy V t → V) : Prop where
  ok : ∀ i, g i ∈ A ∧ H.Adj i.1 (g i)
  degree : Bound univ g d
  sparse : Local univ Prod.fst g b M

lemma Lists.offers (l : Lists H A b d M g) (hex : Expands H A t)
    (hi : H.IsIndepSet {v | L.Frequent block τ v}) :
    ∃ (J : Finset (Copy V t)) (h : Copy V t → V),
      Distribution L block τ t (d+1) J Prod.fst h ∧ Local J Prod.fst h (b+1) M ∧
      ∀ e ∈ J, h e ∈ A ∧ H.Adj e.1 (h e) := by
  let I := {v | L.Frequent block τ v}
  let J := {e ∈ (univ : Finset (Copy V t)) | L.Keep block τ e.1}
  obtain ⟨h,he,ha,hj⟩ := private_heads hex hi g
  have hh (x : V) :
      {e ∈ (univ : Finset (Copy V t)) | e.1 = x} =
        ({x} : Finset V) ×ˢ (univ : Finset (Unit × Fin t)) := by
    ext e
    simp only [mem_filter,mem_univ,true_and,mem_product,mem_singleton,and_true]
  have hc (x : V) : #{e ∈ (univ : Finset (Copy V t)) | e.1 = x} = t := by
    rw [hh]
    simp
  refine ⟨J,h,⟨?_,l.degree.hybrid (f := Prod.fst) he hj,?_,?_⟩,l.sparse.hybrid he hj,?_⟩
  · intro x
    exact (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans_eq (hc x)
  · intro x hx
    apply Eq.trans _ (hc x)
    apply congrArg Finset.card
    ext e
    simp only [J,mem_filter,mem_univ,true_and]
    exact ⟨And.right,fun hh ↦ ⟨hh.symm ▸ hx,hh⟩⟩
  · intro x
    apply card_le_one.mpr
    intro i h₁ j h₂
    have hu (e : Copy V t) (he : e ∈ J) (hh : τ ≤ L.mass e.1) : e.1 ∈ I :=
      (mem_filter.mp he).2.resolve_left (not_lt.mpr hh)
    obtain ⟨h₁,h₃,h₄⟩ := mem_filter.mp h₁
    obtain ⟨h₂,h₅,h₆⟩ := mem_filter.mp h₂
    exact hj (hu i h₁ h₄) (hu j h₂ h₆) (h₃.trans h₅.symm)
  · intro e _
    by_cases h : e.1 ∈ I
    · exact ha e h
    · rw [he e h]
      exact l.ok e

end Chvatal.Rotations
