import Chvatal.Cuts.CellSupply

/-! # A matching avoiding a prescribed set of outside labels -/

namespace Chvatal.Cuts

open Finset Join.Sample Outside
open scoped Classical

variable {V X I : Type*} [Finite V] [Finite X] [DecidableEq V]
    {cell : V → X} {G : SimpleGraph V} {U : I → Set X} {l : I → ℕ}
    {P K B b : ℕ}

noncomputable def avoidSize (B b l : ℕ) := l / (4*B*b)

omit [Finite X] [DecidableEq V] in
lemma avoid_index {m : ℕ} {inside outside : Fin m → V} (hp : 0 < P) (hm : 0 < m)
    (hi : ∀ v, {j | inside j = v}.ncard ≤ P) (ho : Function.Injective outside)
    {C D : Set V} (hc : C.ncard ≤ 2*slots P m) (hd : 4*D.ncard ≤ m) :
    ∃ j, inside j ∉ C ∧ outside j ∉ C ∧ outside j ∉ D := by
  have hh : (inside ⁻¹' C).ncard ≤ P*C.ncard := by
    rw [fibre_sum]
    have hb := sum_le_card_nsmul C.toFinite.toFinset (fun v ↦ {j | inside j = v}.ncard)
      P (fun v _ ↦ hi v)
    rwa [smul_eq_mul,← Set.ncard_eq_toFinset_card,mul_comm C.ncard] at hb
  have hu (W : Set V) : (outside ⁻¹' W).ncard ≤ W.ncard :=
    Set.ncard_le_ncard_of_injOn outside (fun _ hx ↦ hx) ho.injOn
  have h₁ : 4*(P*C.ncard) ≤ m := calc
    _ ≤ 4*(P*(2*slots P m)) := by gcongr
    _ = 8*P*slots P m := by ring
    _ ≤ m := Nat.mul_div_le _ _
  have h₂ : C.ncard ≤ P*C.ncard := Nat.le_mul_of_pos_left _ hp
  by_contra! h
  have hs : (Set.univ : Set (Fin m)) ⊆
      (inside ⁻¹' C) ∪ (outside ⁻¹' C) ∪ (outside ⁻¹' D) := by
    intro j _
    by_cases h₁ : inside j ∈ C
    · exact Or.inl (Or.inl h₁)
    by_cases h₂ : outside j ∈ C
    · exact Or.inl (Or.inr h₂)
    exact Or.inr (h j h₁ h₂)
  have he := (Set.ncard_le_ncard hs).trans (Set.ncard_union_le _ _)
  rw [Set.ncard_univ,Nat.card_fin] at he
  have := Set.ncard_union_le (inside ⁻¹' C) (outside ⁻¹' C)
  have := hu C
  have := hu D
  omega

namespace External

variable (S : Selection G (fun i ↦ cell ⁻¹' U i) l P K) (i : I)

def labels := Set.range (fun j : Fin (l i) ↦ cell (S.outside ⟨i,j⟩))

omit [DecidableEq V] in
theorem avoid (s : Sizes cell b B) (hp : 0 < P) (hm : 0 < l i)
    (W : Set X) (hw : W.ncard ≤ avoidSize B b (l i)) :
    ∃ M : Test G (slots P (l i)), ∀ j, cell (M.ends j false) ∈ U i ∧
      cell (M.ends j true) ∈ labels S i ∧ cell (M.ends j true) ∉ U i ∧
      cell (M.ends j true) ∉ W := by
  have hd : 4*(cell ⁻¹' W).ncard ≤ l i := calc
    _ ≤ 4*(B*b*W.ncard) := Nat.mul_le_mul_left _ (s.bounds W).2
    _ ≤ 4*(B*b*avoidSize B b (l i)) := by gcongr
    _ = 4*B*b*avoidSize B b (l i) := by ring
    _ ≤ _ := Nat.mul_div_le _ _
  apply Test.greedy (fun x y ↦ cell x ∈ U i ∧ cell y ∈ labels S i ∧
    cell y ∉ U i ∧ cell y ∉ W)
  intro C hc
  obtain ⟨j,hj,hj',hj''⟩ := avoid_index (inside := fun k ↦ S.inside ⟨i,k⟩)
    hp hm (S.capacity i) (S.distinct i) hc hd
  exact ⟨_,hj,_,hj',S.adj ⟨i,j⟩,S.mem ⟨i,j⟩,⟨j,rfl⟩,S.out ⟨i,j⟩,hj''⟩

end External

end Chvatal.Cuts
