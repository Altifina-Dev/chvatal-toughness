import Chvatal.Strands.Targets
import Chvatal.Strands.Input
import Chvatal.Layers

/-!
# Private pivots for one activation

Hall failure on a set of parents would put all of their arcs on too
few vertices. The bound on the ball permits the density estimate for
this entire set.
-/

namespace Chvatal.Strands

open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {F K : SimpleGraph V} {A W D : Set V} {t M d : ℕ}

namespace Routing

variable (R : Routing F A W t M)

lemma enough (small : (d+1) * D.ncard ≤ M)
    (room : (t : ℝ) ^ (0.001 : ℝ) * (d+1 : ℝ) < t)
    (S : Set D) (Z : Set V)
    (all : ∀ a ∈ S, ∀ k, R.towards false (a.val, k) ∈ Z) : S.ncard * d ≤ Z.ncard := by
  by_contra! h
  have pos : 0 < S.ncard := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn, zero_mul] at h
    omega
  let X := Subtype.val '' S ∪ Z
  have hx : X.ncard ≤ (d+1) * S.ncard := by
    refine (Set.ncard_union_le _ _).trans ?_
    rw [Set.ncard_image_of_injective _ Subtype.val_injective, add_mul, one_mul, mul_comm d]
    omega
  have hM : X.toFinset.card ≤ M := by
    rw [← Set.ncard_eq_toFinset_card']
    exact hx.trans ((Nat.mul_le_mul_left _ (Set.ncard_le_card S)).trans small)
  let f (z : D × Fin t) := (z.1.val, z.2)
  have he : S.ncard * t ≤
      {e | e.1 ∈ X.toFinset ∧ R.towards false e ∈ X.toFinset}.ncard := by
    conv_lhs => rw [← Nat.card_fin t, ← Set.ncard_univ, ← Set.ncard_prod]
    refine Set.ncard_le_ncard_of_injOn f ?_ ?_
    · intro a ha
      obtain ⟨hs, _⟩ := ha
      exact ⟨Set.mem_toFinset.mpr (.inl ⟨a.1, hs, rfl⟩),
        Set.mem_toFinset.mpr (.inr (all a.1 hs a.2))⟩
    · intro a _ b _ eq
      exact Prod.ext (Subtype.ext (Prod.mk.inj eq).1) (Prod.mk.inj eq).2
  have count := (Nat.cast_le.mpr he).trans (R.density false X.toFinset hM)
  rw [← Set.ncard_eq_toFinset_card'] at count
  have bound := count.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hx) (by positivity))
  push_cast at bound
  rw [mul_comm (S.ncard : ℝ), ← mul_assoc] at bound
  exact room.not_ge (le_of_mul_le_mul_right bound (by exact_mod_cast pos))

theorem private_pivots (small : (d+1) * D.ncard ≤ M)
    (room : (t : ℝ) ^ (0.001 : ℝ) * (d+1 : ℝ) < t)
    (sub : R.graph ≤ K) : Nonempty (Private K D A d) := by
  let r (a : D × Fin d) (y : V) := ∃ k, R.towards false (a.1, k) = y
  have hall_bound (U : Set (D × Fin d)) : U.ncard ≤ (nextSet r U).ncard := by
    let S := Prod.fst '' U
    have hu : U ⊆ S ×ˢ (Set.univ : Set (Fin d)) := fun a ha ↦ ⟨⟨a, ha, rfl⟩, Set.mem_univ _⟩
    refine (Set.ncard_le_ncard hu).trans ?_
    rw [Set.ncard_prod, Set.ncard_univ, Nat.card_fin]
    refine R.enough small room S _ ?_
    rintro a ⟨b, hb, rfl⟩ k
    exact ⟨b, hb, k, rfl⟩
  obtain ⟨f, inj, hf⟩ := hall r hall_bound
  refine ⟨⟨f, inj⟩, ?_, ?_⟩
  · intro a
    obtain ⟨k, hk⟩ := hf a
    change f a ∈ A
    rw [← hk]
    exact R.target (a.1, false, k)
  · intro a
    obtain ⟨k, hk⟩ := hf a
    change K.Adj a.1.val (f a)
    rw [← hk]
    exact sub (R.edge (a.1, false, k))

end Routing

end Chvatal.Strands
