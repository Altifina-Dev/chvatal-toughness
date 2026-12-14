import Chvatal.Rotations.Support

/-! # One witness per start and the cap on the final level -/

namespace Chvatal.Rotations.Level

open Finset
open scoped Classical

variable {V P W : Type*} [Fintype V] [DecidableEq V] [Fintype P]
    (T : Finset V) (block : V → P) (ρ : ℝ)

def seed (T : Finset V) : Level V V where
  bin v := if v ∈ T then {v} else ∅
  weight _ := 1
  past _ := ∅
  nonneg _ := zero_le_one

omit [Fintype V] in
lemma seed_mass (v : V) :
    (seed T).mass v = if v ∈ T then 1 else 0 := by
  by_cases hv : v ∈ T <;> simp [mass,seed,hv]

lemma seed_total : (seed T).total = T.card := by
  simp only [total,seed_mass,← sum_filter]
  simp

lemma seed_invariant : (seed T).Invariant block ρ := by
  have hh (U : Set V) : (seed T).trail U = 0 := by
    funext v
    simp [trail,hit,seed]
  constructor
  · intro v
    rw [seed_mass]
    split <;> norm_num
  · simp [hh,size,energy,seed_total]
  · simp only [hh,energy,Pi.zero_apply,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,sum_const_zero,seed_total]
    positivity

lemma seed_small (K : ℕ) : (seed T).Small K K := by
  intro U hu
  have he : active ((seed T).trail U) = ∅ := by
    ext x
    simp [active,trail,hit,seed]
  have h := including_card (seed T) U
  rw [he,card_empty,add_zero] at h
  exact h.trans hu

omit [DecidableEq V] in
lemma total_le {L : Level V W} {block : V → P} {ρ : ℝ} (h : L.Invariant block ρ)
    (ht : ∀ v, ∀ i ∈ L.bin v, v ∈ T) : L.total ≤ T.card := by
  have he : L.total = ∑ v ∈ T, L.mass v := by
    symm
    apply sum_subset (subset_univ _)
    intro v _ hv
    have hh : L.bin v = ∅ := eq_empty_of_forall_notMem fun i hi ↦ hv (ht v i hi)
    simp [mass,hh]
  rw [he]
  simpa using sum_le_sum (s := T) (fun v _ ↦ h.cap v)

end Chvatal.Rotations.Level
