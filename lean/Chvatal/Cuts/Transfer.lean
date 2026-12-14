import Chvatal.Cuts.Labels

/-!
# From successful tests to the component bound

All three contributions to a slice can be bounded using the same power
of the scale. Consequently it suffices to take J = J₀r in the merge
rule. No faster growth of J is needed.
-/

namespace Chvatal.Cuts

open SimpleGraph Groups

variable {V : Type*} [Finite V] {T H : SimpleGraph V} {Δ J r : ℕ}
    {d e α β : ℝ} {Y Z : Set V}

/-- An untested group has few labels per boundary edge. A tested
group must reach many distinct labels in the slice or the deletion. -/
def Protected (T H : SimpleGraph V) (r J : ℕ) (α β : ℝ) : Prop :=
  ∃ (F : Family V) (R : Lists V), Generated T r J F R ∧
    (∀ a U, U ∈ F a → U ⊆ R a U) ∧
    ∀ Z Y, Slice H r Z Y → ∀ U ⊆ Y, U ∈ F (cost T U) →
      (U.ncard : ℝ) ≤ α * cost T U ∨
      (U.ncard : ℝ) ≤ β * (reaches T R Y Z U).ncard

noncomputable def coefficient (Δ J : ℕ) (α β : ℝ) :=
  α * Δ + β + (1+β) * (4 * Δ / (J : ℝ))

theorem label_bound (ht : T.Connected) (hle : T ≤ H)
    (hdeg : ∀ x, (T.neighborSet x).ncard ≤ Δ) (hj : 0 < J)
    (ha : 0 ≤ α) (hb : 0 ≤ β) {R : ℝ} (hR : 1 ≤ R)
    (hp : Protected T H r (J*r) (α*R) (β*R)) (hr : 0 < r)
    (hy : Slice H r Z Y) :
    (Y.ncard : ℝ) ≤ coefficient Δ J α β * R * Z.ncard := by
  obtain ⟨F,L,hg,hi,hh⟩ := hp
  have hr' : 0 < R := by linarith
  have hh' := scale_bound hg ht hy hle (Nat.mul_pos hj hr) hi
    (mul_nonneg ha hr'.le) (mul_nonneg hb hr'.le) (fun U hu hs ↦
      (hh Z Y hy U hu hs).elim
        (fun h ↦ h.trans (le_add_of_nonneg_right (by positivity)))
        (fun h ↦ h.trans (le_add_of_nonneg_left (by positivity))))
  have hc : (cost T Y : ℝ) ≤ (Δ : ℝ) * Z.ncard := by
    exact_mod_cast hy.cost_bound hle hdeg
  have he : 4 * (r : ℝ) * (cost T Y : ℝ) / ↑(J*r) = 4 * (cost T Y : ℝ) / J := by
    rw [Nat.cast_mul]
    field_simp
  rw [he] at hh'
  have hx : 1 + β*R ≤ (1+β)*R := by linarith
  apply hh'.trans
  calc
    _ ≤ α * R * ((Δ : ℝ) * Z.ncard) + β * R * Z.ncard +
        (1+β)*R * (4 * ((Δ : ℝ) * Z.ncard) / J) := by gcongr
    _ = _ := by unfold coefficient; ring

theorem transfer (ht : T.Connected) (hle : T ≤ H)
    (hdeg : ∀ x, (T.neighborSet x).ncard ≤ Δ) (hj : 0 < J)
    (hd : d ≤ 1) (he : 0 ≤ e) (he' : e < 1-d)
    (ha : 0 ≤ α) (hb : 0 ≤ β)
    (hp : ∀ n : ℕ, Protected T H (2^n) (J * 2^n)
      (α * ((2 : ℝ)^n)^e) (β * ((2 : ℝ)^n)^e)) :
    Power H d (coefficient Δ J α β / (1 - 2^(e + (d-1)))) := by
  refine power_of_bands hd he' (by unfold coefficient; positivity) ?_
  intro S
  obtain ⟨B,hb',hs⟩ := omit_max (H.induce Sᶜ)
  refine ⟨B,hb',?_⟩
  intro n
  have hr : 1 ≤ ((2 : ℝ)^n)^e :=
    Real.one_le_rpow (one_le_pow₀ (by norm_num)) he
  have hx := label_bound ht hle hdeg hj ha hb hr (hp n) (by positivity) (slice_band hs n)
  rwa [Set.ncard_image_of_injective _ Subtype.val_injective] at hx

end Chvatal.Cuts
