import Chvatal.Covers.Confine
import Chvatal.Covers.Arena

/-! # Constructing the arena for every obstruction -/

namespace Chvatal.Covers

open Finset SimpleGraph
open scoped Classical

variable {V N : Type*} [Fintype V] [DecidableEq V] [Fintype N]
    {T : Setup V} {s : State T N} {L : Finset (Move N V)} {Q : Finset N}
    {k u n : ℕ} {W : Finset V} {F : Finset (Finset V)} {A : Set V}

theorem geometry (ha : 1 ≤ T.radius) (hd : ∀ x ∈ A, T.demand x = 2)
    (hf : ∀ x ∈ A, T.fixed.neighborSet x = ∅)
    (hk : 6*((n+1)*4)*((T.radius+2+1)*2) ≤ k)
    (h : (system T N ((n+1)*4)).Obstruction F k u s L Q W) :
    ∃ (R Z : Finset V) (block : V → V), Q.card ≤ 3*R.card ∧ Z.card ≤ 2*R.card ∧
      Nonempty (Rotations.Arena T.graph A R Z W block (width T * 2) n) := by
  let Z := zone s.graph (T.radius+2) (region L)
  have he : Z.toFinset.card = Z.ncard := by rw [← Set.ncard_coe_finset,Set.coe_toFinset]
  have hb : 6*Z.toFinset.card ≤ Q.card := by
    have hu : Move.Usable s ((n+1)*4) L := h.usable
    have hh := (zone_bound s.best.linear (T.radius+2) (region L)).trans
      (Nat.mul_le_mul_right _ (region_bound hu))
    rw [he]
    calc
      _ ≤ _ := Nat.mul_le_mul_left 6 hh
      _ = 6*((n+1)*4)*((T.radius+2+1)*2)*L.card := by ring
      _ ≤ k * L.card := Nat.mul_le_mul_right _ hk
      _ ≤ _ := by have := h.many; omega
  obtain ⟨R,hr,hz,ht,hsep,hs⟩ := s.select Q Z.toFinset hb
  obtain ⟨D⟩ := orient s.graph
  refine ⟨R,Z.toFinset,rep (key s.graph (width T)),hr,hz,
    ⟨arena s.best D ha hd hf ?_ hs ?_ ?_⟩⟩
  · intro r hr
    obtain ⟨j,_,rfl⟩ := ht r hr
    exact s.deficient j
  · rintro r hr ⟨y,hy,hn⟩
    exact hsep r hr (Set.mem_toFinset.mpr ⟨y,hy,hn.mono (by omega)⟩)
  · exact fun _ hi _ _ hw ↦ confine h ht hi hw

end Chvatal.Covers
