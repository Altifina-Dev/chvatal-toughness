import Chvatal.Rotations.Routing
import Chvatal.Rotations.Tickets

/-! # The next level after choosing one cut for each retained offer -/

namespace Chvatal.Rotations.Level

open Finset
open scoped Classical

variable {V E W P : Type*} [DecidableEq V] [DecidableEq E] [DecidableEq W]
    {L : Level V W} {J : Finset E} {f g : E → V} {R : Finset (V × V)}
    {t b d M : ℕ} {α ρ τ : ℝ} {S : Finset (E × W)} {z : E × W → V}

noncomputable def advance (L : Level V W) (f : E → V) (ha : 0 ≤ α)
    (S : Finset (E × W)) (z : E × W → V) : Level V (E × W) where
  bin v := {i ∈ S | z i = v}
  weight := L.price α
  past := L.record f
  nonneg i := mul_nonneg ha (L.nonneg i.2)

variable [Fintype V] [Fintype P] {block : V → P}

omit [DecidableEq E] [DecidableEq W] in
lemma advance_total (L : Level V W) (f : E → V) (ha : 0 ≤ α)
    (S : Finset (E × W)) (z : E × W → V) :
    (L.advance f ha S z).total = ∑ i ∈ S, L.price α i :=
  group_by S z (L.price α)

lemma advance_cap (h : Distribution L block τ t d J f g) (hi : L.Invariant block ρ)
    (hr : Rates t b d α ρ τ) (hh : Bound R Prod.snd 2)
    (hs : S ⊆ L.tickets J f) (hz : ∀ i ∈ S, (g i.1,z i) ∈ R) (v : V) :
    (L.advance f hr.scale S z).mass v ≤ 1 := by
  have he := route (p := fun i ↦ g i.1) (w := L.price α) hs
    (fun i ↦ mul_nonneg hr.scale (L.nonneg _)) hz (L.pivot_mass J f g α) v
  apply he.trans
  rw [← sum_row]
  calc
    _ ≤ ∑ _x ∈ row R v, (1:ℝ)/2 := sum_le_sum fun x _ ↦
      send_cap h.incoming hr hi.cap x (h.unique x)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      have hh' : ((row R v).card : ℝ) ≤ 2 := by exact_mod_cast row_card hh v
      linarith

omit [Fintype V] in
lemma advance_trail (ha : 0 ≤ α) (hs : S ⊆ L.tickets J f)
    (hz : ∀ i ∈ S, (g i.1,z i) ∈ R) (U : Set V) (x : V) :
    (L.advance f ha S z).trail U x ≤
      send R Prod.fst Prod.snd (give J f g α (L.including U)) x := by
  apply route (p := fun i ↦ g i.1) (w := L.marked f α U) hs _ hz
    (L.pivot_marked J f g α U) x
  intro i
  unfold marked
  split
  · exact mul_nonneg ha (L.nonneg _)
  · exact le_rfl

lemma advance_contract (h : Distribution L block τ t d J f g) (ho : Local J f g b M)
    (hr : Rates t b d α ρ τ) (hl : Bound R Prod.fst 2) (hh : Bound R Prod.snd 2)
    (hs : S ⊆ L.tickets J f) (hz : ∀ i ∈ S, (g i.1,z i) ∈ R)
    (U : Set V) (hu : (1+t)*(active (L.including U)).card ≤ M) :
    L.Contracts (L.advance f hr.scale S z) ρ U := by
  apply (energy_mono ((L.advance f hr.scale S z).trail_nonneg U)
    (advance_trail hr.scale hs hz U)).trans
  apply (energy_send hl hh _).trans
  norm_num
  exact ho.contract h.out h.incoming hr hu

end Chvatal.Rotations.Level
