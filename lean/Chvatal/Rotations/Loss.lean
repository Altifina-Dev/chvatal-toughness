import Chvatal.Rotations.Routing
import Chvatal.Rotations.Tickets

/-!
# Discarding forbidden pivots

At each visited vertex forbid the vertex itself and the pivots that
can lead to it. This also forbids every earlier pivot, without keeping
a second record of the pivots in the witness.
-/

namespace Chvatal.Rotations

open Finset
open scoped Classical

variable {V D : Type*} [DecidableEq V] [Fintype V]
    {T : Finset D} {p : D → V} {w : D → ℝ} {a : ℝ} {R : Finset (V × V)}

def Clear (R : Finset (V × V)) (Z : Finset V) (x : V) (U : Set V) :=
  x ∉ Z ∧ ∀ v ∈ U, x ∉ insert v (row R v)

noncomputable def good (T : Finset D) (p : D → V) (r : D → Set V)
    (R : Finset (V × V)) (Z : Finset V) :=
  {i ∈ T | Clear R Z (p i) (r i)}

lemma loss (R : Finset (V × V)) (Z : Finset V) (p : D → V)
    (r : D → Set V) (w : D → ℝ) (hw : ∀ i, 0 ≤ w i) (T : Finset D)
    (m : V → D → ℝ) (hm : ∀ v i, 0 ≤ m v i)
    (he : ∀ v i, v ∈ r i → m v i = w i) :
    ∑ i ∈ T, w i ≤ (∑ i ∈ good T p r R Z, w i) + (∑ i ∈ T with p i ∈ Z, w i) +
      ∑ v, ∑ i ∈ T with p i ∈ insert v (row R v), m v i := by
  unfold good
  simp only [sum_filter]
  conv_rhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have hn (v : V) : 0 ≤ if p i ∈ insert v (row R v) then m v i else 0 := by
    split
    · exact hm _ _
    · exact le_rfl
  have hp := sum_nonneg (s := univ) (fun v _ ↦ hn v)
  have hc : 0 ≤ if Clear R Z (p i) (r i) then w i else 0 := by
    split
    · exact hw _
    · exact le_rfl
  by_cases hz : p i ∈ Z
  · rw [ite_eq_left hz]
    exact (le_add_of_nonneg_left hc).trans (le_add_of_nonneg_right hp)
  rw [ite_eq_right hz,add_zero]
  by_cases ha : Clear R Z (p i) (r i)
  · rw [ite_eq_left ha]
    exact le_add_of_nonneg_right hp
  have hb : ¬ ∀ v ∈ r i, p i ∉ insert v (row R v) := fun h ↦ ha ⟨hz,h⟩
  push Not at hb
  obtain ⟨v,hv,ht⟩ := hb
  apply le_add_of_nonneg_of_le hc
  have hh := single_le_sum (s := univ) (fun v _ ↦ hn v) (mem_univ v)
  rwa [ite_eq_left ht,he v i hv] at hh

omit [Fintype V] in
lemma charged_near (hh : Bound R Prod.snd 2)
    (h : ∀ v, ∑ i ∈ T with p i = v, w i ≤ a) (ha : 0 ≤ a) (v : V) :
    ∑ i ∈ T with p i ∈ insert v (row R v), w i ≤ 3*a := by
  apply (charge h _).trans
  apply mul_le_mul_of_nonneg_right _ ha
  have hc : (insert v (row R v)).card ≤ 3 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right (row_card hh v) 1)
  exact_mod_cast hc

namespace Level

variable {E W P : Type*} [DecidableEq E] [DecidableEq W] [Fintype P]
  {L : Level V W} {J : Finset E} {f g : E → V} {block : V → P}
  {t b d M : ℕ} {α ρ τ : ℝ} {Z : Finset V}

omit [DecidableEq V] [Fintype V] [DecidableEq E] [DecidableEq W] in
lemma marked_nonneg (L : Level V W) (f : E → V) (ha : 0 ≤ α) (U : Set V) (a : E × W) :
    0 ≤ L.marked f α U a := by
  unfold marked
  split
  · exact mul_nonneg ha (L.nonneg _)
  · exact le_rfl

lemma pivot_loss (h : Distribution L block τ t d J f g) (hs : Local J f g b M)
    (hr : Rates t b d α ρ τ) (hh : Bound R Prod.snd 2)
    (v : V) (hx : (1+t)*(active (L.including {v})).card ≤ M) :
    ∑ i ∈ L.tickets J f with g i.1 ∈ insert v (row R v), L.marked f α {v} i ≤
      3 * (ρ * size (L.including {v})) := by
  refine charged_near (p := fun i : E × W ↦ g i.1) hh ?_ (mul_nonneg hr.pos (size_nonneg _)) v
  intro x
  rw [L.pivot_marked]
  apply (entry_le_size _ x).trans
  apply size_le (mul_nonneg hr.pos (size_nonneg _))
  rw [mul_pow,size_sq]
  have hc := hs.contract h.out h.incoming hr hx
  linarith only [hc,energy_nonneg (give J f g α (L.including {v}))]

theorem growth (h : Distribution L block τ t d J f g) (hs : Local J f g b M)
    (hi : L.Invariant block ρ) (hr : Rates t b d α ρ τ) (hh : Bound R Prod.snd 2)
    (hz : Z.card ≤ 2*L.total)
    (hx : ∀ v, (1+t)*(active (L.including {v})).card ≤ M) :
    2 * L.total ≤ ∑ i ∈ good (L.tickets J f) (fun i ↦ g i.1) (L.record f) R Z, L.price α i := by
  let T := L.tickets J f
  let p := fun i : E × W ↦ g i.1
  have hc (v : V) : ∑ i ∈ T with p i = v, L.price α i ≤ 1/2 :=
    (L.pivot_mass J f g α v).trans_le (send_cap h.incoming hr hi.cap v (h.unique v))
  have hz' := charge hc Z
  have hm := sum_le_sum (s := univ) (fun v _ ↦ pivot_loss h hs hr hh v (hx v))
  rw [← mul_sum,← mul_sum] at hm
  have hl := loss R Z p (L.record f) (L.price α) (fun i ↦ mul_nonneg hr.scale (L.nonneg _))
    (L.tickets J f) (fun v ↦ L.marked f α {v}) (fun v ↦ L.marked_nonneg f hr.scale {v})
    (fun v i hv ↦ ite_eq_left ⟨v,hv,rfl⟩)
  rw [L.total_price] at hl
  have h₁ := mul_le_mul_of_nonneg_left hi.including_points hr.pos
  have h₂ := mul_le_mul_of_nonneg_right hr.small L.total_nonneg
  dsimp only [T,p] at hz' hl
  linarith only [h.offered hi hr,hl,hm,hz',hz,h₁,h₂,L.total_nonneg]

end Level
end Chvatal.Rotations
