import Chvatal.LocalHall.Network

/-!
# Choosing every ordinary name's sequence at once

The positions are inputs from a linear forest obeying the quota bound
on balls. The choices use only those positions and the reserved triples.
Every result of taking either branch at each pivot is allowed.
-/

noncomputable section

namespace Chvatal.LocalHall

open Cells Finset SimpleGraph Filter
open scoped Classical

variable {V N : Type*} {F : SimpleGraph V} {B C : Set V} {β : ℝ} {f t u M : ℕ}

theorem enough_sequences (ht : 32 ≤ t) (ht' : 2 ≤ (t : ℝ) ^ (0.01 : ℝ))
    (hu : 1 ≤ u) (hell : 1000 ≤ ell t u) :
    32 * (2 ^ rotationDepth t u * ⌊(u : ℝ) ^ (0.001 : ℝ)⌋₊) ≤
      pivotCount t ^ rotationDepth t u := by
  let R := rotationDepth t u
  have ht₁ : 1 < t := by omega
  have ht₂ : 1 ≤ (t : ℝ) := by exact_mod_cast ht₁.le
  have hp := zero_lt_one.trans_le ht₂
  have hb : 2 * (t : ℝ) ^ (0.09 : ℝ) ≤ pivotCount t := by
    refine (mul_le_mul_of_nonneg_right ht' (by positivity)).trans ?_
    rw [← Real.rpow_add hp, show (0.01 : ℝ) + 0.09 = 0.1 by norm_num]
    exact Nat.le_ceil _
  have hr : 0.03 * ell t u < (R : ℝ) + 1 := Nat.lt_floor_add_one _
  have hh : 32 * (u : ℝ) ^ (0.001 : ℝ) ≤ ((t : ℝ) ^ (0.09 : ℝ)) ^ R := by
    refine (mul_le_mul_of_nonneg_right (show (32 : ℝ) ≤ t by exact_mod_cast ht)
      (by positivity)).trans ?_
    rw [← Real.rpow_mul_natCast hp.le, ← ell_power ht₁ hu, ← Real.rpow_mul hp.le]
    conv_lhs => lhs; rw [← Real.rpow_one (t : ℝ)]
    rw [← Real.rpow_add hp]
    exact Real.rpow_le_rpow_of_exponent_le ht₂ (by linarith)
  have hc : (32 : ℝ) * ((2 : ℝ) ^ R * ⌊(u : ℝ) ^ (0.001 : ℝ)⌋₊) ≤ (pivotCount t : ℝ) ^ R := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hb R)
    rw [mul_pow, mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
      (Nat.floor_le (by positivity)) (by norm_num : (0 : ℝ) ≤ 32)).trans hh) (by positivity)
  exact_mod_cast hc

namespace Triples.Network

variable [Fintype V] {T : Triples F B C β f} (H : T.Network t M)

def tests (u : ℕ) (v : V) := H.step.ball v (pivotRadius t u + 2 * rotationDepth t u)

omit [Fintype V] in
theorem volume (ht : PivotScale t) (hu : 1 ≤ u) (hell : 1000 ≤ ell t u) (v : V) :
    (H.tests u v).card ≤ u :=
  Nat.cast_le.mp ((H.step.volume (by positivity) (fun x => (H.degree x).trans ht.step)
    v _).trans (pivot_volume ht hu hell))

theorem incidence (ht : PivotScale t) (hu : 1 ≤ u) (hell : 1000 ≤ ell t u) (v : V) :
    {x | v ∈ H.tests u x}.ncard ≤ u := by
  have hsub : {x | v ∈ H.tests u x} ⊆ (↑(H.tests u v) : Set V) :=
    fun _ hx => H.step.symmetric hx
  exact (Set.ncard_le_ncard hsub).trans ((Set.ncard_coe_finset _).le.trans (H.volume ht hu hell v))

variable [Fintype N]

theorem plan (ht : PivotScale t) (ht₁ : 32 ≤ t) (ht₂ : 2 ≤ (t : ℝ) ^ (0.01 : ℝ))
    (hu : 2 ≤ u) (hell : 1000 ≤ ell t u) (hM : u ≤ M)
    (x : N → V) (hout : ∀ n, x n ∉ T.centers) (hx : ∀ v, {n | x n = v}.ncard ≤ 2)
    (hn : ∀ v, ({n | x n ∈ H.tests u v}.ncard : ℝ) ≤ (u : ℝ) ^ (0.55 : ℝ))
    (rel : C → C → Prop) (hs : ∀ v w, rel v w → rel w v)
    (hrel : ∀ v, ({w | rel v w}.ncard : ℝ) ≤ (u : ℝ) ^ (0.001 : ℝ)) :
    ∃ (A : Branches T H.step (T.parents H.step x (rotationDepth t u)) x
        (pivotCount t) (rotationDepth t u)) (hR : 0 < rotationDepth t u)
      (j : N → Branches.Seq (pivotCount t) (rotationDepth t u)),
      ∀ n m, n ≠ m → ∀ b c, ¬ rel (A.site hR ((n,j n),b)) (A.site hR ((m,j m),c)) := by
  have hlist (v : V) : (t : ℝ) ≤ ({e : Thinning.Trial V Unit t | e.1 = v}.ncard : ℝ) := by
    let j (i : Fin t) : Thinning.Trial V Unit t := (v, (), i)
    have hi : Function.Injective j :=
      fun _ _ he => (Prod.mk.inj (Prod.mk.inj he).2).2
    have hh : Set.range j ⊆ {e : Thinning.Trial V Unit t | e.1 = v} := by
      rintro _ ⟨i, rfl⟩
      rfl
    have hc := Set.ncard_le_ncard hh
    rw [Set.ncard_range_of_injective hi, Nat.card_fin] at hc
    exact Nat.cast_le.mpr hc
  obtain ⟨A⟩ := T.branches Prod.fst H.target H.step x ht hu hell hM H.degree H.arcs
    H.sparse hlist H.centered H.adjacent H.triple hout hx hn
  have hp : 0 < pivotCount t := Nat.ceil_pos.mpr (by positivity)
  have hR : 0 < rotationDepth t u := Nat.le_floor (by push_cast; linarith)
  refine ⟨A, hR, ?_⟩
  exact A.choose hp hR rel hs (fun v => Nat.le_floor (hrel v))
    (enough_sequences ht₁ ht₂ (by omega) hell)

end Triples.Network

end Chvatal.LocalHall
