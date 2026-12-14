import Chvatal.Cells.Links

/-!
# Growth of balls in the multigraph of links

Closed balls use the distance in the multigraph before subdivision.
For the lower bound we count just the edges owned by the smaller ball.
These d edges per mark are all distinct, so the estimate even saves the
factor of two from counting incidences at both ends.
-/

noncomputable section

namespace Chvatal.Cells.Links

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {R Z : Set V} {d s : ℕ}
    (L : Links G R Z d)

def star (x : R) : Finset R :=
  insert x ((L.incident x).image fun j => if j.1 = x then L.head j else j.1)

theorem mem_star {x y : R} :
    y ∈ L.star x ↔ y = x ∨ ∃ j, (j.1 = x ∧ L.head j = y) ∨ (L.head j = x ∧ j.1 = y) := by
  rw [star, mem_insert, mem_image]
  refine or_congr Iff.rfl ?_
  constructor
  · rintro ⟨j, hj, hj'⟩
    refine ⟨j, ?_⟩
    split at hj'
    · exact Or.inl ⟨by assumption, hj'⟩
    · exact Or.inr ⟨(mem_filter.mp hj).2.resolve_left (by assumption), hj'⟩
  · rintro ⟨j, hj⟩
    refine ⟨j, ?_, ?_⟩
    · exact mem_filter.mpr ⟨mem_univ _, hj.imp And.left And.left⟩
    · split
      · rcases hj with h | h
        · exact h.2
        · exact (L.distinct j (h.1.trans (by symm; assumption))).elim
      · rename_i hn
        exact (hj.resolve_left (fun h => hn h.1)).2

theorem star_symm {x y : R} (h : y ∈ L.star x) : x ∈ L.star y := by
  rw [mem_star] at h ⊢
  rcases h with rfl | ⟨j, h | h⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨j, Or.inr h.symm⟩
  · exact Or.inr ⟨j, Or.inl h.symm⟩

def ball (x : R) : ℕ → Finset R
  | 0 => {x}
  | n + 1 => (ball x n).biUnion L.star

theorem mem_ball {x y : R} {n : ℕ} :
    y ∈ L.ball x (n + 1) ↔ ∃ z ∈ L.ball x n, y ∈ L.star z := by
  rw [ball, mem_biUnion]

theorem ball_step {x y : R} {n : ℕ} (h : y ∈ L.ball x n) : y ∈ L.ball x (n + 1) :=
  L.mem_ball.mpr ⟨y, h, L.mem_star.mpr (Or.inl rfl)⟩

theorem ball_mono (x : R) {i j : ℕ} (h : i ≤ j) : L.ball x i ⊆ L.ball x j := by
  induction j, h using Nat.le_induction with
  | base => exact Subset.rfl
  | succ _ _ ih => exact fun _ hy => L.ball_step (ih hy)

theorem ball_self (x : R) (n : ℕ) : x ∈ L.ball x n :=
  L.ball_mono x (Nat.zero_le n) (by simp [ball])

theorem triangle {x y z : R} {m n : ℕ}
    (h : y ∈ L.ball x m) (h' : z ∈ L.ball y n) : z ∈ L.ball x (m + n) := by
  induction n generalizing z with
  | zero =>
    have : z = y := by simpa [ball] using h'
    exact this.symm ▸ h
  | succ n ih =>
    obtain ⟨w, hw, hw'⟩ := L.mem_ball.mp h'
    exact L.mem_ball.mpr ⟨w, ih hw, hw'⟩

theorem symm {x y : R} {n : ℕ} (h : y ∈ L.ball x n) : x ∈ L.ball y n := by
  induction n generalizing y with
  | zero => simpa [ball, eq_comm] using h
  | succ n ih =>
    obtain ⟨z, hz, hz'⟩ := L.mem_ball.mp h
    have hz₁ : z ∈ L.ball y 1 :=
      L.mem_ball.mpr ⟨y, L.ball_self y 0, L.star_symm hz'⟩
    rw [add_comm]
    exact L.triangle hz₁ (ih hz)

theorem ball_upper (hdeg : ∀ v, (L.incident v).card ≤ D₀ d) (x : R) (n : ℕ) :
    (L.ball x n).card ≤ (D₀ d + 1) ^ n := by
  induction n with
  | zero => simp [ball]
  | succ n ih =>
    rw [ball, pow_succ]
    refine card_biUnion_le.trans ?_
    have hstar (y : R) : (L.star y).card ≤ D₀ d + 1 := by
      exact (card_insert_le _ _).trans (Nat.add_le_add_right
        (card_image_le.trans (hdeg y)) 1)
    refine (sum_le_card_nsmul _ _ _ (fun y _ => hstar y)).trans ?_
    exact Nat.mul_le_mul_right _ ih

theorem owned_inside (x : R) (n : ℕ) :
    (L.ball x n).card * d ≤ (L.internal (L.ball x (n + 1))).card := by
  have hsub : L.ball x n ×ˢ (univ : Finset (Fin d)) ⊆ L.internal (L.ball x (n + 1)) := by
    intro j hj
    have hu := (mem_product.mp hj).1
    exact mem_filter.mpr ⟨mem_univ _, L.ball_step hu,
      L.mem_ball.mpr ⟨j.1, hu, L.mem_star.mpr (Or.inr ⟨j, Or.inl ⟨rfl, rfl⟩⟩)⟩⟩
  simpa using card_le_card hsub

theorem ball_lower {M : ℕ} (hd : 0 < d)
    (hs : ∀ X : Finset R, X.card ≤ M →
      ((L.internal X).card : ℝ) ≤ (d : ℝ) ^ (0.00001 : ℝ) * X.card)
    (x : R) (n : ℕ) (hn : (L.ball x n).card ≤ M) :
    ((d : ℝ) ^ (0.99999 : ℝ)) ^ n ≤ ((L.ball x n).card : ℝ) := by
  have hp : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  induction n with
  | zero => simp [ball]
  | succ n ih =>
    have h := ih ((card_le_card (L.ball_mono x (Nat.le_succ n))).trans hn)
    refine le_of_mul_le_mul_left ?_ (Real.rpow_pos_of_pos hp (0.00001 : ℝ))
    rw [pow_succ, mul_left_comm, ← Real.rpow_add hp,
      show (0.00001 : ℝ) + 0.99999 = 1 by norm_num, Real.rpow_one]
    refine (mul_le_mul_of_nonneg_right h hp.le).trans (le_trans ?_ (hs _ hn))
    exact_mod_cast L.owned_inside x n

/-- Ball size estimates throughout the center selection range. Here ell
is log base d of s to the fifth power. -/
theorem growth (hd : 1 ≤ d) (hD : (D₀ d : ℝ) + 1 ≤ (d : ℝ) ^ (1.00001 : ℝ))
    (hdeg : ∀ v, (L.incident v).card ≤ D₀ d)
    (hs : ∀ X : Finset R, X.card ≤ s ^ 10 →
      ((L.internal X).card : ℝ) ≤ (d : ℝ) ^ (0.00001 : ℝ) * X.card)
    (x : R) (n : ℕ) {ell : ℝ} (hell : (d : ℝ) ^ ell = (s : ℝ) ^ 5)
    (hn : (n : ℝ) ≤ 1.002 * ell) :
    (d : ℝ) ^ (0.99997 * n : ℝ) ≤ ((L.ball x n).card : ℝ) ∧
      ((L.ball x n).card : ℝ) ≤ (d : ℝ) ^ (1.00001 * n : ℝ) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hp := Nat.cast_nonneg (α := ℝ) d
  have hhi : ((L.ball x n).card : ℝ) ≤ (d : ℝ) ^ (1.00001 * n : ℝ) := by
    rw [Real.rpow_mul_natCast hp]
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hD n)
    exact_mod_cast L.ball_upper hdeg x n
  have hsize : (L.ball x n).card ≤ s ^ 10 := by
    have hh := hhi.trans (Real.rpow_le_rpow_of_exponent_le hd'
      (show 1.00001 * (n : ℝ) ≤ ell * (2 : ℕ) by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]))
    rw [Real.rpow_mul_natCast hp, hell, ← pow_mul] at hh
    exact_mod_cast hh
  refine ⟨le_trans ?_ (L.ball_lower hd hs x n hsize), hhi⟩
  rw [← Real.rpow_mul_natCast hp]
  exact Real.rpow_le_rpow_of_exponent_le hd'
    (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _))

end Chvatal.Cells.Links
