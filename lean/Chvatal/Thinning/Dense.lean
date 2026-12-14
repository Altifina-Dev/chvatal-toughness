import Chvatal.Thinning.Frame

/-!
# Counting dense witnesses through a prescribed root

Scale each edge weight by the reciprocal of the degree bound. Under the
resulting product weights, two different rooted spanning witnesses specify
disjoint events if we require no further edge incident to their vertices.
This bounds the total weight of the spanning witnesses without any count of
tree shapes. The remaining edges are paid for by the small internal weight.
-/

noncomputable section

namespace Chvatal.Thinning

open Finset
open scoped Classical

variable {E V A B : Type*}

theorem sum_covered {s : Finset A} {t : Finset B} (C : B → Finset A)
    {w : A → ℝ} (hw : ∀ a, 0 ≤ w a)
    (h : ∀ a ∈ s, ∃ b ∈ t, a ∈ C b) :
    ∑ a ∈ s, w a ≤ ∑ b ∈ t, ∑ a ∈ C b, w a := by
  let f := fun a b => if a ∈ C b then w a else 0
  calc
    _ ≤ ∑ a ∈ s, ∑ b ∈ t, f a b := by
      refine sum_le_sum ?_
      intro a ha
      obtain ⟨b, hb, hab⟩ := h a ha
      have hn (i : B) : 0 ≤ f a i := by
        unfold f
        split
        · exact hw a
        · exact le_rfl
      have := single_le_sum (f := f a) (fun i _ => hn i) hb
      exact le_trans (show w a ≤ f a b by simp [f, hab]) this
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum ?_
      intro b _
      unfold f
      rw [← sum_filter]
      exact sum_le_sum_of_subset_of_nonneg (fun _ ha => (mem_filter.mp ha).2) (fun a _ _ => hw a)

/-- The factor used to charge each extra edge in a dense specification. -/
def price (D : ℝ) : ℝ := 8 * D * Real.exp 3

theorem price_ge_one {D : ℝ} (hd : 1 ≤ D) : 1 ≤ price D := by
  have he : 1 ≤ Real.exp 3 := Real.one_le_exp_iff.mpr (by norm_num)
  exact one_le_mul_of_one_le_of_one_le (by linarith) he

private theorem combine {D S Z W Q B : ℝ} {n : ℕ} (hn : 0 < n) (hd : 1 ≤ D)
    (hs : 0 ≤ S) (hz : 0 < Z)
    (h1 : price D ^ n * S ≤ Real.exp n * Q)
    (h2 : Q ≤ D ^ n * W)
    (h3 : W * Z ≤ Real.exp (2 * n) * B) :
    8 * (S * Z) ≤ B := by
  let C := Real.exp (3 * n) * D ^ n
  have hc : 0 < C := by
    have := lt_of_lt_of_le zero_lt_one hd
    unfold C
    positivity
  have hp : C * 8 ≤ price D ^ n := by
    have h8 : (8 : ℝ) ≤ (8 : ℝ) ^ n := by
      simpa using (pow_le_pow_right₀ (show (1 : ℝ) ≤ 8 by norm_num) hn)
    have hpow : price D ^ n = C * 8 ^ n := by
      unfold C price
      rw [mul_comm (3 : ℝ), Real.exp_nat_mul, mul_pow, mul_pow]
      ring
    rw [hpow]
    exact mul_le_mul_of_nonneg_left h8 hc.le
  apply le_of_mul_le_mul_left _ hc
  calc
    _ = (C * 8 * S) * Z := by ring
    _ ≤ (Real.exp n * Q) * Z :=
      mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hp hs).trans h1) hz.le
    _ ≤ (Real.exp n * (D ^ n * W)) * Z :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le) hz.le
    _ = (Real.exp n * D ^ n) * (W * Z) := by ring
    _ ≤ (Real.exp n * D ^ n) * (Real.exp (2 * n) * B) :=
      mul_le_mul_of_nonneg_left h3 (mul_nonneg (Real.exp_pos _).le
        (pow_nonneg (le_trans zero_le_one hd) _))
    _ = C * B := by
      unfold C
      rw [show (3 : ℝ) * n = n + 2 * (n : ℝ) by ring, Real.exp_add]
      ring

namespace Frame

variable [Fintype E] [DecidableEq E] [DecidableEq V] (F : Frame E V)
    {w : E → ℝ} {M : ℕ} {D : ℝ}

omit [DecidableEq E] in
theorem weight_touches (hw : ∀ e, 0 ≤ w e)
    (hi : ∀ v, ∑ e ∈ F.incident v, w e ≤ 2 * D) (X : Finset V) :
    ∑ e ∈ F.touches X, w e ≤ X.card * (2 * D) := by
  refine (sum_covered F.incident hw (t := X) ?_).trans ?_
  · intro e he
    rcases F.mem_touches.mp he with h | h
    · exact ⟨_, h, F.mem_incident.mpr (Or.inl rfl)⟩
    · exact ⟨_, h, F.mem_incident.mpr (Or.inr rfl)⟩
  · simpa [nsmul_eq_mul] using
      X.sum_le_card_nsmul (fun v => ∑ e ∈ F.incident v, w e) (2 * D) (fun v _ => hi v)

/-- All dense extensions of one spanning witness. -/
def extensions (X : Finset V) (T : Finset E) : Finset (Finset E) :=
  (F.inside X).powerset.filter fun W => T ⊆ W ∧ 2 * X.card < W.card

private theorem extras {r : V} {X : Finset V} {T : Finset E} (h : F.Spans r X T)
    (hw : ∀ e, 0 ≤ w e) (hd : 1 ≤ D)
    (hsmall : price D * ∑ e ∈ F.inside X, w e ≤ X.card) :
    price D ^ X.card * ∑ W ∈ F.extensions X T, wt w W ≤ Real.exp X.card * wt w T := by
  let s := F.extensions X T
  have ht (W) (hW : W ∈ s) : T ⊆ W := (mem_filter.mp hW).2.1
  have hsub (W) (hW : W ∈ s) : W \ T ⊆ F.inside X :=
    sdiff_subset.trans (mem_powerset.mp (mem_filter.mp hW).1)
  have hinj : Set.InjOn (fun W => W \ T) s := by
    intro W hW U hU hwu
    exact (sdiff_union_of_subset (ht W hW)).symm.trans
      ((congrArg (fun S => S ∪ T) hwu).trans (sdiff_union_of_subset (ht U hU)))
  have hp := price_ge_one hd
  have hsize (W) (hW : W ∈ s) : price D ^ X.card ≤ price D ^ (W \ T).card := by
    have := (mem_filter.mp hW).2.2
    have := card_sdiff_add_card_eq_card (ht W hW)
    have := h.small
    exact pow_le_pow_right₀ hp (by omega)
  have hsc := scaled_sum_le hw _ s _ hsub hinj (zero_le_one.trans hp) hsize
  have hsum : ∑ W ∈ F.extensions X T, wt w W = (∑ W ∈ s, wt w (W \ T)) * wt w T := by
    rw [sum_mul]
    exact sum_congr rfl fun W hW => (prod_sdiff (ht W hW)).symm
  rw [hsum, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hsc.trans (Real.exp_le_exp.mpr hsmall)) (wt_nonneg hw _)

private theorem ext_bound {r : V} {X : Finset V} {T : Finset E} (h : F.Spans r X T)
    (hw : ∀ e, 0 ≤ w e) (hd : 1 ≤ D)
    (hi : ∀ v, ∑ e ∈ F.incident v, w e ≤ 2 * D)
    (hsmall : price D * ∑ e ∈ F.inside X, w e ≤ X.card) :
    8 * ((∑ W ∈ F.extensions X T, wt w W) * part (fun e => w e / D) univ) ≤
      ∑ W ∈ block (F.touches X) T, wt (fun e => w e / D) W := by
  let v := fun e => w e / D
  have hp := lt_of_lt_of_le zero_lt_one hd
  have hv : ∀ e, 0 ≤ v e := fun e => div_nonneg (hw e) hp.le
  have hsum : ∑ e ∈ F.touches X, v e ≤ 2 * X.card := by
    unfold v
    simp only [div_eq_mul_inv, ← sum_mul]
    rw [← div_eq_mul_inv, div_le_iff₀ hp]
    exact (F.weight_touches hw hi X).trans_eq (by ring)
  have he : wt w T ≤ D ^ X.card * wt v T := by
    have hr : w = fun e => D * v e := by
      funext e
      unfold v
      field_simp
    calc
      _ = wt (fun e => D * v e) T := congrArg (fun z => wt z T) hr
      _ = D ^ T.card * wt v T := wt_scale v D T
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hd h.small.le) (wt_nonneg hv _)
  exact combine (card_pos.mpr ⟨r, h.root⟩) hd (sum_nonneg fun _ _ => wt_nonneg hw _)
    (part_pos hv _) (F.extras h hw hd hsmall) he
    (block_lower hv (h.internal.trans (F.inside_subset_touches X)) hsum)

/-- For a fixed trial, root at its fixed tail. The bound applies to all
dense specifications containing one of the trial's possible edges. -/
theorem dense_weight [Fintype V] (hw : ∀ e, 0 ≤ w e) (hd : 1 ≤ D)
    (hi : ∀ v, ∑ e ∈ F.incident v, w e ≤ 2 * D)
    (hsmall : ∀ X : Finset V, X.card ≤ M → price D * ∑ e ∈ F.inside X, w e ≤ X.card)
    (r : V) (s : Finset (Finset E))
    (hs : ∀ W ∈ s, F.Dense M W ∧ ∃ e ∈ W, F.left e = r) :
    ∑ W ∈ s, wt w W ≤ 1 / 8 := by
  let roots : Finset (Finset V × Finset E) :=
    univ.filter fun p => p.1.card ≤ M ∧ F.Spans r p.1 p.2
  let C := fun p : Finset V × Finset E => F.extensions p.1 p.2
  let B := fun p : Finset V × Finset E => block (F.touches p.1) p.2
  have hroot (p) (hp : p ∈ roots) := (mem_filter.mp hp).2
  have hcover : ∀ W ∈ s, ∃ p ∈ roots, W ∈ C p := by
    intro W hW
    obtain ⟨⟨X, hX, _, hsub, hc, hT⟩, e, he, her⟩ := hs W hW
    have hr : r ∈ X := her ▸ (F.mem_inside.mp (hsub he)).1
    obtain ⟨T, ht, ht'⟩ := hT r hr
    exact ⟨(X, T), mem_filter.mpr ⟨mem_univ _, hX, ht'⟩,
      mem_filter.mpr ⟨mem_powerset.mpr hsub, ht, hc⟩⟩
  have hdis : (↑roots : Set (Finset V × Finset E)).PairwiseDisjoint B := by
    intro a ha b hb hne
    refine disjoint_left.mpr ?_
    intro W hW hW'
    obtain ⟨hx, ht⟩ := F.unique_block (hroot a ha).2 (hroot b hb).2 hW hW'
    exact hne (Prod.ext hx ht)
  let v := fun e => w e / D
  have hv : ∀ e, 0 ≤ v e := fun e => div_nonneg (hw e) (zero_le_one.trans hd)
  have hz := part_pos hv univ
  have hb : ∑ p ∈ roots, ∑ W ∈ B p, wt v W ≤ part v univ := by
    rw [← sum_biUnion hdis, part_eq_sum]
    exact sum_le_sum_of_subset_of_nonneg
      (fun W _ => mem_powerset.mpr (subset_univ W)) (fun W _ _ => wt_nonneg hv _)
  refine (sum_covered C (wt_nonneg hw) hcover).trans ?_
  apply le_of_mul_le_mul_right _ hz
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 8 by norm_num)
  rw [sum_mul, mul_sum]
  refine le_trans ?_ (hb.trans_eq (by ring))
  exact sum_le_sum fun p hp =>
    F.ext_bound (hroot p hp).2 hw hd hi (hsmall _ (hroot p hp).1)

end Frame

end Chvatal.Thinning
