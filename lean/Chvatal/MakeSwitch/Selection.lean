import Chvatal.MakeSwitch.Loads

/-!
# Disjoint choices from a weighted bound

Every choice has a middle part and an extension. Extensions for different
indices are disjoint, even before the choices are made. The bound includes
the two possible intersections between a middle and an extension.

The proof fixes one choice at a time. At each step the weights are the
loads already fixed plus the average loads of the remaining indices.
-/

namespace Chvatal.MakeSwitch

open Finset

variable {V I : Type*} {D : I → Type*}
  {η H δ κ : ℝ} {P E : ∀ i, D i → Set V}

lemma charge_nonneg {A : Type*} (P E : A → Set V) (c : A) : 0 ≤ charge P E c :=
  fun x ↦ add_nonneg (mark_nonneg _ x) (mark_nonneg _ x)

lemma le_charge {A : Type*} {P E : A → Set V} {c : A} {x : V} (hx : x ∈ P c ∪ E c) :
    1 ≤ charge P E c x := by
  change 1 ≤ mark (P c) x + mark (E c) x
  rcases hx with hx | hx
  · rw [mark_of_mem hx]
    exact le_add_of_nonneg_right (mark_nonneg _ x)
  · rw [mark_of_mem hx]
    exact le_add_of_nonneg_left (mark_nonneg _ x)

variable [Fintype V]

lemma Loads.overlap {i j : I} (L : Loads (P i) (E i) η H) (M : Loads (P j) (E j) η H)
    (hd : ∀ c d, Disjoint (E i c) (E j d)) (hδ : 0 ≤ δ) (hm : η * H ≤ δ ^ 2) :
    dot (L.p + L.q) (M.p + M.q) ≤ 9 * η + 6 * δ := by
  have he : dot L.q M.q = 0 := by
    refine sum_eq_zero fun x _ ↦ ?_
    by_cases h : ∃ c, x ∈ E i c
    · obtain ⟨c, hc⟩ := h
      rw [M.support x (fun d ↦ Set.disjoint_left.mp (hd c d) hc), mul_zero]
    · rw [L.support x (not_exists.mp h), zero_mul]
  have hη : 0 ≤ 9 * η := (dot_self_nonneg L.p).trans L.p_sq
  have hp := dot_bound L.p_sq M.p_sq hη (by rw [sq])
  have hs : 0 ≤ 3 * δ := by positivity
  have hm' : 9 * η * H ≤ (3 * δ) ^ 2 := by linarith
  have h₁ := dot_bound L.p_sq M.q_sq hs hm'
  have h₂ := dot_bound M.p_sq L.q_sq hs hm'
  rw [dot_add_left, dot_add_right, dot_add_right, he, dot_comm L.q M.p]
  linarith

private lemma dot_total (U : I → V → ℝ) (s : Finset I) (w p : V → ℝ) :
    dot (w + ∑ j ∈ s, U j) p = dot w p + ∑ j ∈ s, dot p (U j) := by
  classical
  rw [dot_add_left]
  congr 1
  induction s using Finset.induction_on with
  | empty => simp [dot]
  | @insert i s hi ih => rw [sum_insert hi, sum_insert hi, dot_add_left, ih, dot_comm (U i) p]

/-- At each step the remaining budget pays for all potential interactions
between as yet unfixed choices and all collisions with the fixed choices. -/
private theorem round_aux (P E : ∀ i, D i → Set V) (U : I → V → ℝ)
    (hn : ∀ i, 0 ≤ U i) (hκ : 0 ≤ κ) (hov : ∀ i j, i ≠ j → dot (U i) (U j) ≤ κ)
    (pick : ∀ i w, ∃ c, dot w (charge (P i) (E i) c) ≤ dot w (U i))
    (s : Finset I) (w : V → ℝ) (hw : 0 ≤ w)
    (budget : (∑ i ∈ s, dot w (U i)) + (s.card : ℝ) ^ 2 * κ < 1) :
    ∃ c : ∀ i, D i,
      (∀ i ∈ s, ∀ x ∈ P i (c i) ∪ E i (c i), w x < 1) ∧
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (P i (c i) ∪ E i (c i)) (P j (c j) ∪ E j (c j)) := by
  classical
  induction s using Finset.induction_on generalizing w with
  | empty =>
    choose c _ using fun i ↦ pick i 0
    exact ⟨c, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨a, ha⟩ := pick i (w + ∑ j ∈ s, U j)
    let f := charge (P i) (E i) a
    have hf : 0 ≤ f := charge_nonneg _ _ _
    have bound : dot w f + (∑ j ∈ s, dot f (U j)) ≤ dot w (U i) + s.card * κ := by
      rw [dot_total, dot_total] at ha
      refine ha.trans (add_le_add_right ?_ _)
      simpa only [nsmul_eq_mul] using s.sum_le_card_nsmul (fun j ↦ dot (U i) (U j)) κ
        (fun j hj ↦ hov i j (fun e ↦ hi (e ▸ hj)))
    rw [sum_insert hi, card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one] at budget
    have hwf : 0 ≤ w + f := fun x ↦ add_nonneg (hw x) (hf x)
    have hsum : (∑ j ∈ s, dot (w + f) (U j)) =
        (∑ j ∈ s, dot w (U j)) + ∑ j ∈ s, dot f (U j) := by
      simp only [dot_add_left, sum_add_distrib]
    have hstep : dot w f + (∑ j ∈ s, dot (w + f) (U j)) + (s.card : ℝ) ^ 2 * κ < 1 := by
      rw [hsum]
      linarith [show 0 ≤ (s.card : ℝ) * κ by positivity]
    have hfirst : dot w f < 1 := by
      have hsum₀ : 0 ≤ ∑ j ∈ s, dot (w + f) (U j) :=
        sum_nonneg fun j _ ↦ dot_nonneg hwf (hn j)
      linarith [show 0 ≤ (s.card : ℝ) ^ 2 * κ by positivity]
    have hnext : (∑ j ∈ s, dot (w + f) (U j)) + (s.card : ℝ) ^ 2 * κ < 1 :=
      by linarith [dot_nonneg hw hf]
    obtain ⟨c, hc, hd⟩ := ih (w + f) hwf hnext
    have havoid (j) (hj : j ∈ s) :
        Disjoint (P i a ∪ E i a) (P j (c j) ∪ E j (c j)) := by
      refine Set.disjoint_left.mpr fun x hx hy ↦ ?_
      have h1 : 1 ≤ f x := le_charge hx
      exact (not_lt_of_ge (h1.trans (le_add_of_nonneg_left (hw x)))) (hc j hj x hy)
    refine ⟨Function.update c i a, ?_, ?_⟩
    · intro j hj
      rcases mem_insert.mp hj with hji | hj'
      · subst j
        rw [Function.update_self]
        intro x hx
        have hle : w x * f x ≤ dot w f :=
          single_le_sum (f := fun z ↦ w z * f z)
            (fun z _ ↦ mul_nonneg (hw z) (hf z)) (mem_univ x)
        exact lt_of_le_of_lt ((le_mul_of_one_le_right (hw x) (le_charge hx)).trans hle) hfirst
      · rw [Function.update_of_ne (show j ≠ i from fun e ↦ hi (e ▸ hj'))]
        exact fun x hx ↦ lt_of_le_of_lt (le_add_of_nonneg_right (hf x)) (hc j hj' x hx)
    · intro j hj k hk hjk
      rcases mem_insert.mp hj with hji | hj' <;> rcases mem_insert.mp hk with hki | hk'
      · exact (hjk (hji.trans hki.symm)).elim
      · subst j
        rw [Function.update_self, Function.update_of_ne hjk.symm]
        exact havoid k hk'
      · subst k
        rw [Function.update_self, Function.update_of_ne hjk]
        exact (havoid j hj').symm
      · have nj : j ≠ i := fun e ↦ hi (e ▸ hj')
        have nk : k ≠ i := fun e ↦ hi (e ▸ hk')
        rw [Function.update_of_ne nj, Function.update_of_ne nk]
        exact hd j hj' k hk' hjk

/-- A deterministic form of the disjoint path selection in Section 9.1.
The squared weighted path bound is η, and each extension uses at most H
vertices. Extensions in distinct families must always be disjoint. -/
theorem disjoint_choices [Fintype I] (P E : ∀ i, D i → Set V)
    (hη : 0 < η) (hH : 0 ≤ H) (hδ : 0 ≤ δ) (hm : η * H ≤ δ ^ 2)
    (hs : (Fintype.card I : ℝ) ^ 2 * (9 * η + 6 * δ) < 1)
    (light : ∀ i (w : V → ℝ), 0 ≤ w → ∃ c, dot w (mark (P i c)) ^ 2 ≤ η * dot w w)
    (short : ∀ i c, ((E i c).ncard : ℝ) ≤ H)
    (sep : ∀ i j, i ≠ j → ∀ c d, Disjoint (E i c) (E j d)) :
    ∃ c : ∀ i, D i, Pairwise fun i j ↦
      Disjoint (P i (c i) ∪ E i (c i)) (P j (c j) ∪ E j (c j)) := by
  classical
  let L (i) := (exists_loads (P i) (E i) hη hH (light i) (short i)).some
  let U (i) := (L i).p + (L i).q
  have hn (i) : 0 ≤ U i := fun x ↦ add_nonneg ((L i).p_nonneg x) ((L i).q_nonneg x)
  obtain ⟨c, _, hc⟩ := round_aux P E U hn (show 0 ≤ 9 * η + 6 * δ by positivity)
    (fun i j hij ↦ (L i).overlap (L j) (sep i j hij) hδ hm)
    (fun i ↦ (L i).choose) univ 0 le_rfl (by simpa [dot] using hs)
  exact ⟨c, fun i j hij ↦ hc i (mem_univ _) j (mem_univ _) hij⟩

end Chvatal.MakeSwitch
