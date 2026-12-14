import Chvatal.Join.Mixed

/-!
# Disjoint colors with prescribed probabilities

Use one categorical trial per vertex. A test counts a single
color on a list of available vertices. The tests for different
colors need not be independent.
-/

namespace Chvatal.Modules

open Finset Join.Sample LocalLemma
open scoped Classical

noncomputable section

universe u v

variable {V : Type u} {C : Type v} [Fintype C] {p : C → ℝ} {a : ℝ}

structure Probabilities (p : C → ℝ) (a : ℝ) : Prop where
  pos : 0 < a
  lower : ∀ c, a ≤ p c
  total : ∑ c, p c ≤ 1

namespace Probabilities

variable (h : Probabilities p a)

include h in
lemma upper (c : C) : p c ≤ 1 :=
  (single_le_sum (f := p) (fun x _ ↦ h.pos.le.trans (h.lower x)) (mem_univ c)).trans h.total

def trials (V : Type u) (h : Probabilities p a) :
    ProductLaw (fun _ : V ↦ Option C) where
  mass _ := fun
    | none => 1 - ∑ c, p c
    | some c => p c
  nonneg := by
    rintro _ (_ | c)
    · exact sub_nonneg.mpr h.total
    · exact h.pos.le.trans (h.lower c)
  total := by intro _; rw [Fintype.sum_option]; simp

variable [DecidableEq C] [DecidableEq V] [Fintype V]

def color (c : C) (S : Finset V) (w : V → Option C) :=
  S.filter (fun x ↦ w x = some c)

def score (c : C) (S : Finset V) (x : V) (y : Option C) : ℝ :=
  if x ∈ S ∧ y = some c then 1 else 0

lemma mean (c : C) (S : Finset V) : (h.trials V).mean (score c S) = p c * S.card := by
  have he (x : V) : (∑ y, (h.trials V).mass x y * score c S x y) =
      if x ∈ S then p c else 0 := by
    by_cases hx : x ∈ S <;> simp [score, hx, trials]
  unfold ProductLaw.mean
  rw [sum_congr rfl (fun x _ ↦ he x), ← sum_filter]
  simp [mul_comm, nsmul_eq_mul]

omit [Fintype C] in
lemma score_sum (c : C) (S : Finset V) (w : V → Option C) :
    (∑ x, score c S x (w x)) = ((color c S w).card : ℝ) := by
  have he : univ.filter (fun x ↦ x ∈ S ∧ w x = some c) = color c S w := by
    ext x; simp [color]
  unfold score
  rw [← sum_filter, he]
  simp

def bad (p : C → ℝ) (c : C) (S : Finset V) (b : Bool) : Set (V → Option C) :=
  if b then {w | 2 * p c * S.card < ((color c S w).card : ℝ)}
  else {w | ((color c S w).card : ℝ) < p c * S.card / 2}

omit [Fintype V] [Fintype C] [DecidableEq V] in
lemma dependency (c : C) (S : Finset V) (b : Bool) : Depends (bad p c S b) S := by
  intro u v he
  have hh : color c S u = color c S v := filter_congr (fun _ hx ↦ by rw [he _ hx])
  cases b <;> simp [bad, hh]

def speed (a : ℝ) := a / 100

lemma tail (c : C) (S : Finset V) (m : ℕ) (hm : m ≤ 2 * S.card) (b : Bool) :
    (h.trials V).law.prob (bad p c S b) ≤ Real.exp (-2 * speed a * m) := by
  have ha := h.pos
  have hl := h.lower c
  have hm' : (m : ℝ) ≤ 2 * S.card := by exact_mod_cast hm
  have hmass := mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg S.card)
  have hc := mul_le_mul_of_nonneg_left hm' ha.le
  have hs := mul_nonneg ha.le (Nat.cast_nonneg (α := ℝ) S.card)
  cases b
  · have hh := (h.trials V).lower_half (score c S)
      (fun _ _ ↦ by unfold score; split <;> norm_num)
      (fun _ _ ↦ by unfold score; split <;> norm_num)
    rw [mean] at hh
    refine le_trans ((h.trials V).law.mono ?_) (hh.trans (Real.exp_le_exp.mpr ?_))
    · intro u hu
      change (∑ x, score c S x (u x)) ≤ _
      rw [score_sum]
      exact le_of_lt hu
    · unfold speed
      linarith only [hmass, hc, hs]
  · have he : Real.exp (1 / 3) ≤ 3 / 2 := by
      have hh := Real.add_one_le_exp (-(1 / 3))
      rw [Real.exp_neg] at hh
      have hh' : (2 : ℝ) / 3 ≤ (Real.exp (1 / 3))⁻¹ := by linarith
      rw [← one_div, le_div_iff₀ (Real.exp_pos (1 / 3))] at hh'
      linarith
    refine ((h.trials V).tilted_bound (score c S)
      (fun _ _ ↦ by unfold score; split <;> norm_num)
      (fun _ _ ↦ by unfold score; split <;> norm_num)
      (1 / 3) (2 * p c * S.card / 3) _ ?_).trans (Real.exp_le_exp.mpr ?_)
    · intro u hu
      rw [score_sum]
      change 2 * p c * S.card < ((color c S u).card : ℝ) at hu
      linarith
    · rw [mean]
      unfold speed
      linarith only [hmass, hc, hs, mul_le_mul_of_nonneg_right he (hs.trans hmass)]

variable {I : Type u} [Fintype I] {S : I → Finset V} {n : I → ℕ}

def Colored (p : C → ℝ) (S : I → Finset V) (W : C → Finset V) : Prop :=
  Pairwise (fun i j ↦ Disjoint (W i) (W j)) ∧ ∀ i c,
    p c * (S i).card / 2 ≤ (((S i) ∩ W c).card : ℝ) ∧
      (((S i) ∩ W c).card : ℝ) ≤ 2 * p c * (S i).card

structure Palette (a : ℝ) (p : C → ℝ) (ℓ : ℕ) : Prop where
  pos : 1 ≤ ℓ
  bulk : ∀ n : ℕ, ℓ ≤ n → 4 * (n : ℝ)^4 ≤ Real.exp (rate a * n / 2)
  lists : ∀ T j : ℕ, ℓ ≤ T → 0 < j →
    2 * (100 * (T : ℝ) * (10^16 * (T : ℝ)^2)^(2*j-1)) ≤
      Real.exp (rate a * (T * j : ℕ) / 2)
  choose : ∀ {V I : Type u} [Fintype V] [DecidableEq V] [Fintype I]
    (S : I → Finset V) (n : I → ℕ), (∀ i, ℓ ≤ n i) →
    (∀ i, (S i).card ≤ 2 * n i) → (∀ i, n i ≤ 2 * (S i).card) →
    (∀ x r, ((tests S n x r).card : ℝ) ≤ Real.exp (rate a * r / 2)) →
    ∃ W : C → Finset V, Colored p S W

include h in
theorem palette (ha : a ≤ 1) : ∃ ℓ : ℕ, Palette.{u,v} a p ℓ := by
  obtain ⟨k, hk, hbulk, hlist⟩ := incidence_threshold h.pos
  have hp := rate_pos h.pos
  have hp' : 0 < speed a := div_pos h.pos (by norm_num)
  obtain ⟨l, hl⟩ := sampling.{max u v,u,v} hp'
  obtain ⟨d, hd⟩ := exists_nat_gt (2 * (Fintype.card C : ℝ) / rate a)
  let m₀ := max k (max l d)
  have hk' : k ≤ m₀ := le_max_left _ _
  have hl' : l ≤ m₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hd' : d ≤ m₀ := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨m₀, hk.trans hk', fun n hn ↦ hbulk _ (hk'.trans hn),
    fun T j hT ↦ hlist T j (hk'.trans hT), ?_⟩
  intro V I _ _ _ S n hn hs hmass hfreq
  let S' := fun z : I × C × Bool ↦ S z.1
  let n' := fun z : I × C × Bool ↦ n z.1
  have he (x : V) (r : ℕ) : tests S' n' x r = tests S n x r ×ˢ univ := by
    ext z; simp [tests, testsAt, S', n']
  have hf (x : V) (r : ℕ) : ((tests S' n' x r).card : ℝ) ≤ Real.exp (speed a * r / 2) := by
    rw [he, card_product, card_univ, Fintype.card_prod, Fintype.card_bool]
    by_cases hr : m₀ ≤ r
    · have h₀ : (Fintype.card C : ℝ) * 2 ≤ Real.exp (rate a * r) := by
        have h₁ := (div_le_iff₀ hp).mp (hd.le.trans (Nat.cast_le.mpr (hd'.trans hr)))
        linarith [Real.add_one_le_exp (rate a * r)]
      push_cast
      apply le_trans (mul_le_mul (hfreq x r) h₀ (by positivity) (Real.exp_pos _).le)
      rw [← Real.exp_add, Real.exp_le_exp]
      have h₂ : 3 * rate a ≤ speed a := by
        unfold rate speed
        nlinarith [h.pos]
      linarith [mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg r)]
    · have he' : tests S n x r = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro i hi
        exact hr ((hn i).trans_eq (mem_filter.mp hi).2)
      rw [he', card_empty, zero_mul, Nat.cast_zero]
      exact (Real.exp_pos _).le
  obtain ⟨_, w, hw⟩ := hl (h.trials V) (fun z : I × C × Bool ↦ bad p z.2.1 (S z.1) z.2.2)
    S' n' (fun _ ↦ dependency _ _ _) (fun z ↦ hl'.trans (hn z.1)) (fun z ↦ hs z.1)
    (fun z ↦ h.tail _ _ _ (hmass z.1) _) hf
  refine ⟨fun c ↦ color c univ w, ?_, ?_⟩
  · intro i j hij
    exact disjoint_left.mpr fun _ hi hj ↦ hij (Option.some.inj
      ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2))
  · intro i c
    have hh : S i ∩ color c univ w = color c (S i) w := by ext; simp [color]
    rw [hh]
    exact ⟨le_of_not_gt (hw (i,c,false)), le_of_not_gt (hw (i,c,true))⟩

end Probabilities

end

end Chvatal.Modules
