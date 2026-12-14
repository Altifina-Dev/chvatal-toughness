import Chvatal.MakeSwitch.Patch
import Chvatal.MakeSwitch.Volume
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import V49Private

/- Chvatal.V49.Switch.Parameters -/
section

/-!
# Scales for a switch inside a patch

Use the logarithmic size bound for the whole level. The minimum degree
gives enough room for the second term in the density penalty even at
the smallest permitted set size.
-/

namespace Chvatal.V49.Switch

noncomputable section

def phi (a : ℝ) := min 1 (Real.exp ((Real.log 2000000 - Real.log a)/6))

def psi (W a : ℝ) := Real.exp (4.25*Real.log a/W - 2*phi a)

def W (i : ℕ) : ℝ := 15480000000 * 100^i

def budget (i : ℕ) : ℕ := 227 * 10^18 * 100^(3*i)

def fan : ℕ := 4000000

end

end Chvatal.V49.Switch

end

/- Chvatal.V49.Switch.Potential -/
section

/-!
# A telescoping bound on path weights

At order a write z for the twelfth root of 2000000/a. The expansion
in logarithmic order is at least 0.09 z². The drop in 0.154 z³
therefore pays the weight cutoff for the next step. At the same time
the increase in 1/z² pays for one more step of the search.
-/

namespace Chvatal.V49.Switch

open Real
open scoped Classical

noncomputable section

def z (a : ℝ) := exp ((log 2000000 - log a)/12)

lemma z_pos (a : ℝ) : 0 < z a := exp_pos _

lemma z_pow {a : ℝ} (ha : 0 < a) : a * z a ^ 12 = 2000000 := by
  unfold z
  rw [← Real.exp_nat_mul]
  rw [show (↑(12:ℕ) : ℝ)*((log 2000000 - log a)/12) = log 2000000 - log a by
    norm_num; ring]
  rw [Real.exp_sub,Real.exp_log (by norm_num),Real.exp_log ha]
  field_simp

lemma z_small {a : ℝ} (ha : 2000000 ≤ a) : z a ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  exact div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (Real.log_le_log (by norm_num) ha)) (by norm_num)

lemma phi_z {a : ℝ} (ha : 2000000 ≤ a) : phi a = z a ^ 2 := by
  have he : z a ^ 2 = exp ((log 2000000 - log a)/6) := by
    unfold z
    rw [sq,← Real.exp_add]
    congr 1
    ring
  unfold phi
  rw [← he,min_eq_right (pow_le_one₀ (z_pos _).le (z_small ha))]

lemma z_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : z b ≤ z a := by
  exact Real.exp_le_exp.mpr (by linarith [Real.log_le_log ha hab])

lemma z_ratio (a b : ℝ) (k : ℕ) :
    z b ^ k * exp ((log b - log a)*k/12) = z a ^ k := by
  unfold z
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add]
  congr 1
  ring

lemma potential {a b : ℝ} (ha : 2000000 ≤ a) (hh : 0.09 * z a ^ 2 ≤ log b - log a) :
    0.00333 * z a ^ 5 + 0.154 * z b ^ 3 ≤ 0.154 * z a ^ 3 := by
  have h := z_pos b
  have h₁ := Real.add_one_le_exp ((log b - log a)*↑(3:ℕ)/12)
  push_cast at h₁
  have h₂ : (1 + 0.0225 * z a ^ 2) * z b ^ 3 ≤ z a ^ 3 := by
    conv_rhs => rw [← z_ratio a b 3]
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    push_cast
    linarith
  have h₃ : 0 ≤ 1 - z a ^ 2 := sub_nonneg.mpr (pow_le_one₀ (z_pos _).le (z_small ha))
  have h₄ := mul_nonneg (show 0 ≤ z a ^ 5 from pow_nonneg (z_pos a).le _) h₃
  apply le_of_mul_le_mul_left _ (show 0 < 1 + 0.0225 * z a ^ 2 by positivity)
  linarith only [h₂,h₄,pow_nonneg (z_pos a).le 5]

lemma elapsed {a b : ℝ} (hh : 0.09 * z a ^ 2 ≤ log b - log a) :
    1/(z a ^ 2) + 0.015 ≤ 1/(z b ^ 2) := by
  have h := Real.add_one_le_exp ((log b - log a)*↑(2:ℕ)/12)
  have he := z_ratio a b 2
  push_cast at h he
  have h₁ := z_pos a
  have h₂ := z_pos b
  have hl := mul_le_mul_of_nonneg_left (show 1 + 0.015 * z a ^ 2 ≤
      exp ((log b - log a)*2/12) by linarith) (pow_nonneg h₂.le 2)
  rw [he] at hl
  field_simp
  linarith

end

end Chvatal.V49.Switch

end

/- Chvatal.V49.Switch.Schedule -/
section

/-!
# An integer schedule for the two searches

Start with half of a leaf set. At a later step use the previous
order to decide both how many heavy vertices to exclude and how much
weight to allow. The same schedule works at both ends.
-/

namespace Chvatal.V49.Switch

open MakeSwitch Real

noncomputable section

def base (h : ℕ) := 2000000 * fan^(h-1)

def advance (w : ℝ) (m a : ℕ) : ℕ :=
  ⌈exp (log a + 3.9 * (log m - log a) / w + 0.09 * z a ^ 2)⌉₊

def size (w : ℝ) (m h : ℕ) : ℕ → ℕ
  | 0 => base h
  | i+1 => advance w m (size w m h i)

def drop (a : ℕ) := ⌈0.046 * a * z a ^ 2⌉₊

def limit (a : ℕ) := 0.00333 * z a ^ 5

variable {w : ℝ} {a m h i : ℕ}

lemma base_large (h : ℕ) : 2000000 ≤ base h :=
  Nat.le_mul_of_pos_right _ (pow_pos (by decide : 0 < fan) _)

lemma advance_log (w : ℝ) (m a : ℕ) :
    3.9 * (log m - log a) / w + 0.09 * z a ^ 2 ≤ log (advance w m a) - log a := by
  have hh := log_le_log (exp_pos _) (Nat.le_ceil
    (exp (log a + 3.9 * (log m - log a) / w + 0.09 * z a ^ 2)))
  rw [log_exp] at hh
  unfold advance
  linarith

lemma step_bounds (hw : 0 < w) (ha : 2000000 ≤ a) (hm : 2*a ≤ m) :
    a ≤ advance w m a ∧ 0.09 * z a ^ 2 ≤ log (advance w m a) - log a := by
  have hp : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have hc : log a ≤ log m := log_le_log hp (by exact_mod_cast (show a ≤ m by omega))
  have hl : 0 ≤ 3.9 * (log m - log a) / w :=
    div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hc)) hw.le
  have h₁ : 0.09 * z a ^ 2 ≤ log (advance w m a) - log a :=
    le_trans (le_add_of_nonneg_left hl) (advance_log w m a)
  have hb : (0:ℝ) < advance w m a := by unfold advance; positivity
  have h₂ : log a ≤ log (advance w m a) := by linarith [sq_nonneg (z a)]
  exact ⟨Nat.cast_le.mp ((log_le_log_iff hp hb).mp h₂),h₁⟩

def Before (w : ℝ) (m h i : ℕ) := ∀ j < i, 2 * size w m h j ≤ m

lemma Before.mono {j : ℕ} (H : Before w m h i) (hj : j ≤ i) : Before w m h j :=
  fun k hk ↦ H k (hk.trans_le hj)

lemma progress (hw : 0 < w) (H : Before w m h i) :
    base h ≤ size w m h i ∧ 1 / z (base h) ^ 2 + i * 0.015 ≤ 1 / z (size w m h i) ^ 2 := by
  induction i with
  | zero => simp [size]
  | succ i ih =>
    obtain ⟨hb,ht⟩ := ih (H.mono (Nat.le_succ i))
    obtain ⟨ha,hl⟩ := step_bounds hw ((base_large h).trans hb) (H i (Nat.lt_succ_self _))
    rw [size]
    refine ⟨hb.trans ha,?_⟩
    rw [Nat.cast_succ]
    linarith only [elapsed hl,ht]

lemma drop_cost (ha : 2000000 ≤ a) : 1 ≤ (drop a : ℝ) * limit a ^ 2 := by
  have hi : (0:ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have ht := mul_le_mul_of_nonneg_right (Nat.le_ceil (0.046 * a * z a ^ 2))
    (sq_nonneg (limit a))
  refine le_trans ?_ ht
  unfold limit
  linarith only [z_pow hi]

lemma start (hh : 1 ≤ h) : base h + drop (base h) ≤ fan ^ h := by
  have h₀ := base_large h
  have hx : (2000000:ℝ) ≤ base h := by exact_mod_cast h₀
  have he : fan ^ h = base h + base h := by
    conv_lhs => rw [show h = h-1+1 by omega,pow_succ]
    unfold base fan
    ring
  rw [he]
  refine Nat.add_le_add_left (Nat.ceil_le.mpr ?_) _
  have ht : z (base h) ^ 2 ≤ 1 := pow_le_one₀ (z_pos _).le (z_small hx)
  nlinarith [Nat.cast_nonneg (α := ℝ) (base h)]

def schedule (w : ℝ) (m h i : ℕ) (hw : 0 < w) (H : Before w m h i) : Growth where
  steps := i
  size := size w m h
  discard j := drop (size w m h (j-1))
  cutoff j := limit (size w m h (j-1))
  nonneg j _ := mul_nonneg (by norm_num) (pow_nonneg (z_pos _).le _)
  tail j hj := drop_cost ((base_large h).trans (progress hw (H.mono (by omega))).1)

end

end Chvatal.V49.Switch

end

/- Chvatal.V49.Switch.Selection -/
section

/-!
# Charging unordered pairs only

For a two-pair rim there is just one possible collision.
The averaging argument can pay the overlap bound once per unordered
pair because the next choice is tested only against the choices still
to come and the fixed loads.
-/

namespace Chvatal.V49.Switch

open Finset MakeSwitch

variable {V I : Type*} {D : I → Type*}
  {η H δ κ : ℝ} {P E : ∀ i, D i → Set V} [Fintype V]

noncomputable def interactions (n : ℕ) : ℝ := (n : ℝ) * (n - (1:ℝ)) / 2

lemma interactions_nonneg (n : ℕ) : 0 ≤ interactions n := by
  cases n
  · simp [interactions]
  · simp only [interactions,Nat.cast_succ,add_sub_cancel_right]
    positivity

lemma interactions_step (n : ℕ) : interactions (n+1) = interactions n + n := by
  simp only [interactions,Nat.cast_succ]
  ring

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
    (budget : (∑ i ∈ s, dot w (U i)) + interactions s.card * κ < 1) :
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
    rw [sum_insert hi, card_insert_of_notMem hi, interactions_step] at budget
    have hwf : 0 ≤ w + f := fun x ↦ add_nonneg (hw x) (hf x)
    have hsum : (∑ j ∈ s, dot (w + f) (U j)) =
        (∑ j ∈ s, dot w (U j)) + ∑ j ∈ s, dot f (U j) := by
      simp only [dot_add_left, sum_add_distrib]
    have hstep : dot w f + (∑ j ∈ s, dot (w + f) (U j)) + interactions s.card * κ < 1 := by
      rw [hsum]
      linarith [show 0 ≤ (s.card : ℝ) * κ by positivity]
    have hfirst : dot w f < 1 := by
      have hsum₀ : 0 ≤ ∑ j ∈ s, dot (w + f) (U j) :=
        sum_nonneg fun j _ ↦ dot_nonneg hwf (hn j)
      linarith [mul_nonneg (interactions_nonneg s.card) hκ]
    have hnext : (∑ j ∈ s, dot (w + f) (U j)) + interactions s.card * κ < 1 :=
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

/-- A deterministic form of the disjoint path selection.
The squared weighted path bound is η, and each extension uses at most H
vertices. Extensions in distinct families must always be disjoint. -/
theorem disjoint_choices [Fintype I] (P E : ∀ i, D i → Set V)
    (hη : 0 < η) (hH : 0 ≤ H) (hδ : 0 ≤ δ) (hm : η * H ≤ δ ^ 2)
    (hs : interactions (Fintype.card I) * (9 * η + 6 * δ) < 1)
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

end Chvatal.V49.Switch

end

/- Chvatal.V49.Switch.Light -/
section

/-!
# Disjoint paths when there are few pairs

When the depth is one, the extensions contain only their endpoints.
The middle path already contains the chosen leaves, and the cycle
vertices are excluded from every middle path. Thus for depth one
we can omit the extensions when estimating intersections.
-/

namespace Chvatal.V49.Switch

open SimpleGraph MakeSwitch

variable {V : Type*} {G : SimpleGraph V} {a v : V}
  {m h L : ℕ} {C : G.Walk a a} {A : G.Walk v a}

lemma edge_support {x y : V} (p : G.Walk x y) (h : p.length ≤ 1) :
    ∀ z ∈ p.support, z = x ∨ z = y := by
  cases p with
  | nil => simp
  | cons e p =>
    cases p with
    | nil => simp
    | cons e' q => simp at h

noncomputable def extension (h : ℕ) : ℝ := if h = 1 then 0 else 2 * ((h : ℝ) + 1)

variable [Fintype V] {η δ : ℝ}

theorem of_light_paths (R : Rim C m) (hp : A.IsPath)
    (hC : ∀ x, x ∈ A.support → x ∈ C.support → x = a)
    (T : Branches C A m h)
    (light : ∀ i, LightPaths G (T.leaves i false) (T.leaves i true)
      {z | z ∈ A.support ∨ z ∈ C.support} L η)
    (hη : 0 < η) (hδ : 0 ≤ δ) (hm : η * extension h ≤ δ ^ 2)
    (hs : interactions m * (9 * η + 6 * δ) < 1) :
    ∃ S : AccessedSwitch G v, S.switch.a = a ∧ S.access.support = A.support ∧
      S.vertices.ncard ≤ A.length + 4 + m * (2 * h + L + 1) := by
  classical
  let D := {w : V → ℝ // 0 ≤ w}
  choose x y p hlen havoid hweight using fun i (w : D) ↦ light i w.val w.property
  let l (i) (w : D) := T.branch i false (x i w)
  let r (i) (w : D) := T.branch i true (y i w)
  let P (i) (w : D) := {z | z ∈ (p i w).support}
  let E (i) (w : D) := {z | z ∈ (l i w).support} ∪ {z | z ∈ (r i w).support}
  have short (i) (w : D) : ((E i w).ncard : ℝ) ≤ 2 * ((h : ℝ) + 1) := by
    have hl := (ncard_support_le (l i w)).trans (Nat.add_le_add_right (T.length i false _) 1)
    have hr := (ncard_support_le (r i w)).trans (Nat.add_le_add_right (T.length i true _) 1)
    have he : (E i w).ncard ≤ 2 * (h + 1) :=
      (Set.ncard_union_le _ _).trans (by rw [two_mul]; exact Nat.add_le_add hl hr)
    exact_mod_cast he
  have sep (i j) (hij : i ≠ j) (w u : D) : Disjoint (E i w) (E j u) := by
    refine Set.disjoint_left.mpr fun z hz hz' ↦ ?_
    rcases hz with hl | hr <;> rcases hz' with hl' | hr'
    · exact T.apart i j hij false false _ _ z hl hl'
    · exact T.apart i j hij false true _ _ z hl hr'
    · exact T.apart i j hij true false _ _ z hr hl'
    · exact T.apart i j hij true true _ _ z hr hr'
  have choice : ∃ f : Fin m → D, Pairwise fun i j ↦
      Disjoint (P i (f i) ∪ E i (f i)) (P j (f j) ∪ E j (f j)) := by
    by_cases hh : h = 1
    · rw [extension,ite_eq_left hh] at hm
      obtain ⟨f, hf⟩ := Switch.disjoint_choices (D := fun _ ↦ D) P (fun _ _ ↦ ∅)
        hη (by norm_num) hδ hm (by simpa using hs)
        (fun i w hw ↦ ⟨⟨w, hw⟩, hweight i ⟨w, hw⟩⟩) (by simp) (by simp)
      have on (i) (z) (hz : z ∈ E i (f i)) : z ∈ C.support ∨ z ∈ P i (f i) := by
        rcases hz with hl|hr
        · rcases edge_support (l i (f i)) ((T.length i false _).trans hh.le) z hl with h₁|h₂
          · exact .inl (h₁.symm ▸ R.point_mem i.isLt.le false)
          · exact .inr (h₂.symm ▸ (p i (f i)).start_mem_support)
        · rcases edge_support (r i (f i)) ((T.length i true _).trans hh.le) z hr with h₁|h₂
          · exact .inl (h₁.symm ▸ R.point_mem i.isLt.le true)
          · exact .inr (h₂.symm ▸ (p i (f i)).end_mem_support)
      refine ⟨f,fun i j hn ↦ Set.disjoint_left.mpr ?_⟩
      intro z hi hj
      have neq (a : z ∈ P i (f i)) (b : z ∈ P j (f j)) :=
        Set.disjoint_left.mp (hf hn) (Or.inl a) (Or.inl b)
      rcases hi with a|a <;> rcases hj with b|b
      · exact neq a b
      · exact neq a ((on j z b).resolve_left (fun h ↦ havoid i (f i) z a (.inr h)))
      · exact neq ((on i z a).resolve_left (fun h ↦ havoid j (f j) z b (.inr h))) b
      · exact Set.disjoint_left.mp (sep i j hn _ _) a b
    · rw [extension,ite_eq_right hh] at hm
      exact Switch.disjoint_choices (D := fun _ ↦ D) P E hη (by positivity) hδ hm
        (by simpa using hs) (fun i w hw ↦ ⟨⟨w, hw⟩, hweight i ⟨w, hw⟩⟩) short sep
  obtain ⟨f,hf⟩ := choice
  let W (i) := ((l i (f i)).append (p i (f i))).append (r i (f i)).reverse
  have mem (i z) (hz : z ∈ (W i).support) : z ∈ P i (f i) ∪ E i (f i) := by
    simp only [W, Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hz
    rcases hz with (hl | hp') | hr
    · exact .inr (.inl hl)
    · exact .inl hp'
    · exact .inr (.inr hr)
  refine of_joining_walks R hp hC W ?_ ?_ ?_ ?_
  · intro i j z hi hj
    by_contra hn
    exact Set.disjoint_left.mp (hf hn) (mem i z hi) (mem j z hj)
  · intro i z hz hc
    rcases mem i z hz with hu | hl | hr
    · exact (havoid i (f i) z hu (.inr hc)).elim
    · exact ⟨false, T.off i false _ z hl hc⟩
    · exact ⟨true, T.off i true _ z hr hc⟩
  · intro i z hz ha
    rcases mem i z hz with hu | hl | hr
    · exact havoid i (f i) z hu (.inl ha)
    · exact T.avoid i false _ z hl ha
    · exact T.avoid i true _ z hr ha
  · intro i
    simp only [W, l, r, Walk.length_append, Walk.length_reverse]
    have hl := T.length i false (x i (f i))
    have hr := T.length i true (y i (f i))
    have hh := hlen i (f i)
    omega

end Chvatal.V49.Switch

end

/- Chvatal.V49.Switch.Collision -/
section

/-!
# Collision budget for the pairs on a shortest cycle

At depth one there are at most two pairs. For larger depths the
bound on the path weight decreases by a factor of forty with each
increase of the depth. This pays for the cubic upper bound in h.
-/

namespace Chvatal.V49.Switch

noncomputable section

def eps (h : ℕ) : ℝ := 0.32 / 40^(h-1)

lemma eps_pos (h : ℕ) : 0 < eps h := by unfold eps; positivity

lemma eps_cube {h : ℕ} (hh : 2 ≤ h) : eps h * h^3 ≤ (0.064 : ℝ) := by
  induction h,hh using Nat.le_induction with
  | base => norm_num [eps]
  | succ h hh ih =>
    have h' : (2:ℝ) ≤ h := by exact_mod_cast hh
    have hc : ((h:ℝ)+1)^3 ≤ 40 * (h:ℝ)^3 := by
      have ht := pow_le_pow_left₀ (by positivity : 0 ≤ (h:ℝ)+1)
        (show (h:ℝ)+1 ≤ 2*h by linarith) 3
      linarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) h) 3]
    have he : eps (h+1) = eps h / 40 := by
      unfold eps
      rw [show h+1-1 = h-1+1 by omega,pow_succ]
      ring
    rw [he,Nat.cast_succ]
    linarith only [mul_le_mul_of_nonneg_left hc (eps_pos h).le, ih]

lemma collision {h m : ℕ} (hh : 1 ≤ h) (hm : m ≤ 2*h) :
    ∃ δ : ℝ, 0 ≤ δ ∧ eps h ^ 2 * extension h ≤ δ ^ 2 ∧
      interactions m * (9 * eps h ^ 2 + 6 * δ) < 1 := by
  by_cases he : h = 1
  · subst h
    refine ⟨0,le_rfl,by simp [extension],?_⟩
    have : m = 0 ∨ m = 1 ∨ m = 2 := by omega
    rcases this with rfl|rfl|rfl <;> norm_num [eps,interactions]
  have h₂ : 2 ≤ h := by omega
  have hr : (2:ℝ) ≤ h := by exact_mod_cast h₂
  have h₀ : (0:ℝ) ≤ h := by positivity
  have hm' : (m:ℝ) ≤ 2*h := by exact_mod_cast hm
  have hi : interactions m ≤ 2 * (h:ℝ)^2 := by
    unfold interactions
    nlinarith [pow_le_pow_left₀ (by positivity) hm' 2]
  have hp := eps_pos h
  have hc := eps_cube h₂
  have hs : eps h ≤ 0.008 := by
    have ht := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hr 3
    linarith only [hc,mul_le_mul_of_nonneg_left ht hp.le]
  refine ⟨1.25 * h * eps h,by positivity,?_,?_⟩
  · rw [extension,ite_eq_right he,mul_pow]
    rw [mul_comm (eps h ^ 2)]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    nlinarith [sq_nonneg ((h:ℝ)-2)]
  have he' : 9 * eps h ^ 2 + 6 * (1.25 * h * eps h) ≤ 7.6 * h * eps h := by
    nlinarith
  apply lt_of_le_of_lt (mul_le_mul hi he' (by positivity) (by positivity))
  linarith only [hc]

end

end Chvatal.V49.Switch

end

/- Chvatal.V49.Switch.Cost -/
section

/-!
# Paying for the searches from their initial leaf sets

The first cutoff costs less than 0.006 times the initial cube of z.
The remaining cutoffs telescope by the potential estimate. A factor
of forty is saved for each additional edge in a branch.
-/

namespace Chvatal.V49.Switch

open Finset MakeSwitch Real

noncomputable section

variable {w : ℝ} {a m h i : ℕ}

lemma initial_decay (h : ℕ) : z (base h) ^ 3 ≤ 1 / 40^(h-1) := by
  have ha := base_large h
  have hap : (0:ℝ) < base h := by exact_mod_cast (show 0 < base h by omega)
  have he := z_pow hap
  have ht : (40^(h-1) : ℝ)^4 ≤ (fan:ℝ)^(h-1) := by
    rw [← pow_mul,mul_comm,pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num [fan]) _
  have hs : (base h : ℝ) = 2000000 * (fan:ℝ)^(h-1) := by simp [base]
  conv_lhs at he => lhs; rw [hs]
  rw [le_div_iff₀ (by positivity)]
  have hp := z_pos (base h)
  apply le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by norm_num)
  rw [mul_pow,← pow_mul,one_pow,mul_comm]
  norm_num
  linarith only [mul_le_mul_of_nonneg_right ht (pow_nonneg hp.le 12),he]

lemma elapsed_budget (h : ℕ) : (h:ℝ) ≤ 1 / z (base h) ^ 2 := by
  have hh : (h:ℝ)^3 ≤ (40:ℝ)^(h-1) := by
    induction h with
    | zero => norm_num
    | succ h ih =>
      by_cases h0 : h = 0
      · subst h; norm_num
      have ha : (1:ℝ) ≤ h := by exact_mod_cast (show 1 ≤ h by omega)
      rw [show h+1-1 = h-1+1 by omega,pow_succ (40:ℝ),Nat.cast_succ]
      have hh := pow_le_pow_left₀ (by positivity : 0 ≤ (h:ℝ)+1)
        (show (h:ℝ)+1 ≤ 2*h by linarith) 3
      linarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) h) 3]
  have hp := z_pos (base h)
  have hs : z (base h) ≤ 1 :=
    z_small (by exact_mod_cast base_large h)
  rw [le_div_iff₀ (by positivity)]
  apply le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by norm_num)
  have he := (le_div_iff₀ (by positivity : (0:ℝ) < 40^(h-1))).mp (initial_decay h)
  rw [mul_pow,← pow_mul,one_pow]
  calc
    _ ≤ 40^(h-1) * z (base h) ^ 3 := mul_le_mul hh
      (pow_le_pow_of_le_one hp.le hs (by decide)) (by positivity) (by positivity)
    _ ≤ _ := by rwa [mul_comm]

lemma cumulative (hw : 0 < w) (H : Before w m h i) :
    (∑ j ∈ range (i+1), limit (size w m h (j-1))) +
      0.154 * z (size w m h i) ^ 3 ≤ 0.16 * z (base h) ^ 3 := by
  induction i with
  | zero =>
    simp only [zero_add,sum_range_one,Nat.zero_sub,size,limit]
    have hp := z_pos (base h)
    have hs : z (base h) ≤ 1 := z_small (by exact_mod_cast base_large h)
    have he : z (base h) ^ 5 ≤ z (base h) ^ 3 := pow_le_pow_of_le_one hp.le hs (by decide)
    linarith [pow_nonneg hp.le 3]
  | succ i ih =>
    have H' := H.mono (Nat.le_succ i)
    have ha := (base_large h).trans (progress hw H').1
    have hh := potential (by exact_mod_cast ha)
      (step_bounds hw ha (H i (Nat.lt_succ_self _))).2
    rw [sum_range_succ, Nat.add_sub_cancel,size]
    unfold limit at *
    linarith only [ih H',hh]

lemma search_cost (hw : 0 < w) (H : Before w m h i) :
    (2 * (schedule w m h i hw H).cost i)^2 ≤ eps h ^ 2 := by
  have hn : 0 ≤ (schedule w m h i hw H).cost i :=
    sum_nonneg fun _ hj ↦ (schedule w m h i hw H).nonneg _ (Nat.le_of_lt_succ (mem_range.mp hj))
  apply pow_le_pow_left₀ (by positivity)
  have hc : (schedule w m h i hw H).cost i +
      0.154 * z (size w m h i) ^ 3 ≤ 0.16 * z (base h) ^ 3 := cumulative hw H
  unfold eps
  rw [show (0.32:ℝ)/40^(h-1) = 0.32*(1/40^(h-1)) by ring]
  linarith only [hc,initial_decay h,pow_nonneg (z_pos (size w m h i)).le 3]

end

end Chvatal.V49.Switch

end

/- Chvatal.V49.Switch.Overhead -/
section

/-!
# Vertices excluded near the access and the cycle

At step i the reciprocal square of z is at least h + 0.015 i.
This bounds the vertices of the geodesic in the search ball. The
remaining margin pays for rounding the next order and the number
of excluded vertices upwards.
-/

namespace Chvatal.V49.Switch

open Real

variable {w : ℝ} {a m g h i B : ℕ}

lemma overhead (hw : 0 < w) (H : Before w m h i) (hg : g ≤ 4*h+4)
    (he : a = size w m h i) :
    ((↑(g+1) : ℝ)) + ↑(2*(h+i+1)+1) + 2 ≤ 0.004 * a * z a ^ 2 := by
  obtain ⟨hl,ht⟩ := progress hw H
  rw [← he] at hl ht
  have ha := (base_large h).trans hl
  have hp := z_pos a
  have h₁ := z_small (by exact_mod_cast ha : (2000000:ℝ) ≤ a)
  have h₂ : (h:ℝ) + i * 0.015 ≤ 1 / z a ^ 2 := by linarith only [elapsed_budget h,ht]
  have h₃ : (1:ℝ) ≤ 1 / z a ^ 2 :=
    (one_le_div (by positivity)).mpr (pow_le_one₀ hp.le h₁)
  have h₄ : (g:ℝ) ≤ 4*(h:ℝ)+4 := by exact_mod_cast hg
  have hh : (2000000:ℝ) ≤ a * z a ^ 4 :=
    (z_pow (a := a) (by exact_mod_cast (show 0 < a by omega))).symm.trans_le
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp.le h₁ (by decide)) (by positivity))
  apply le_trans _ (show 200 * (1/z a ^ 2) ≤ 0.004 * a * z a ^ 2 from ?_)
  · push_cast
    linarith only [h₂,h₃,h₄,Nat.cast_nonneg (α := ℝ) h,Nat.cast_nonneg (α := ℝ) i]
  · rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [hh]

lemma next_room (hw : 0 < w) (H : Before w m h i) (hg : g ≤ 4*h+4)
    (he : a = size w m h i) (hm : 2*a ≤ m) (hb : 0 < B)
    (hexp : 3.9 * (log m - log a) / w + 0.14 * z a ^ 2 ≤ log B - log a) :
    advance w m a + drop a + (g+1) + (2*(h+i+1)+1) ≤ B := by
  have ht := (base_large h).trans (progress hw H).1
  rw [← he] at ht
  have ha : (0:ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  let c := log a + 3.9 * (log m - log a) / w + 0.09 * z a ^ 2
  have hc : (a:ℝ) ≤ exp c := by
    have h₁ : log a ≤ log m := log_le_log ha (by exact_mod_cast (show a ≤ m by omega))
    conv_lhs => rw [← exp_log ha]
    rw [exp_le_exp]
    unfold c
    exact (le_add_of_nonneg_right (div_nonneg (mul_nonneg (by norm_num)
      (sub_nonneg.mpr h₁)) hw.le)).trans (le_add_of_nonneg_right (by positivity))
  have hs : exp c + 0.05 * a * z a ^ 2 ≤ B := by
    calc
      _ ≤ exp c * (0.05 * z a ^ 2 + 1) := by
        linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg (z a))]
      _ ≤ exp c * exp (0.05 * z a ^ 2) :=
        mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos _).le
      _ ≤ B := by
        rw [← exp_add]
        conv_rhs => rw [← exp_log (by positivity : 0 < (B:ℝ))]
        rw [exp_le_exp]
        unfold c
        linarith
  have h₁ : (advance w m a : ℝ) < exp c + 1 := Nat.ceil_lt_add_one (exp_pos c).le
  have h₂ : (drop a : ℝ) < 0.046 * a * z a ^ 2 + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hk := overhead hw H hg he
  have hi : (advance w m a : ℝ) + drop a + ↑(g+1) + ↑(2*(h+i+1)+1) ≤ B := by
    linarith only [h₁,h₂,hk,hs]
  exact_mod_cast hi

end Chvatal.V49.Switch

end

/- Chvatal.V49.Switch.Stop -/
section

/-!
# When the searches meet

As long as the chosen order is at most half the patch size, the
logarithm of the remaining ratio decreases by a fixed factor.
This supplies a common stopping time for both searches.
-/

namespace Chvatal.V49.Switch

open Real

variable {w : ℝ} {a m h i n : ℕ}

lemma shrink (_hw : 0 < w) (_hm : 0 < m) (ha : 0 < a) (hs : 2*a ≤ m) :
    log m - log (advance w m a) ≤ (log m - log a) * exp (-3.9/w) := by
  have he : log a ≤ log m := log_le_log (by positivity)
    (by exact_mod_cast (show a ≤ m by omega))
  have hl := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-3.9/w)) (sub_nonneg.mpr he)
  apply le_trans _ hl
  have hd := advance_log w m a
  rw [mul_add,mul_one,← mul_div_assoc,mul_comm _ (-(3.9:ℝ)),neg_mul,neg_div]
  linarith [sq_nonneg (z a)]

lemma log_size (hw : 0 < w) (hm : 0 < m) (hl : log m ≤ w) (H : Before w m h i) :
    log m - log (size w m h i) ≤ w * exp (-(i:ℝ) * 3.9 / w) := by
  induction i with
  | zero =>
    simp only [Nat.cast_zero,neg_zero,zero_mul,zero_div,exp_zero,mul_one,size]
    have ha := base_large h
    linarith [log_nonneg (show (1:ℝ) ≤ base h by exact_mod_cast (show 1 ≤ base h by omega))]
  | succ i ih =>
    have H' := H.mono (Nat.le_succ i)
    have ha := (base_large h).trans (progress hw H').1
    rw [size,Nat.cast_succ,show -((i:ℝ)+1) * 3.9 / w =
      -(i:ℝ)*3.9/w + -3.9/w by ring,exp_add,← mul_assoc]
    exact (shrink hw hm (by omega) (H i (Nat.lt_succ_self _))).trans
      (mul_le_mul_of_nonneg_right (ih H') (exp_pos _).le)

theorem stop (hw : 0 < w) (hm : 0 < m) (hl : log m ≤ w)
    (hn : w * exp (-(n:ℝ) * 3.9 / w) < log 2) (h : ℕ) :
    ∃ i ≤ n, Before w m h i ∧ m < 2 * size w m h i := by
  classical
  have exists_step : ∃ i ≤ n, m < 2 * size w m h i := by
    by_contra! hsmall
    have H : Before w m h n := fun i hi ↦ hsmall i hi.le
    have ha := (base_large h).trans (progress hw H).1
    have hp : (0:ℝ) < size w m h n := by exact_mod_cast (show 0 < size w m h n by omega)
    have hh := log_le_log (show (0:ℝ) < 2 * size w m h n by positivity)
      (show (2:ℝ) * size w m h n ≤ m by exact_mod_cast hsmall n le_rfl)
    rw [log_mul (by norm_num) hp.ne'] at hh
    linarith only [log_size hw hm hl H,hn,hh]
  obtain ⟨i,hi,he⟩ := exists_step
  have hx : ∃ i, m < 2 * size w m h i := ⟨i,he⟩
  refine ⟨Nat.find hx, (Nat.find_min' hx he).trans hi,?_,Nat.find_spec hx⟩
  exact fun _ hj ↦ le_of_not_gt (Nat.find_min hx hj)

end Chvatal.V49.Switch

end

/- Chvatal.V49.Switch.SizeBase -/
section

/-!
# Search radii at each level

The upper bound on the logarithm of the level height uses log 10 ≤ 2.303.
The lower bound log 4000000 > 15 makes a regular tree of the prescribed
radius too large to fit inside the patch.
-/

namespace Chvatal.V49.Switch

open Real

def rounds (i : ℕ) := 104 * 10^9 * 100^(2*i)

def radius (i : ℕ) := 104 * 10^7 * 100^i

lemma W_large (i : ℕ) : 10^10 ≤ W i := by
  have he : (1:ℝ) ≤ 100^i := one_le_pow₀ (by norm_num)
  unfold W
  linarith only [he]

private lemma log_ten_upper : log 10 ≤ 2.303 := by
  apply (log_le_iff_le_exp (by norm_num : (0:ℝ) < 10)).mpr
  refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 10)
  norm_num [Finset.sum_range_succ,Nat.factorial]

lemma log_height (i : ℕ) {n : ℕ} (hn : 0 < n) (hu : n ≤ Quant.height (i+1)) :
    Real.log n ≤ W i := by
  have hh : (n:ℝ) ≤ (10:ℝ)^(672 * 10^7 * 100^i) := by
    unfold Quant.height at hu
    rw [Nat.add_sub_cancel] at hu
    exact_mod_cast hu
  refine le_trans (log_le_log (by positivity) hh) ?_
  rw [log_pow]
  push_cast
  unfold W
  have hp : (0:ℝ) < 100^i := by positivity
  linarith only [mul_le_mul_of_nonneg_left log_ten_upper hp.le,hp]

private lemma fan_log : 15 < Real.log fan := by
  have hh : exp 1 ≤ 2.73 := by
    refine le_trans (Real.exp_bound' (by norm_num) (by norm_num) (by decide : 0 < 7)) ?_
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have hu := pow_le_pow_left₀ (exp_pos _).le hh 15
  rw [← exp_nat_mul,show ↑(15:ℕ)*(1:ℝ) = 15 by norm_num] at hu
  apply (lt_log_iff_exp_lt (by norm_num [fan] : (0:ℝ) < fan)).mpr
  exact lt_of_le_of_lt hu (by norm_num [fan])

lemma radius_large (i : ℕ) {n : ℕ} (hn : 0 < n) (hu : Real.log n ≤ W i) :
    n < fan ^ radius i := by
  have hf : 0 < fan := by decide
  apply Nat.cast_lt (α := ℝ) |>.mp
  rw [Nat.cast_pow]
  apply (log_lt_log_iff (by positivity) (by positivity)).mp
  rw [log_pow]
  refine lt_of_le_of_lt hu ?_
  unfold W radius
  push_cast
  have hp : (0:ℝ) < 100^i := by positivity
  linarith only [mul_lt_mul_of_pos_left fan_log hp,hp]

end Chvatal.V49.Switch

end

/- Chvatal.V49.Switch.Size -/
section

/-!
# Number of rounds and total search cost

The logarithmic deficit contracts by at least the factor exp (-26 x)
at a level with x = 100^i. The inequality exp (26 (x-1)) ≥ x lets
one check the final deficit at x = 1.
-/

namespace Chvatal.V49.Switch

open Real

private lemma deficit {x : ℝ} (hx : 1 ≤ x) :
    15480000000 * x * exp (-(26*x)) < log 2 := by
  have he : 2.7 ≤ exp 1 := by
    refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 6)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have hg : 30960000000 < exp 26 := by
    have hu := pow_le_pow_left₀ (by norm_num) he 26
    rw [← exp_nat_mul,show ↑(26:ℕ)*(1:ℝ) = 26 by norm_num] at hu
    exact lt_of_lt_of_le (by norm_num) hu
  have hc : x ≤ exp (26*x-26) := by
    exact le_trans (by linarith only [hx]) (add_one_le_exp _)
  have ht : 30960000000 * x < exp (26*x) := calc
    _ < exp 26 * x := mul_lt_mul_of_pos_right hg (zero_lt_one.trans_le hx)
    _ ≤ exp 26 * exp (26*x-26) := mul_le_mul_of_nonneg_left hc (exp_pos _).le
    _ = exp (26*x) := by rw [← exp_add,add_sub_cancel]
  have hl : 0.5 ≤ log 2 := le_trans (by norm_num)
    (one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2))
  rw [exp_neg,← div_eq_mul_inv,div_lt_iff₀ (exp_pos _)]
  linarith only [ht,mul_le_mul_of_nonneg_right hl (exp_pos (26*x)).le]

lemma decay (i : ℕ) :
    W i * Real.exp (-(rounds i : ℝ) * 3.9 / W i) < Real.log 2 := by
  have hx : (1:ℝ) ≤ 100^i := one_le_pow₀ (by norm_num)
  have hw : 0 < W i := lt_of_lt_of_le (by norm_num) (W_large i)
  have hd : -(rounds i : ℝ) * 3.9 / W i ≤ -(26 * 100^i) := by
    rw [div_le_iff₀ hw]
    unfold rounds W
    push_cast
    rw [mul_comm 2 i,pow_mul]
    linarith only [sq_nonneg ((100:ℝ)^i)]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hd) hw.le) (deficit hx)

lemma within (i : ℕ) :
    ⌈12*W i⌉₊ + 4 + radius i * (2 * radius i + 2 * rounds i + 1) ≤ budget i := by
  have hc : ⌈12*W i⌉₊ ≤ 185760000000 * 100^i := by
    apply Nat.ceil_le.mpr
    unfold W
    push_cast
    exact le_of_eq (by ring)
  have h₁ : (1:ℕ) ≤ 100^i := one_le_pow₀ (by decide)
  have h₂ : (100:ℕ)^i ≤ (100^i)^2 := le_self_pow₀ h₁ (by decide)
  have h₃ : ((100:ℕ)^i)^2 ≤ (100^i)^3 := pow_le_pow_right₀ h₁ (by decide)
  unfold budget radius rounds
  rw [mul_comm 2 i,mul_comm 3 i,pow_mul,pow_mul]
  linarith only [hc,h₁,h₂,h₃]

end Chvatal.V49.Switch

end

/- Chvatal.V49.Switch.Patch -/
section

/-!
# Using the full branching factor for a shortest cycle

A cycle in the bipartite patch gives a rim. The geodesic access to
that rim loses at most three neighbors per vertex. A growth schedule
on the patch then gives the paths between the chosen branches.
-/

namespace Chvatal.V49.Switch

open SimpleGraph MakeSwitch

variable {V : Type*} {G H : SimpleGraph V} {Z : Set V} {v a : V}
  {m b r h ℓ : ℕ} {C : H.Walk a a} {A : G.Walk v a}

/-- An induced bipartite patch can contain many components. Choosing a
shortest cycle anywhere in it works because every patch vertex is close. -/
theorem patch_cycle [Finite V] (hsub : H ≤ G) (inside : ∀ ⦃x y⦄, H.Adj x y → x ∈ Z)
    (color : V → Bool) (hc : ∀ ⦃x y⦄, H.Adj x y → color x ≠ color y)
    (hz : Z.Nonempty) (hd : MinNeighbors H Z (b + 1)) (hr : Z.ncard < b ^ r)
    (near : ∀ z ∈ Z, ∃ p : G.Walk v z, p.length ≤ ℓ) :
    ∃ (a : V) (m : ℕ) (C : H.Walk a a) (A : G.Walk v a),
      Rim C m ∧ NoShortCycle H C.length ∧ C.length ≤ 2 * r ∧
      (∀ x ∈ C.support, x ∈ Z) ∧ A.length ≤ ℓ ∧ A.length = G.dist v a ∧
      (∀ x, x ∈ A.support → x ∈ C.support → x = a) := by
  classical
  obtain ⟨z, hz⟩ := hz
  obtain ⟨u, p, hp, hl⟩ := exists_short_cycle (b := b) hd hz hr
  let good (n : ℕ) := ∃ x, ∃ q : H.Walk x x, q.IsCycle ∧ q.length = n
  have hn : ∃ n, good n := ⟨_, u, p, hp, rfl⟩
  obtain ⟨x, q, hq, hlen⟩ := Nat.find_spec hn
  have hmin : NoShortCycle H q.length := fun {y} c h ↦
    hlen.trans_le (Nat.find_min' hn ⟨y, c, h, rfl⟩)
  have he := (parity color hc q).mpr rfl
  have h3 := hq.three_le_length
  let k := q.length / 2 - 2
  have hk : q.length = 2 * k + 4 := by unfold k; omega
  have hQ (w) (hw : w ∈ q.support) : w ∈ Z := by
    obtain ⟨y, _, e⟩ := adj_of_mem_walk_support q hq.not_nil hw
    exact inside e
  have hR : Rim (q.mapLe hsub) k := ⟨hq.mapLe hsub, by rw [Walk.length_mapLe, hk]⟩
  obtain ⟨a, D, _, hm, A, ha, hag, hac⟩ := closest_access hR
    ⟨x, (q.mapLe hsub).start_mem_support, near x (hQ _ q.start_mem_support)⟩
  have hv (w) : w ∈ D.support ↔ w ∈ q.support := by rw [hm, Walk.support_mapLe_eq_support]
  have hw := (hv a).mp D.start_mem_support
  refine ⟨a, k, q.rotate a hw, A, ⟨hq.rotate _, by rw [Walk.length_rotate, hk]⟩,
    by rw [Walk.length_rotate]; exact hmin,
    by rw [Walk.length_rotate]; exact (hmin p hp).trans hl,
    ?_, ha, hag, ?_⟩
  · intro w hw'
    exact hQ w ((q.mem_support_rotate_iff _ _).mp hw')
  · intro w hw' hw''
    exact hac w hw' ((hv w).mpr ((q.mem_support_rotate_iff _ _).mp hw''))

/-- The extension bound, local expansion and numerical budgets together
supply an accessed switch. No paths between leaf sets are input data. -/
theorem of_ample [Fintype V] (hsub : H ≤ G) (R : Rim C m) (hg : NoShortCycle H C.length)
    (hZ : ∀ x ∈ C.support, x ∈ Z) (hd : MinNeighbors H Z (b + 6))
    (hA : A.length = G.dist v a) (hm : ∀ x, x ∈ A.support → x ∈ C.support → x = a)
    (hh : 1 ≤ h) (hshort : 4 * h < C.length)
    (B : Growth) (init : B.size 0 + B.discard 0 ≤ b ^ h)
    (big : Z.ncard < 2 * B.size B.steps) (ample : B.Ample G Z C.length h)
    {η δ : ℝ} (hη : 0 < η) (hδ : 0 ≤ δ)
    (hc : (2 * B.cost B.steps) ^ 2 ≤ η)
    (he : η * extension h ≤ δ ^ 2)
    (hs : interactions m * (9 * η + 6 * δ) < 1) :
    ∃ S : AccessedSwitch G v, S.vertices.ncard ≤ A.length + 4 + m * (2 * h + 2 * B.steps + 1) := by
  obtain ⟨T, ht⟩ := branches_of_shortest hsub R hg hZ hd hA hm hh hshort
  let D := C.mapLe hsub
  have hR : Rim D m := ⟨R.cycle.mapLe hsub, by simp [D, R.length]⟩
  have ha : ∀ x, x ∈ A.support → x ∈ D.support → x = a := by
    simpa [D] using hm
  let Ω := Z \ forbidden D A
  have hΩ : Disjoint Ω (forbidden D A) := Set.disjoint_left.mpr fun _ hz ↦ hz.2
  have hbig : Ω.ncard < 2 * B.size B.steps :=
    lt_of_le_of_lt (Set.ncard_le_ncard (show Ω ⊆ Z from Set.sdiff_subset)) big
  have hE (i t) : B.Expands G Ω (T.leaves i t) := by
    have ha' : B.Ample G Z D.length h := by simpa [D]
    apply Growth.Ample.expands hA ha' (point D i.val t) _ (ht i t).1 (init.trans (ht i t).2)
    exact fun x hx ↦ ⟨T.branch i t ⟨x, hx⟩, T.length i t _⟩
  have light (i) : LightPaths G (T.leaves i false) (T.leaves i true) (forbidden D A)
      (2 * B.steps) η := by
    intro w hw
    obtain ⟨x, y, p, hl, hf, hw'⟩ :=
      B.light_paths (hE i false) (hE i true) hΩ hbig w hw
    exact ⟨x, y, p, hl, hf, hw'.trans (mul_le_mul_of_nonneg_right hc (dot_self_nonneg _))⟩
  obtain ⟨S, _, _, hS⟩ := Switch.of_light_paths hR (A.isPath_of_length_eq_dist hA) ha T light hη hδ he hs
  exact ⟨S, hS⟩

end Chvatal.V49.Switch

end

/- Chvatal.V49.Switch.DensityBall -/
section

/-!
# A dense bipartite graph in a small ball

We count directed edges. At radius at most the ceiling of 12 W
two successive balls differ by a factor at most 1.1. Thus even
after a maximum cut the average degree is at least 10^10/2.2.
-/

namespace Chvatal.V49.Switch

open MakeSwitch Finset
open scoped Classical

variable {V : Type*} [Fintype V] {W : ℝ}

private lemma ball_radius_large (hW : 0 < W) : W < (⌈12*W⌉₊ : ℝ) * Real.log 1.1 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1.1⁻¹)
  rw [Real.log_inv] at h
  have hl : 1 < 12*Real.log 1.1 := by linarith
  calc
    W < W*(12*Real.log 1.1) := lt_mul_of_one_lt_right hW hl
    _ = (12*W)*Real.log 1.1 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by linarith)

lemma slow (G : SimpleGraph V) (v : V) (hW : 0 < W)
    (hn : Real.log (Fintype.card V) ≤ W) :
    ∃ i < ⌈12*W⌉₊, ((ball G v (i+1)).ncard : ℝ) ≤ 1.1 * (ball G v i).ncard := by
  by_contra! h
  have hpow (i : ℕ) (hi : i ≤ ⌈12*W⌉₊) : (1.1:ℝ)^i ≤ (ball G v i).ncard := by
    induction i with
    | zero =>
      rw [pow_zero]
      exact_mod_cast (Set.ncard_pos (Set.toFinite (ball G v 0))).mpr ⟨_, center_mem ..⟩
    | succ i ih =>
      rw [pow_succ']
      exact (mul_le_mul_of_nonneg_left (ih (by omega)) (by norm_num)).trans (h i hi).le
  have hc : ((ball G v ⌈12*W⌉₊).ncard : ℝ) ≤ Fintype.card V := by
    rw [← Nat.card_eq_fintype_card]
    exact_mod_cast Set.ncard_le_card _
  have hu := Real.log_le_log (by positivity) ((hpow _ le_rfl).trans hc)
  rw [Real.log_pow] at hu
  exact (ball_radius_large hW).not_ge (hu.trans hn)

lemma dense_cut (G : SimpleGraph V) (v : V) (hW : 0 < W)
    (hn : Real.log (Fintype.card V) ≤ W)
    (hd : ∀ x, 10^10 ≤ (G.neighborSet x).ncard) :
    ∃ (Y : Set V) (c : V → Bool), Y.Nonempty ∧ Y ⊆ ball G v ⌈12*W⌉₊ ∧
      (10:ℝ)^10 * Y.ncard ≤ 2.2 * volume (crossing G c) Y := by
  obtain ⟨i,hi,hslow⟩ := slow G v hW hn
  let X := ball G v i
  let Y := ball G v (i+1)
  have hs : X ⊆ Y := by rintro x ⟨p,hp⟩; exact ⟨p,by omega⟩
  have hdeg : 10^10 * X.ncard ≤ arcs G X Y := by
    unfold arcs
    rw [Set.ncard_eq_toFinset_card',mul_comm,← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro x hx
    have hsub : G.neighborSet x ⊆ Y := by
      obtain ⟨p,hp⟩ := show x ∈ X from Set.mem_toFinset.mp hx
      intro y hy
      change G.Adj x y at hy
      exact ⟨p.concat hy,by rw [SimpleGraph.Walk.length_concat]; omega⟩
    rw [Set.inter_eq_left.mpr hsub]
    exact hd x
  have ha : arcs G X Y ≤ volume G Y := by
    unfold volume arcs
    exact sum_le_sum_of_subset_of_nonneg (Set.toFinset_subset_toFinset.mpr hs)
      (fun _ _ _ ↦ Nat.zero_le _)
  obtain ⟨c,hc⟩ := maximum_cut G Y
  refine ⟨Y,c,⟨_,center_mem ..⟩,?_,?_⟩
  · rintro x ⟨p,hp⟩
    exact ⟨p,hp.trans hi⟩
  · have hh : (10:ℝ)^10 * X.ncard ≤ 2 * volume (crossing G c) Y := by
      exact_mod_cast hdeg.trans (ha.trans hc)
    change (Y.ncard : ℝ) ≤ 1.1 * X.ncard at hslow
    linarith only [hh,hslow]

/-- Every edge that is lost on deleting U is present in the induced
graph on its closed neighborhood, even if the neighborhood is taken
in a larger ambient graph. -/
lemma volume_step {G H : SimpleGraph V} (hsub : H ≤ G) {U Z : Set V} (hu : U ⊆ Z) :
    volume H Z ≤ volume H (Z \ U) + volume H (step G Z U) := by
  have hb : U ⊆ step G Z U := fun _ hx ↦ ⟨hu hx,.inl hx⟩
  have he : arcs H U (Z \ U) = arcs H U (step G Z U \ U) := by
    refine sum_congr rfl fun x hx ↦ ?_
    have heq : H.neighborSet x ∩ (Z \ U) = H.neighborSet x ∩ (step G Z U \ U) := by
      ext y
      constructor
      · rintro ⟨hxy,hy,hy'⟩
        exact ⟨hxy,⟨hy,.inr ⟨x,Set.mem_toFinset.mp hx,hsub hxy⟩⟩,hy'⟩
      · rintro ⟨hxy,hy,hy'⟩
        exact ⟨hxy,hy.1,hy'⟩
    rw [heq]
  rw [volume_split H hu,volume_split H hb,he]
  omega

end Chvatal.V49.Switch

end

/- Chvatal.V49.Switch.ExpansionBase -/
section

/-!
# Comparing the density penalties in a switch patch

A common normalizing factor would cancel in every density comparison.
We leave it out of psi. The ratio between any two relevant penalties
is bounded by the exponential of 6.25.
-/

namespace Chvatal.V49.Switch

open Real

variable {W a B : ℝ}

lemma phi_pos (a : ℝ) : 0 < phi a := lt_min (by norm_num) (exp_pos _)

lemma phi_le (a : ℝ) : phi a ≤ 1 := min_le_left _ _

lemma phi_anti (ha : 0 < a) (hB : a ≤ B) : phi B ≤ phi a := by
  refine min_le_min le_rfl (exp_le_exp.mpr ?_)
  linarith only [log_le_log ha hB]

lemma phi_formula (ha : 2000000 ≤ a) : phi a = exp ((log 2000000 - log a)/6) := by
  refine min_eq_right ?_
  rw [← exp_zero,exp_le_exp]
  linarith only [log_le_log (by norm_num) ha]

lemma phi_scale (ha : 2000000 ≤ a) (hB : a ≤ B) :
    phi B = phi a * exp (-((log B - log a)/6)) := by
  rw [phi_formula (ha.trans hB),phi_formula ha,← exp_add]
  congr 1
  ring

lemma psi_pos (W a : ℝ) : 0 < psi W a := exp_pos _

lemma psi_mono (hW : 0 < W) (ha : 0 < a) (hB : a ≤ B) : psi W a ≤ psi W B := by
  apply exp_le_exp.mpr
  apply sub_le_sub
  · exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (log_le_log ha hB) (by norm_num)) hW.le
  · exact mul_le_mul_of_nonneg_left (phi_anti ha hB) (by norm_num)

private lemma exp_penalty : exp 6.25 ≤ 550 := by
  have hh : exp 0.625 ≤ 1.87 := by
    refine le_trans (Real.exp_bound' (by norm_num) (by norm_num) (by decide : 0 < 7)) ?_
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have hu := pow_le_pow_left₀ (exp_pos _).le hh 10
  rw [← exp_nat_mul,show ↑(10:ℕ)*(0.625:ℝ) = 6.25 by norm_num] at hu
  exact hu.trans (by norm_num)

lemma psi_ratio (hW : 0 < W) (ha : 1 ≤ a) (_hB : a ≤ B) (hl : log B ≤ W) :
    psi W B ≤ 550 * psi W a := by
  have ha' : 0 ≤ 4.25*log a/W := div_nonneg
    (mul_nonneg (by norm_num) (log_nonneg ha)) hW.le
  have hb : 4.25*log B/W ≤ 4.25 :=
    (div_le_iff₀ hW).mpr (mul_le_mul_of_nonneg_left hl (by norm_num))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right exp_penalty (psi_pos W a).le)
  unfold psi
  rw [← exp_add,exp_le_exp]
  linarith only [ha',hb,phi_le a,phi_pos B]

end Chvatal.V49.Switch

end

/- Chvatal.V49.Switch.DensityPeak -/
section

/-!
# Maximizing the penalized average degree

Maximize the ratio of the average degree to psi among the nonempty
induced subgraphs of the bipartite graph. Comparing with the whole
graph supplies the absolute density bound. Deleting subsets then
compares their sizes with those of their closed neighborhoods.
-/

namespace Chvatal.V49.Switch

open SimpleGraph MakeSwitch

noncomputable section

variable {V : Type*} [Fintype V] {W : ℝ} {Y Z U : Set V} {H G : SimpleGraph V}

def ratio (W : ℝ) (H : SimpleGraph V) (X : Set V) : ℝ :=
  volume H X / ((X.ncard : ℝ)*psi W X.ncard)

lemma ratio_nonneg (W : ℝ) (H : SimpleGraph V) (X : Set V) :
    0 ≤ ratio W H X :=
  div_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (psi_pos ..).le)

lemma ratio_eq (W : ℝ) (H : SimpleGraph V) (X : Set V) :
    (volume H X : ℝ) = ratio W H X * X.ncard * psi W X.ncard := by
  classical
  rcases X.eq_empty_or_nonempty with he | hn
  · simp [he,volume,arcs]
  have hc : 0 < (X.ncard : ℝ) := by
    exact_mod_cast (Set.ncard_pos (Set.toFinite _)).mpr hn
  rw [ratio,mul_assoc,div_mul_cancel₀ _ (mul_pos hc (psi_pos ..)).ne']

structure Peak (W : ℝ) (H : SimpleGraph V) (Z : Set V) : Prop where
  hi : 2*((fan:ℝ)+6) ≤ ratio W H Z * psi W Z.ncard
  max : ∀ X ⊆ Z, (volume H X : ℝ) ≤ ratio W H Z * X.ncard * psi W X.ncard

lemma exists_peak (hW : 0 < W) (hn : Real.log (Fintype.card V) ≤ W)
    (hy : Y.Nonempty) (hd : (10:ℝ)^10 * Y.ncard ≤ 2.2 * volume H Y) :
    ∃ Z ⊆ Y, Z.Nonempty ∧ Peak W H Z := by
  classical
  let S := {Z : Set V | Z ⊆ Y ∧ Z.Nonempty}
  obtain ⟨Z,⟨hZ,hz⟩,hmax⟩ := Set.Finite.exists_maximalFor
    (ratio W H) S (Set.toFinite _) ⟨Y,Set.Subset.rfl,hy⟩
  have maxbound (X) (hx : X ⊆ Y) :
      (volume H X : ℝ) ≤ ratio W H Z * X.ncard * psi W X.ncard := by
    rcases X.eq_empty_or_nonempty with he | hn'
    · simp [he,volume,arcs]
    have hle : ratio W H X ≤ ratio W H Z := le_of_not_gt fun h ↦
      h.not_ge (hmax (show X ∈ S from ⟨hx,hn'⟩) h.le)
    rw [ratio_eq W H X]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _))
      (psi_pos ..).le
  refine ⟨Z,hZ,hz,?_,fun X hx ↦ maxbound X (hx.trans hZ)⟩
  have hp : (0 : ℝ) < Y.ncard := by exact_mod_cast (Set.ncard_pos (Set.toFinite _)).mpr hy
  have hsize : (Y.ncard : ℝ) ≤ Fintype.card V := by
    rw [← Nat.card_eq_fintype_card]
    exact_mod_cast Set.ncard_le_card _
  have hz' : (1:ℝ) ≤ Z.ncard := by
    exact_mod_cast (Set.ncard_pos (Set.toFinite _)).mpr hz
  have hcompare := psi_ratio hW hz' (Nat.cast_le.mpr (Set.ncard_le_ncard hZ))
    ((Real.log_le_log hp hsize).trans hn)
  have hc : (10:ℝ)^10 ≤ 2.2 * 550 * (ratio W H Z * psi W Z.ncard) := by
    apply le_of_mul_le_mul_right _ hp
    calc
      _ ≤ (2.2:ℝ) * volume H Y := hd
      _ ≤ 2.2 * (ratio W H Z * Y.ncard * (550 * psi W Z.ncard)) :=
        mul_le_mul_of_nonneg_left ((maxbound Y Set.Subset.rfl).trans
          (mul_le_mul_of_nonneg_left hcompare
            (mul_nonneg (ratio_nonneg ..) hp.le))) (by norm_num)
      _ = _ := by ring
  unfold fan
  push_cast
  linarith only [hc]

lemma Peak.upper (p : Peak W H Z) (hW : 0 < W) (hu : U ⊆ Z) :
    (volume H U : ℝ) ≤ ratio W H Z * U.ncard * psi W Z.ncard := by
  classical
  rcases U.eq_empty_or_nonempty with he | hn
  · simp [he,volume,arcs]
  have hp : (0:ℝ) < U.ncard := by exact_mod_cast (Set.ncard_pos (Set.toFinite _)).mpr hn
  exact (p.max U hu).trans (mul_le_mul_of_nonneg_left
    (psi_mono hW hp (Nat.cast_le.mpr (Set.ncard_le_ncard hu)))
    (mul_nonneg (ratio_nonneg ..) hp.le))

lemma Peak.degree (p : Peak W H Z) (hW : 0 < W) :
    MinNeighbors H Z (fan+6) := by
  intro x hx
  have hs : ((Z \ {x}).ncard : ℝ) + 1 = Z.ncard := by
    exact_mod_cast Set.ncard_sdiff_singleton_add_one hx
  have hv : (volume H Z : ℝ) = volume H (Z \ {x}) + 2 * (H.neighborSet x ∩ Z).ncard := by
    exact_mod_cast volume_delete H hx
  have hu := p.upper hW (show Z \ {x} ⊆ Z from Set.sdiff_subset)
  have he := ratio_eq W H Z
  nth_rw 1 [← hs] at he
  have hd : (fan:ℝ)+6 ≤ (H.neighborSet x ∩ Z).ncard := by
    linarith only [p.hi,he,hv,hu]
  exact_mod_cast hd

lemma Peak.growth (p : Peak W H Z) (hW : 0 < W) (hsub : H ≤ G) (hu : U ⊆ Z) :
    (U.ncard:ℝ)*psi W Z.ncard ≤ (step G Z U).ncard * psi W (step G Z U).ncard := by
  have hpos : 0 < ratio W H Z := by
    have hi := p.hi
    by_contra! h
    linarith only [hi,mul_nonpos_of_nonpos_of_nonneg h (psi_pos W Z.ncard).le,
      Nat.cast_nonneg (α := ℝ) fan]
  have hv : (volume H Z : ℝ) ≤ volume H (Z \ U) + (volume H (step G Z U) : ℝ) := by
    exact_mod_cast volume_step hsub hu
  have hs : ((Z \ U).ncard : ℝ) + U.ncard = Z.ncard := by
    exact_mod_cast Set.ncard_sdiff_add_ncard_of_subset hu
  have he := ratio_eq W H Z
  nth_rw 1 [← hs] at he
  have h₁ := p.upper hW (show Z \ U ⊆ Z from Set.sdiff_subset)
  have h₂ := p.max (step G Z U) (fun _ hx ↦ hx.1)
  apply le_of_mul_le_mul_left _ hpos
  linarith only [h₁,h₂,he,hv]

end

end Chvatal.V49.Switch

end

/- Chvatal.V49.Switch.Density -/
section

/-!
# Extracting the switch patch

The selected subgraph remains bipartite after restriction. Searches
can use the entire ambient graph, while the initial minimum degree
and two-coloring concern the selected subgraph.
-/

namespace Chvatal.V49.Switch

open MakeSwitch

variable {V : Type*} [Fintype V] {W : ℝ}

theorem density (G : SimpleGraph V) (v : V) (hW : 10^10 ≤ W)
    (hn : Real.log (Fintype.card V) ≤ W)
    (hd : ∀ x, 10^10 ≤ (G.neighborSet x).ncard) :
    ∃ (H : SimpleGraph V) (Z : Set V) (color : V → Bool),
      H ≤ G ∧ (∀ ⦃x y⦄, H.Adj x y → x ∈ Z) ∧ (∀ ⦃x y⦄, H.Adj x y → color x ≠ color y) ∧
      Z.Nonempty ∧ MinNeighbors H Z (fan+6) ∧
      (∀ z ∈ Z, ∃ p : G.Walk v z, p.length ≤ ⌈12*W⌉₊) ∧
      ∀ U ⊆ Z, 0 < U.ncard →
        (U.ncard:ℝ) * psi W Z.ncard ≤ ((step G Z U).ncard : ℝ) * psi W (step G Z U).ncard := by
  have hw : 0 < W := lt_of_lt_of_le (by norm_num) hW
  obtain ⟨Y,c,hy,near,dense⟩ := dense_cut G v hw hn hd
  obtain ⟨Z,hZ,hz,peak⟩ := exists_peak hw hn hy dense
  refine ⟨withinSet (crossing G c) Z,Z,c,fun _ _ h ↦ h.1.1,fun _ _ h ↦ h.2.1,
    fun _ _ h ↦ h.1.2,hz,?_,fun _ h ↦ near (hZ h),?_⟩
  · intro x hx
    rw [withinSet_neighbors _ hx]
    exact peak.degree hw x hx
  · intro U hu _
    exact peak.growth hw (fun _ _ h ↦ h.1) hu

end Chvatal.V49.Switch

end

/- Chvatal.V49.Switch.Expansion -/
section

/-!
# Logarithmic growth in a switch patch

We bound the exponential penalty by its tangent at the origin. A
second tangent estimate at the larger scale gives a lower bound for
the gain from the penalty as the set expands.
-/

namespace Chvatal.V49.Switch

open Real

private lemma log_two_lower : 0.69 ≤ log 2 := by
  apply (Real.le_log_iff_exp_le (by norm_num : (0:ℝ) < 2)).mpr
  refine le_trans (Real.exp_bound' (by norm_num) (by norm_num) (by decide : 0 < 7)) ?_
  norm_num [Finset.sum_range_succ,Nat.factorial]

private lemma rate_y {W y : ℝ} (hW : 10^10 ≤ W) (hy0 : 0.69 ≤ y) (hy : y ≤ W) :
    1.3*y/W + 0.19 ≤ 2*(1-exp (-(y/6))) := by
  have hw : 0 < W := by linarith only [hW]
  have hd : 0 < 6+y := by linarith only [hy0]
  calc
    _ ≤ 2*y/(6+y) := by
      by_cases h : y ≤ 60
      · have he : 1.3*y/W ≤ 0.01 := (div_le_iff₀ hw).mpr (by linarith only [hW,h])
        exact le_trans (b := 0.2) (by linarith only [he])
          ((le_div_iff₀ hd).mpr (by linarith only [hy0]))
      · have he : 1.3*y/W ≤ 1.3 := (div_le_iff₀ hw).mpr (by linarith only [hy])
        exact le_trans (b := 1.5) (by linarith only [he])
          ((le_div_iff₀ hd).mpr (by linarith only [h]))
    _ ≤ _ := by
      rw [div_le_iff₀ hd]
      have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (y/6)) (exp_pos (-(y/6))).le
      rw [← exp_add,add_neg_cancel,exp_zero] at he
      linarith only [he]

private lemma rate_xy {W x y p : ℝ} (hW : 10^10 ≤ W) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hx : 0 ≤ x) (hy0 : 0.69 ≤ y) (hy : y ≤ W)
    (h : 4.25*y/W + 2*p*(exp (-(x/6))-exp (-(y/6))) ≤ x + 4.25*x/W) :
    3.9*y/W + 0.14*p ≤ x := by
  have hw : 0 < W := by linarith only [hW]
  have hy' : 0 ≤ y := by linarith only [hy0]
  have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(x/6))) hp
  have hg := mul_le_mul_of_nonneg_left (rate_y hW hy0 hy) hp
  have hc : 4.25*x/W ≤ 0.001*x := (div_le_iff₀ hw).mpr
    (by linarith only [hx,mul_le_mul_of_nonneg_right hW hx])
  have h1 : 4.25*y/W + p*(1.3*y/W)+0.19*p ≤ (1.001+p/3)*x := by
    linarith only [he,hg,h,hc]
  have h2 : (1.001+p/3)*(3.9*y/W + 0.14*p) ≤ 4.25*y/W+p*(1.3*y/W)+0.19*p := by
    simp only [div_eq_mul_inv]
    linarith only [mul_le_mul_of_nonneg_left hp' hp,hp,mul_nonneg hy' (inv_nonneg.mpr hw.le)]
  exact le_of_mul_le_mul_left (h2.trans h1) (by positivity)

theorem log_growth {W a B m : ℝ} (hW : 10^10 ≤ W) (ha : 2000000 ≤ a)
    (hm : 2*a ≤ m) (hB : a ≤ B) (hBm : B ≤ m) (hl : Real.log m ≤ W)
    (hc : a * psi W m ≤ B * psi W B) :
    3.9 * (Real.log m - Real.log a)/W + 0.14 * phi a ≤ Real.log B - Real.log a := by
  have ha' : 0 < a := by linarith only [ha]
  have hb' := ha'.trans_le hB
  have hma : a ≤ m := hB.trans hBm
  have hy : 0.69 ≤ log m - log a := by
    have hh := log_le_log (by positivity : 0 < 2*a) hm
    rw [log_mul (by norm_num) ha'.ne'] at hh
    linarith only [hh,log_two_lower]
  have hh := Real.log_le_log (mul_pos ha' (psi_pos W m)) hc
  rw [log_mul ha'.ne' (psi_pos W m).ne',log_mul hb'.ne' (psi_pos W B).ne'] at hh
  unfold psi at hh
  rw [log_exp,log_exp,phi_scale ha hB,phi_scale ha hma] at hh
  refine rate_xy hW (phi_pos a).le (phi_le a) (sub_nonneg.mpr (log_le_log ha' hB)) hy ?_ ?_
  · linarith only [hl,log_nonneg (by linarith only [ha] : 1 ≤ a)]
  · simp only [div_eq_mul_inv] at hh ⊢
    linarith only [hh]

end Chvatal.V49.Switch

end

/- Chvatal.V49.Switch.One -/
section

/-!
# A switch and its access at the numerical level bounds

Both searches start from a half of a leaf set. They reach more than
half the same patch, hence meet. The collision estimate makes the paths
for different pairs disjoint. The radius and the number of search steps
are bounded in terms of the level, indexed here from zero.
-/

namespace Chvatal.V49.Switch

open SimpleGraph MakeSwitch Real

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {Z : Set V} {i h n g : ℕ}

lemma ample (hl : log Z.ncard ≤ W i) (hg : g ≤ 4*h+4)
    (peak : ∀ U ⊆ Z, 0 < U.ncard →
      (U.ncard:ℝ) * psi (W i) Z.ncard ≤ ((step G Z U).ncard:ℝ) * psi (W i) (step G Z U).ncard)
    (hw : 0 < W i) (H : Before (W i) Z.ncard h n) :
    (schedule (W i) Z.ncard h n hw H).Ample G Z g h := by
  intro j hj U hu he
  change j < n at hj
  change U.ncard = size (W i) Z.ncard h j at he
  have H' := H.mono hj.le
  have ha : 2000000 ≤ U.ncard := he.symm ▸ (base_large h).trans (progress hw H').1
  have hp : 0 < U.ncard := lt_of_lt_of_le (by decide) ha
  have hm : 2*U.ncard ≤ Z.ncard := by rw [he]; exact H j hj
  have h₁ : U.ncard ≤ (step G Z U).ncard :=
    Set.ncard_le_ncard (fun _ hx ↦ ⟨hu hx,.inl hx⟩)
  have h₂ : (step G Z U).ncard ≤ Z.ncard := Set.ncard_le_ncard (fun _ hx ↦ hx.1)
  have hs : (2000000:ℝ) ≤ U.ncard := by exact_mod_cast ha
  have hexp := log_growth (W_large i) hs (by exact_mod_cast hm)
    (Nat.cast_le.mpr h₁) (Nat.cast_le.mpr h₂) hl (peak U hu hp)
  rw [phi_z hs] at hexp
  have hc := next_room hw H' hg he hm (hp.trans_le h₁) hexp
  rw [he] at hc
  exact hc

set_option maxHeartbeats 800000 in
theorem one (i : ℕ) (G : SimpleGraph V) (v : V)
    (hu : Fintype.card V ≤ Quant.height (i+1))
    (hd : ∀ x, 10^10 ≤ (G.neighborSet x).ncard) :
    ∃ S : AccessedSwitch G v, S.vertices.ncard ≤ budget i := by
  have hn := Fintype.card_pos_iff.mpr (show Nonempty V from ⟨v⟩)
  have hl := log_height i hn hu
  obtain ⟨F,Z,c,sub,inside,color,hz,hdeg,near,peak⟩ := density G v (W_large i) hl hd
  have hm : 0 < Z.ncard := (Set.ncard_pos (Set.toFinite _)).mpr hz
  have hz' : Z.ncard ≤ Fintype.card V := (Set.ncard_le_card Z).trans (by simp)
  have hl' : log Z.ncard ≤ W i :=
    (log_le_log (by positivity) (Nat.cast_le.mpr hz')).trans hl
  have hw : 0 < W i := lt_of_lt_of_le (by norm_num) (W_large i)
  obtain ⟨a,m,C,A,R,hg,hC,hZ,hA,hgeo,hac⟩ := Switch.patch_cycle sub inside c color hz
    (hdeg.mono (by decide : fan + 1 ≤ fan + 6)) (radius_large i hm hl') near
  have hr := R.length
  by_cases h4 : C.length = 4
  · obtain ⟨S,_,_,hs⟩ := of_four_cycle (R.cycle.mapLe sub)
      (by rw [Walk.length_mapLe,h4]) (A.isPath_of_length_eq_dist hgeo)
      (by simpa using hac)
    exact ⟨S,hs.trans ((Nat.add_le_add_right hA 4).trans
      ((Nat.le_add_right _ _).trans (within i)))⟩
  let h := (C.length-2)/4
  have hh : 1 ≤ h := by unfold h; omega
  have hshort : 4*h < C.length := by unfold h; omega
  have hlong : C.length ≤ 4*h+4 := by unfold h; omega
  obtain ⟨j,hj,H,hbig⟩ := stop hw hm hl' (decay i) h
  obtain ⟨δ,hδ,he,hc⟩ := collision (m := m) hh (by omega)
  let B := schedule (W i) Z.ncard h j hw H
  have hinit : B.size 0 + B.discard 0 ≤ fan ^ h := start hh
  have hlarge : Z.ncard < 2 * B.size B.steps := hbig
  obtain ⟨S,hs⟩ := Switch.of_ample sub R hg hZ hdeg hgeo hac hh hshort B hinit hlarge
    (Switch.ample hl' hlong peak hw H) (pow_pos (eps_pos h) 2) hδ (search_cost hw H) he hc
  have hsteps : B.steps ≤ rounds i := hj
  exact ⟨S,hs.trans ((Nat.add_le_add (Nat.add_le_add_right hA 4)
    (Nat.mul_le_mul (by omega) (by omega))).trans (within i))⟩

end Chvatal.V49.Switch

end
