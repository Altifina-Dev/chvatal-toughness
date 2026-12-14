import Chvatal.Cuts.Stage
import Chvatal.Cuts.Seeds

/-! # The entire family of tests at one scale -/

namespace Chvatal.Cuts

open SimpleGraph Finset Groups
open scoped Classical

variable {V : Type*} [Finite V] [DecidableEq V] {G T : SimpleGraph V}
    {r a L : ℕ} {t θ K : ℝ}

lemma width (hθ : 0 < θ) (hl : 2/θ * 12 ≤ L) (ha : 0 < a) :
    (2/θ)^a * (2 + a * Real.log a) ≤ ((L^a : ℕ) : ℝ) := by
  have ha' : (1:ℝ) ≤ a := by exact_mod_cast ha
  have hx : (a:ℝ) ≤ 2^a := by exact_mod_cast (Nat.lt_two_pow_self (n := a)).le
  have he : 2 + a * Real.log a ≤ (12:ℝ)^a := calc
    _ ≤ 3 * ((a:ℝ)*a) := by
      nlinarith [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
        (by positivity : 0 < (a:ℝ))) (Nat.cast_nonneg a)]
    _ ≤ (3:ℝ)^a * (2^a * 2^a) := by
      have hh : (3:ℝ) ≤ 3^a := by
        simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) ha
      gcongr
    _ = _ := by rw [← mul_pow,← mul_pow]; norm_num
  rw [Nat.cast_pow]
  exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (2/θ)^a)).trans
    (by rw [← mul_pow]; gcongr)

noncomputable def base (r : ℕ) : ℝ := 10^16 * (r:ℝ)^2

structure Plan (G T : SimpleGraph V) (r L : ℕ) (t θ : ℝ)
    (F : Family V) (R : Lists V) (B : ℕ → Set V → Tests V) : Prop where
  generated : Generated T r r F R
  contain : ∀ a U, U ∈ F a → U ⊆ R a U
  tests : ∀ a U, U ∈ F a → Defence G T r (demand t U) (1+L^a*a) θ U (R a U) (B a U)
  freq : ∀ a, 0 < a → ∀ v, (#{U ∈ F a | v ∈ R a U} : ℝ) ≤ 2 * cap (base r) a

lemma select_lists (ht : T.Connected) (hs : Supply G r t)
    (hθ : 0 < θ) (hr : θ ≤ 1) (hl : 2/θ * 12 ≤ L) (hk : 0 < K)
    (a : ℕ) (F : Finset (Set V)) :
    ∃ (R : Set V → Set V) (B : Set V → Tests V),
      0 < a → (∀ U ∈ F, Eligible T r a U) →
      (∀ U ∈ F, ((R U).ncard:ℝ) ≤ 4*r*(a:ℝ)) ∧
      ((∀ v, (#{U ∈ F | v ∈ U}:ℝ) ≤ cap K a) →
        (∀ U ∈ F, U ⊆ R U ∧ Defence G T r (demand t U) (1+L^a*a) θ U (R U) (B U)) ∧
        ∀ v, (#{U ∈ F | v ∈ R U} : ℝ) ≤ 2 * cap K a) := by
  by_cases h : 0 < a ∧ (∀ U ∈ F, Eligible T r a U) ∧ ∀ v, (#{U ∈ F | v ∈ U}:ℝ) ≤ cap K a
  · have hm (v : V) : #{U ∈ F | v ∈ U} ≤ ⌊cap K a⌋₊ := Nat.le_floor (h.2.2 v)
    obtain ⟨R,B,hh,hf⟩ := prepare ht hs hθ hr (width hθ hl h.1) F h.2.1 hm
    refine ⟨R,B,fun _ _ ↦ ⟨fun U hu ↦ ?_,fun _ ↦ ⟨fun U hu ↦
      ⟨(hh U hu).1,(hh U hu).2.2⟩,fun v ↦ ?_⟩⟩⟩
    · exact_mod_cast (hh _ hu).2.1
    · have h' : (#{U ∈ F | v ∈ R U}:ℝ) ≤ 2 * (⌊cap K a⌋₊:ℝ) := by exact_mod_cast hf v
      exact h'.trans (mul_le_mul_of_nonneg_left (Nat.floor_le (cap_nonneg hk.le _)) (by norm_num))
  · exact ⟨fun _ ↦ ∅,fun _ ↦ ∅,fun ha hf ↦ ⟨fun _ _ ↦ by simp; positivity,
      fun hb ↦ (h ⟨ha,hf,hb⟩).elim⟩⟩

theorem plan (ht : T.Connected) (hs : Supply G r t) (hpos : 0 < r)
    (hθ : 0 < θ) (hr : θ ≤ 1) (hl : 2/θ * 12 ≤ L) :
    ∃ F R B, Plan G T r L t θ F R B := by
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hpos
  have hk : 0 < base r := by unfold base; positivity
  have hk' : 10^10 * (r:ℝ) ≤ base r := by unfold base; nlinarith
  choose pick tests hp using select_lists ht hs hθ hr hl hk
  obtain ⟨F,R,hg,he⟩ := stages r (Eligible T r) (fun _ U ↦ (T.induce U).Connected) pick
  have hf (a : ℕ) (U : Set V) (hu : U ∈ F a) := ((hg a U).mp hu).1
  have hc : Setup F R (base r) (4*r) 2 r := by
    refine ⟨hk,?_,by positivity,by norm_num,hpos,?_,?_,seeds hpos hk' hg⟩
    · unfold base
      nlinarith [sq_nonneg (r:ℝ)]
    · intro a ha U hu
      rw [he]
      exact (hp _ _ ha (hf a)).1 U hu
    · intro a ha hb v
      rw [he]
      exact ((hp _ _ ha (hf a)).2 hb).2 v
  have hx (a : ℕ) (U : Set V) (hu : U ∈ F a) :
      U ⊆ R a U ∧ Defence G T r (demand t U) (1+L^a*a) θ U (R a U) (tests a (F a) U) := by
    have ha : 0 < a := (hf _ _ hu).2.2 ▸ (hf _ _ hu).2.1
    rw [he]
    exact ((hp _ _ ha (hf a)).2 (count hc ha).groups).1 U hu
  exact ⟨F,R,fun a ↦ tests a (F a),hg,fun a U hu ↦ (hx a U hu).1,
    fun a U hu ↦ (hx a U hu).2,fun _ ha ↦ (count hc ha).uses⟩

end Chvatal.Cuts
