import Chvatal.Cuts.CellStage

/-! # The whole family of groups at one scale in the cell problem -/

namespace Chvatal.Cuts

open Finset Groups
open scoped Classical

variable {V X : Type*} [Finite V] [Finite X] [DecidableEq V]
    {cell : V → X} {G : SimpleGraph V} {T : SimpleGraph X}
    {P B b r J : ℕ} {θ t K : ℝ}

noncomputable def cellBase (b r : ℕ) : ℝ := (b:ℝ)^6 * (r:ℝ)^2

structure CellPlan (G : SimpleGraph V) (T : SimpleGraph X) (cell : V → X)
    (b B P r J : ℕ) (t θ : ℝ)
    (F : Family X) (R : Lists X) (D : ℕ → Set X → Tests V) : Prop where
  generated : Generated T r (J*r) F R
  contain : ∀ a U, U ∈ F a → U ⊆ R a U
  tests : ∀ a U, U ∈ F a → Guard G T cell b B P r (demand t (cell ⁻¹' U))
    (b^a*a) θ U (R a U) (D a U)
  freq : ∀ a, 0 < a → ∀ v, (#{U ∈ F a | v ∈ R a U} : ℝ) ≤
    spread P B b * cap (cellBase b r) a

lemma select_cells (ht : T.Connected) (s : Sizes cell b B) (hs : CellSupply G cell r P t)
    (hθ : 0 < θ) (hr : θ ≤ 1) (hl : 2/θ * 12 ≤ b) (hk : 0 < K)
    (a : ℕ) (F : Finset (Set X)) :
    ∃ (R : Set X → Set X) (D : Set X → Tests V),
      0 < a → (∀ U ∈ F, Eligible T r a U) →
      (∀ U ∈ F, ((R U).ncard:ℝ) ≤ 2*spread P B b*r*(a:ℝ)) ∧
      ((∀ v, (#{U ∈ F | v ∈ U}:ℝ) ≤ cap K a) →
        (∀ U ∈ F, U ⊆ R U ∧ Guard G T cell b B P r (demand t (cell ⁻¹' U)) (b^a*a) θ U (R U) (D U)) ∧
        ∀ v, (#{U ∈ F | v ∈ R U} : ℝ) ≤ spread P B b * cap K a) := by
  by_cases h : 0 < a ∧ (∀ U ∈ F, Eligible T r a U) ∧ ∀ v, (#{U ∈ F | v ∈ U}:ℝ) ≤ cap K a
  · have hm (v : X) : #{U ∈ F | v ∈ U} ≤ ⌊cap K a⌋₊ := Nat.le_floor (h.2.2 v)
    obtain ⟨R,D,hh,hf⟩ := cell_stage ht s hs hθ hr (width hθ hl h.1) F h.2.1 hm
    refine ⟨R,D,fun _ _ ↦ ⟨fun U hu ↦ ?_,fun _ ↦ ⟨fun U hu ↦
      ⟨(hh U hu).1,(hh U hu).2.2⟩,fun v ↦ ?_⟩⟩⟩
    · exact_mod_cast (hh _ hu).2.1
    · have h' : (#{U ∈ F | v ∈ R U}:ℝ) ≤ spread P B b * (⌊cap K a⌋₊:ℝ) := by exact_mod_cast hf v
      exact h'.trans (mul_le_mul_of_nonneg_left (Nat.floor_le (cap_nonneg hk.le _)) (by positivity))
  · exact ⟨fun _ ↦ ∅,fun _ ↦ ∅,fun ha hf ↦ ⟨fun _ _ ↦ by simp; positivity,
      fun hb ↦ (h ⟨ha,hf,hb⟩).elim⟩⟩

theorem cell_plan (ht : T.Connected) (s : Sizes cell b B) (hs : CellSupply G cell r P t) (hpos : 0 < r)
    (hj : 0 < J) (hb : (10:ℝ)^10 ≤ (b:ℝ)^6)
    (hK : (10:ℝ)^10*2*(spread P B b:ℝ)^2*J ≤ (b:ℝ)^6)
    (hθ : 0 < θ) (hr : θ ≤ 1) (hl : 2/θ * 12 ≤ b) :
    ∃ F R D, CellPlan G T cell b B P r J t θ F R D := by
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hpos
  have hb' := s.pos
  have hk : 0 < cellBase b r := by unfold cellBase; positivity
  have hk' : 10^10 * (r:ℝ) ≤ cellBase b r := by
    unfold cellBase
    have hh : (r:ℝ) ≤ (r:ℝ)^2 := by nlinarith
    gcongr
  choose pick tests hp using select_cells ht s hs hθ hr hl hk
  obtain ⟨F,R,hg,he⟩ := stages (J*r) (Eligible T r) (fun _ U ↦ (T.induce U).Connected) pick
  have hf (a : ℕ) (U : Set X) (hu : U ∈ F a) := ((hg a U).mp hu).1
  have hc : Setup F R (cellBase b r) (2*spread P B b*r) (spread P B b) (J*r) := by
    refine ⟨hk,?_,by positivity,by positivity,Nat.mul_pos hj hpos,?_,?_,seeds hpos hk' hg⟩
    · rw [Nat.cast_mul]
      apply le_trans _ (mul_le_mul_of_nonneg_right hK (sq_nonneg (r:ℝ)))
      exact le_of_eq (by ring)
    · intro a ha U hu
      rw [he]
      exact (hp _ _ ha (hf a)).1 U hu
    · intro a ha hb v
      rw [he]
      exact ((hp _ _ ha (hf a)).2 hb).2 v
  have hx (a : ℕ) (U : Set X) (hu : U ∈ F a) :
      U ⊆ R a U ∧ Guard G T cell b B P r (demand t (cell ⁻¹' U)) (b^a*a) θ U (R a U) (tests a (F a) U) := by
    have ha : 0 < a := (hf _ _ hu).2.2 ▸ (hf _ _ hu).2.1
    rw [he]
    exact ((hp _ _ ha (hf a)).2 (count hc ha).groups).1 U hu
  exact ⟨F,R,fun a ↦ tests a (F a),hg,fun a U hu ↦ (hx a U hu).1,
    fun a U hu ↦ (hx a U hu).2,fun _ ha ↦ (count hc ha).uses⟩

end Chvatal.Cuts
