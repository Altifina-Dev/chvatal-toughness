import Chvatal.LocalLemma.Specifications

/-!
# Opposite monotonicity on the variables used by a test

For the center selection in Section 8.4 we can test the entire weighted
sum directly. Its upper tail and the close-pair tests are all increasing
events. Harris's inequality lets us omit their mutual dependencies.
This version only requires opposite monotonicity on the variables of the
increasing test, because other tests can depend on extra variables.
-/

noncomputable section

namespace Chvatal.LocalLemma

open Finset
open scoped Classical

variable {J : Type*}

def DecreasingOn (S : Finset J) (B : Set (J → Bool)) : Prop :=
  ∀ u v, u ≤ v → (∀ j, j ∉ S → u j = v j) → v ∈ B → u ∈ B

def Increasing (A : Set (J → Bool)) : Prop :=
  ∀ u v, u ≤ v → u ∈ A → v ∈ A

namespace ProductLaw

variable [Fintype J] [DecidableEq J] (D : ProductLaw (fun _ : J => Bool))

private def fixAt (j : J) (b : Bool) (A : Set (J → Bool)) : Set (J → Bool) :=
  {u | Function.update u j b ∈ A}

private theorem split_bool (j : J) (A : Set (J → Bool)) :
    D.law.prob A = D.mass j false * D.law.prob (fixAt j false A) +
      D.mass j true * D.law.prob (fixAt j true A) := by
  let C (b : Bool) : Set (J → Bool) := prescribed {j} (fun _ => b)
  have hc (b : Bool) : A ∩ C b = C b ∩ fixAt j b A := by
    ext u
    by_cases h : u j = b
    · have he : Function.update u j b = u := by rw [← h, Function.update_eq_self]
      simp [C, prescribed, fixAt, h, he]
    · simp [C, prescribed, h]
  have hdis (b : Bool) : Depends (fixAt j b A) (univ.erase j) := by
    intro u v huv
    have hu : Function.update u j b = Function.update v j b := by
      funext i
      by_cases hi : i = j
      · simp [hi]
      · simp [hi, huv i (mem_erase.mpr ⟨hi, mem_univ _⟩)]
    simp [fixAt, hu]
  have hprob (b : Bool) :
      D.law.prob (A ∩ C b) = D.mass j b * D.law.prob (fixAt j b A) := by
    rw [hc, D.independent (prescribed_depends {j} (fun _ => b)) (hdis b) (by simp)]
    simp [D.prob_prescribed]
  have he : A \ C true = A ∩ C false := by
    ext u
    simp [C, prescribed]
  have hh := D.law.split A (C true)
  rw [he, hprob, hprob] at hh
  linarith

omit [Fintype J] in
private theorem update_mono {u v : J → Bool} (h : u ≤ v) (j : J) {a b : Bool} (hab : a ≤ b) :
    Function.update u j a ≤ Function.update v j b := by
  intro i
  by_cases hi : i = j
  · simpa [hi] using hab
  · simpa [hi] using h i

private theorem average {p q a b c d : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : p + q = 1)
    (hab : a ≤ b) (hdc : d ≤ c) :
    p * (a * c) + q * (b * d) ≤ (p * a + q * b) * (p * c + q * d) := by
  have hh := mul_nonneg (mul_nonneg hp hq) (mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hdc))
  calc
    _ = (p + q) * (p * (a * c) + q * (b * d)) := by rw [hs, one_mul]
    _ ≤ _ := by linarith only [hh]

theorem harris {S : Finset J} {A B : Set (J → Bool)}
    (h : Depends A S) (ha : Increasing A) (hb : DecreasingOn S B) :
    D.law.prob (B ∩ A) ≤ D.law.prob A * D.law.prob B := by
  induction S using Finset.induction_on generalizing A B with
  | empty =>
    have hh : Depends B univ :=
      fun u v huv => by rw [show u = v from funext (fun i => huv i (mem_univ _))]
    rw [Set.inter_comm, D.independent h hh (by simp)]
  | @insert j S hj ih =>
    have hs (b : Bool) : Depends (fixAt j b A) S := by
      intro u v huv
      apply h
      intro i hi
      by_cases he : i = j
      · simp [he]
      · simp [he, huv i ((mem_insert.mp hi).resolve_left he)]
    have ha' (b : Bool) : Increasing (fixAt j b A) :=
      fun _ _ huv => ha _ _ (update_mono huv j le_rfl)
    have hb' (b : Bool) : DecreasingOn S (fixAt j b B) := by
      intro u v huv hdiff
      refine hb _ _ (update_mono huv j le_rfl) ?_
      intro i hi
      have hh := not_or.mp (mt mem_insert.mpr hi)
      simp [hh.1, hdiff i hh.2]
    have hi (b : Bool) : D.law.prob (fixAt j b (B ∩ A)) ≤
        D.law.prob (fixAt j b A) * D.law.prob (fixAt j b B) :=
      ih (hs b) (ha' b) (hb' b)
    have hua : fixAt j false A ⊆ fixAt j true A :=
      fun _ => ha _ _ (update_mono le_rfl j (by decide : false ≤ true))
    have hub : fixAt j true B ⊆ fixAt j false B := by
      intro u
      refine hb _ _ (update_mono le_rfl j (by decide : false ≤ true)) ?_
      intro i hi
      simp [(not_or.mp (mt mem_insert.mpr hi)).1]
    rw [D.split_bool j (B ∩ A), D.split_bool j A, D.split_bool j B]
    refine (add_le_add (mul_le_mul_of_nonneg_left (hi false) (D.nonneg _ _))
      (mul_le_mul_of_nonneg_left (hi true) (D.nonneg _ _))).trans ?_
    apply average (D.nonneg _ _) (D.nonneg _ _) _ (D.law.mono hua) (D.law.mono hub)
    simpa [Fintype.sum_bool, add_comm] using D.total j

end ProductLaw

end Chvatal.LocalLemma
