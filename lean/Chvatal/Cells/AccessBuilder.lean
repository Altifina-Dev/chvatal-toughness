import Chvatal.Cells.Private
import Chvatal.Cells.Screen
import Chvatal.Thinning.Scale

/-!
# Access to the private vertex set

Choose the arcs before the roots are known. Any later choice satisfying
the ball bound gives disjoint rooted trees in the host graph. All
vertices of each tree except its own root lie in the prescribed set.
-/

noncomputable section

namespace Chvatal.Cells

open Finset Filter Thinning SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] {g s f : ℕ} {F J : SimpleGraph V} {P : Set V}

def Access.Ready (M : Access V) (J : SimpleGraph V) (P : Set V) (g s : ℕ) : Prop :=
  (∀ x, ((M.step x).card : ℝ) ≤ (g : ℝ) ^ (1.000001 : ℝ)) ∧
  ∀ Q : Set V, Disjoint Q P →
    (∀ x, ((Q ∩ ↑(M.ball x (full g s))).ncard : ℝ) ≤ 2 * (s : ℝ) ^ (19.98 : ℝ)) →
    PrivateTrees J Q P ((s : ℝ) ^ (0.00000001 : ℝ))

theorem selected_access (hg : 4 ≤ g) (hg' : 6 ≤ (g : ℝ) ^ (0.00001 : ℝ))
    (hs : 1 ≤ s) (h : 2000 ≤ ell g s) (hle : F ≤ J)
    {u : Trial V Unit g → V}
    (hu : Selected F (fun _ : Unit => P) g (s ^ 100) u
      ((g : ℝ) ^ (1.000001 : ℝ) - 1) ((g : ℝ) ^ (0.00001 : ℝ))) :
    (Access.ofArcs Prod.fst u).Ready J P g s := by
  let M := Access.ofArcs Prod.fst u
  have hdeg := Access.ofArcs_degree Prod.fst u hu.2.1
  refine ⟨hdeg, fun Q hdis hroot => M.private_of_lists Prod.fst u hg hg' hs h hdeg
    (Access.arc_step Prod.fst u) (fun e => hle (hu.1 e).2) (fun e => (hu.1 e).1)
    ?_ ?_ hdis hroot⟩
  · intro y
    let j (t : Fin g) : Trial V Unit g := (y, (), t)
    have hi : Function.Injective j := by
      intro i k he
      exact (Prod.mk.inj (Prod.mk.inj he).2).2
    have hh : Set.range j ⊆ {e : Trial V Unit g | e.1 = y} := by
      rintro _ ⟨t, rfl⟩
      rfl
    have hc := Set.ncard_le_ncard hh
    rw [Set.ncard_range_of_injective hi, Nat.card_fin] at hc
    exact Nat.cast_le.mpr hc
  · intro X hX
    have he := hu.2.2 X hX
    rw [← Set.ncard_coe_finset] at he
    simpa only [coe_filter, mem_univ, true_and] using he

theorem private_access {β : ℝ} (hb : 0 < β) :
    ∀ᶠ g : ℕ in atTop, 1 < g ∧ ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, γ ≤ γ₀ →
    ∀ᶠ s : ℕ in atTop, ∀ {V : Type*} [Fintype V] {F J : SimpleGraph V} (P : Set V) (f : ℕ),
      F ≤ J → 0 < f → (∀ v, (F.neighborSet v).ncard ≤ f) →
      (∀ x, β * (f : ℝ) ≤ (P ∩ F.neighborSet x).ncard) →
      (∀ X : Set V, X.ncard ≤ s ^ 100 → ((F.induce X).edgeSet.ncard : ℝ) ≤ γ * f * X.ncard) →
      ∃ M : Access V, M.Ready J P g s := by
  obtain ⟨g₀, hg₀⟩ := thin hb
  filter_upwards [eventually_ge_atTop g₀, eventually_ge_atTop 4,
    eventually_power (show (0 : ℝ) ≤ 6 by norm_num) (show (0 : ℝ) < 0.00001 by norm_num)]
    with g h₀ hg hg'
  obtain ⟨γ₀, hγ₀, hthin⟩ := hg₀ g h₀
  refine ⟨by omega, γ₀, hγ₀, ?_⟩
  intro γ hγ
  filter_upwards [eventually_ge_atTop 1,
    Cuts.eventually_cast ((g : ℝ) ^ (2000 : ℝ))] with s hs hsg
  intro V _ F J P f hle hf hdeg hl hsp
  have hell : 2000 ≤ ell g s := by
    refine (Real.rpow_le_rpow_left_iff (show 1 < (g : ℝ) by exact_mod_cast
      (show 1 < g by omega))).mp ?_
    rwa [ell_power (show 1 < g by omega) hs]
  obtain ⟨u, hu⟩ := hthin γ hγ F (fun _ : Unit => P) f (s ^ 100) (by simp) hf hdeg
    (fun v _ => hl v) (fun X hX => by
      simpa only [Set.ncard_coe_finset] using hsp (↑X : Set V) (by simpa using hX))
  exact ⟨_, selected_access hg hg' hs hell hle hu⟩

end Chvatal.Cells
