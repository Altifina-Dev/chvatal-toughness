import Chvatal.V49.Classes
import Chvatal.V49.Modules.Paths

/-!
# Module construction with a prescribed edge

The two marked vertices lie in the first region. We omit them
from the colors used by the reserved trees, then force their edge
on a path in every admissible remainder. All parameters are fixed
before the graph or the marked edge is specified.
-/

namespace Chvatal.V49

open Finset SimpleGraph Modules ShortTrees Join.Sample Modules.Probabilities
open scoped Classical

noncomputable section

universe u

theorem construction :
    ∃ ξ : ℝ, 0 < ξ ∧ ∀ k : ℕ, 18 ≤ k →
    ∃ c : ℝ, 0 < c ∧ ∀ d C t : ℕ, 2 * (9 + 10^7*d) ≤ k → 2 ≤ C →
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ beta k / 1000 ∧
    ∀ γ : ℝ, 0 < γ → γ < γ₀ → ∃ f₀ : ℕ, ∀ f : ℕ, f₀ ≤ f → Even f →
    ∀ q : ℕ, ∃ t₀ : ℕ, 0 < t₀ ∧ ∀ a : ℕ, t₀ ≤ a →
      ∀ {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V},
        Tough G a → 2*a+1 ≤ Nat.card V →
          ∀ {x y : V}, G.Adj x y → ∃ D : Construction G d k C t f q γ ξ c, Marked D x y := by
  obtain ⟨n,Q',s,ℓ,ha,hs,hℓ⟩ := V49.tree_constants.{u}
  have hn := base_pos n
  refine ⟨base n / 8000,by positivity,?_⟩
  intro k hk
  let p : ℝ := 1 / (4 * k)
  have hk' : (18:ℝ) ≤ k := by exact_mod_cast hk
  have hp : 0 < p := by unfold p; positivity
  have hp' : 5*p ≤ 1/2 := by
    unfold p
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  let e := max ℓ 80
  obtain ⟨m,_,hm,c₁,c₂,_,hc,h⟩ := V49.layouts.{u} hp hp' e 1
  refine ⟨c₂,hc,?_⟩
  intro d C t hd hC
  obtain ⟨g,T,hZ⟩ := shade_threshold.{u} hd t
  obtain ⟨γ₀,hγ,hγ',hcut⟩ := gamma_cut (m := m+g) (k := k) (by omega) (by omega)
  refine ⟨γ₀,hγ,hγ',?_⟩
  intro γ hg hg'
  have hu := hcut γ hg hg'
  have hpos : (0:ℝ) < 1/k := by positivity
  obtain ⟨f₀,hf₀⟩ := factor_threshold hg (m+g) ℓ ((n+1)*s) hpos
  refine ⟨f₀,?_⟩
  intro f hf he q
  obtain ⟨hf',hl,hmin,hlo,hhi,hrep⟩ := hf₀ f hf
  let b := ⌈γ*f⌉₊
  obtain ⟨hmb,hbf,hload,hbud,hbud'⟩ := rounded_length (b := b) (by omega) hg hlo hu hhi rfl
  have hload' : 4000*b*m ≤ f := (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)).trans hload
  obtain ⟨r,hr,t₀,ht,hG⟩ := h f b he (by omega) hbf hload' hbud (fourth_budget hl).2
    q (Q'+1) (100*T) 1 (by omega)
  refine ⟨t₀,ht,?_⟩
  intro a ha' V _ _ G htough horder x y hxy
  have hV : 0 < Fintype.card V := by rw [Nat.card_eq_fintype_card] at horder; omega
  let : Nonempty V := Fintype.card_pos_iff.mp hV
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,_⟩ := hr
  have hspec := level_spec hf' (Nat.card V)
  obtain ⟨L,hx,hy,hgood⟩ := hG a ha' htough horder (height f) (lastLevel hf' (Nat.card V)) hspec.1 hspec.2 x y
  have hne := L.modules_nonempty hspec.1 hspec.2
  let : Nonempty ↥L.modules := hne.to_subtype
  obtain ⟨Z,hz⟩ := hZ (r := r) (by rw [h8]; omega) (by rwa [h8,h9]) h10 L
  let u : L.EVertex := ⟨x,hx⟩
  let v : L.EVertex := ⟨y,hy⟩
  let M : Finset L.EVertex := {u,v}
  have hm : M.card ≤ 2 := (card_insert_le _ _).trans (by simp)
  obtain ⟨Y,hY,hM⟩ := V49.classes L hgood M hm (masses n) hℓ (by rw [h5]; exact le_max_left _ _)
    (by rw [h5]; exact le_max_right _ _) (by rwa [h9])
    (by rw [h9]; exact (fourth_budget hl).1) (.inr false) rfl
  have hrep' : (((n+1)*s : ℕ) : ℝ) ≤ weight d k (named 8) * r.f / 4 := by
    rw [h9]
    exact hrep
  obtain ⟨A,hfresh⟩ := V49.prepare (b := side false) (c := side true) (d := named 8)
    hz (probabilities hd) rfl rfl (by simp [side]) (by simp [side,named,small])
    (by simp [side,named,small]) hY ha (by rw [h7]) (by rw [h9]; omega)
    M hm hM hs hrep'
  obtain ⟨D,hP,hMarked,hF⟩ := V49.trees_and_paths A hxy
    (hfresh u (by simp [M])) (hfresh v (by simp [M]))
  exact ⟨⟨hf',hd,r,h9,h8,h1,h3,h6,L,hne,module_sparse hf' hC hg (by linarith) h9 h8 L,
    Z,hz,D,hP,by rw [h9] at hF; exact hF⟩,hMarked⟩

end

end Chvatal.V49
