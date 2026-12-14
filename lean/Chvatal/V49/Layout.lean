import Chvatal.V49.Selection
import Chvatal.V49.Outer

namespace Chvatal.V49

open Finset SimpleGraph Modules ShortTrees Join.Sample
open scoped Classical

noncomputable section

universe u

variable {V : Type u} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {H : ℕ → ℕ} {l : ℕ} {r : Plan.{u}} {p : ℝ}

def GoodRows (L : Layout G H l r) : Prop :=
  ∀ x, r.f ≤ 3000 * (offers L.factor (L.E \ L.selected.image (inclusion L.E)) x).card

theorem layout {x y : V} (h : V49.FirstSelection G H r.b r.f l r.QE r.ρE x y)
    (hl : 1 ≤ l) (hn : Nat.card V ≤ H l)
    (ho : 2000 * (2*r.QE + 1) ≤ Nat.card V) :
    ∃ L : Layout G H l r, x ∈ L.E ∧ y ∈ L.E ∧ GoodRows L := by
  obtain ⟨A, F, K, E, ha, hc, hk, hs, hd, ht, he, hy, h₁, h₂, hx, hy'⟩ := h
  obtain ⟨D, hp⟩ := pack (ModuleSet G A l r.m₀ r.t) (↑E : Set V)ᶜ
  let B := ((↑E : Set V)ᶜ \ ⋃₀ D).toFinset
  have hb : (↑B : Set V) = (↑E : Set V)ᶜ \ ⋃₀ D := Set.coe_toFinset _
  have hbf : r.b ≤ r.f := (Nat.le_mul_of_pos_left _ (by decide : 0 < 4)).trans r.low
  have hch := module_lists ha (r.firstScale.pos.trans r.long) hc hl hn hy he hp
    ((Nat.succ_pos _).trans_le r.moduleOrder) hb.subset r.low r.load r.moduleLists
  have hE : 2*r.QE + 1 ≤ E.card := by
    rw [Nat.card_eq_fintype_card] at ho
    exact Nat.le_of_mul_le_mul_left (ho.trans h₁) (by decide)
  obtain ⟨M, U, hu, hgood⟩ := choose_outer r.outside ht hE hd (degree_first hd hbf hy) hch
  obtain ⟨L, Y, hw, hplus⟩ := choose_plus r.firstScale r.toPlus r.plusCut r.plusTough
    r.long hbf r.budget r.inside.even r.moduleFactor r.moduleOrder (firstBank_ok ha hk hd hbf) hp
  refine ⟨⟨A, ha, hc, K, hk, F, hs, hd, E, ⟨h₁,h₂⟩, hy, ht, he, D, hp, B, hb, M, U,
    hu, L, Y, hw, ?_⟩, hx, hy', hgood⟩
  intro i
  apply Classical.choice
  apply interior (hplus i) (hp.good _ i.property).2.2.1.2
  rw [Nat.card_coe_set_eq]
  exact (hp.good _ i.property).2.2.1.1

theorem layout_threshold (r : Plan.{u}) (hfirst :
    ∀ Q ρ : ℕ, 0 < Q → ∃ t₀ : ℕ, 0 < t₀ ∧ ∀ t : ℕ, t₀ ≤ t →
      ∀ {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V},
        Tough G t → 2 * t + 1 ≤ Nat.card V →
        ∀ H l x y, V49.FirstSelection G H r.b r.f l Q ρ x y) :
    ∃ t₀ : ℕ, 0 < t₀ ∧ ∀ t : ℕ, t₀ ≤ t →
      ∀ {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V},
        Tough G t → 2 * t + 1 ≤ Nat.card V →
        ∀ H l, 1 ≤ l → Nat.card V ≤ H l → ∀ x y : V,
          ∃ L : Layout G H l r, x ∈ L.E ∧ y ∈ L.E ∧ GoodRows L := by
  have hp := r.outside.factor
  have hpos : 0 < r.QE := by
    have := r.factor_positive
    omega
  obtain ⟨t₁, ht, hh⟩ := hfirst r.QE r.ρE hpos
  refine ⟨max t₁ (2000*(2*r.QE+1)), ht.trans_le (le_max_left _ _), ?_⟩
  intro t hh' V _ _ G hg hn H l hl hsize x y
  exact V49.layout (hh _ ((le_max_left _ _).trans hh') hg hn H l x y) hl hsize (by omega)

/-- The factor degree, density scale and lower bounds on core
toughness and order precede the final toughness threshold. -/
theorem layouts (hp : 0 < p) (hcap : 5*p ≤ 1/2) (e m₁ : ℕ) :
    ∃ m : ℕ, m₁ ≤ m ∧ 1 ≤ m ∧ ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ f b : ℕ, Even f → m ≤ b → 4*b ≤ f → 4000*b*m ≤ f →
        4*f+1+f ≤ b^4 → f+1+f ≤ (f/2000)^4 →
      ∀ q Q' s n : ℕ, 1 ≤ Q' →
      ∃ r : Plan.{u}, Fits r p c₁ c₂ m e q Q' b f s n ∧
      ∃ t₀ : ℕ, 0 < t₀ ∧ ∀ t : ℕ, t₀ ≤ t →
        ∀ {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V},
          Tough G t → 2 * t + 1 ≤ Nat.card V →
          ∀ H l, 1 ≤ l → Nat.card V ≤ H l → ∀ x y : V,
            ∃ L : Layout G H l r, x ∈ L.E ∧ y ∈ L.E ∧ GoodRows L := by
  obtain ⟨ℓ, _, he⟩ := V49.first_selection.{u}
  obtain ⟨m, hm, hm', c₁, c₂, hc₁, hc₂, h⟩ := plan.{u} hp hcap e (max m₁ ℓ)
  refine ⟨m, (le_max_left _ _).trans hm, hm', c₁, c₂, hc₁, hc₂, ?_⟩
  intro f b h₁ h₂ h₃ h₄ h₅ h₆ q Q' s n hQ
  obtain ⟨r, hr⟩ := h f b h₁ h₂ h₃ h₄ h₅ h₆ q Q' s n hQ
  refine ⟨r, hr, V49.layout_threshold r ?_⟩
  obtain ⟨_,_,_,_,_,_,_,hb,hf,_⟩ := hr
  rw [hb, hf]
  exact he b f (by omega) (by omega) (by omega) h₁

end

end Chvatal.V49
