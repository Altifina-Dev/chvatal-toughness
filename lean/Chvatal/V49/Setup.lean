import Chvatal.V49.Blocks
import Chvatal.V49.Statement
import Chvatal.Main

/-!
# An absolute bound for Hamilton-connectedness from the marked construction

The constants are selected before seeing either endpoint. At the end,
relabeling proves that one choice of the threshold works in every universe.
-/

namespace Chvatal.V49

open Filter SimpleGraph Modules Cells Rotations Access Access.Scales Strands Assembly
open scoped Classical

noncomputable section

universe u

def MarkedConstruction : Prop :=
  ∃ ξ : ℝ, 0 < ξ ∧ ∀ k : ℕ, 18 ≤ k →
  ∃ c : ℝ, 0 < c ∧ ∀ d C t : ℕ, 2 * (9 + 10^7*d) ≤ k → 2 ≤ C →
  ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ beta k / 1000 ∧
  ∀ γ : ℝ, 0 < γ → γ < γ₀ → ∃ f₀ : ℕ, ∀ f : ℕ, f₀ ≤ f → Even f →
  ∀ q : ℕ, ∃ t₀ : ℕ, 0 < t₀ ∧ ∀ a : ℕ, t₀ ≤ a →
    ∀ {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V},
      Tough G a → 2*a+1 ≤ Nat.card V → ∀ {x y : V}, G.Adj x y →
        ∃ D : Construction G d k C t f q γ ξ c, Marked D x y

theorem setup (make : MarkedConstruction.{u}) (hquota : Quotas.{u}) :
    ∃ t₀ : ℕ, 0 < t₀ ∧ ∃ d k C t f q : ℕ, ∃ γ ξ c : ℝ,
      Setup.{u} d k C t f q γ ξ c ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V},
        Host G t₀ → ∀ {x y : V}, G.Adj x y →
          ∃ D : Construction G d k C t f q γ ξ c, Marked D x y := by
  obtain ⟨ξ,hξ,mods⟩ := make
  obtain ⟨d,hcol⟩ := collector.{u,u,u,u}.exists
  let k := 2 * (9 + 10^7*d)
  have hk : 18 ≤ k := by unfold k; omega
  obtain ⟨c,hc,mods⟩ := mods k hk
  obtain ⟨ga,Q,hga,hQ,hcol⟩ := hcol (k := k) (by omega)
  have hb : 0 < beta k := by
    have hk' : 0 < k := by omega
    unfold beta
    positivity
  have hb' : beta k ≤ 1 := by
    have hk' : (18:ℝ) ≤ k := by exact_mod_cast hk
    unfold beta
    rw [div_le_iff₀ (by linarith : 0 < 240000 * (k:ℝ))]
    linarith
  obtain ⟨t,⟨ht,gb,hgb,activate⟩,⟨gc,hgc,f₁,m₁,spaced⟩,C₀,gd,hgd,u₀,quota⟩ :=
    ((prepare_from_quota.{u} hb).and ((LocalHall.spaced_cover.{u} hb hb').and
      (hquota hb))).exists
  let C := max 2 C₀
  have hC : 2 ≤ C := le_max_left _ _
  have hC₀ : C₀ ≤ C := le_max_right _ _
  obtain ⟨ge,hge,_,mods⟩ := mods d C t le_rfl hC
  let γ := min (min ga gb) (min (min gc gd) (ge / 2))
  have hg : 0 < γ := lt_min (lt_min hga hgb) (lt_min (lt_min hgc hgd) (by positivity))
  obtain ⟨ha,hb₁,hc₁,hd,he⟩ :
      γ ≤ ga ∧ γ ≤ gb ∧ γ ≤ gc ∧ γ ≤ gd ∧ γ ≤ ge / 2 := by
    have h : γ ≤ min (min ga gb) (min (min gc gd) (ge / 2)) := le_rfl
    simp only [le_min_iff] at h
    exact ⟨h.1.1,h.1.2,h.2.1.1,h.2.1.2,h.2.2⟩
  obtain ⟨f₀,mods⟩ := mods γ hg (by linarith)
  obtain ⟨n,supply⟩ := supply_switches.{u,u,u} (C := C) (by omega) hb hg hξ
  obtain ⟨m₀,hm₀⟩ := eventually_atTop.1
    ((hcol ht hc).and ((activate γ hb₁).and ((quotaSize_top.eventually
      (eventually_ge_atTop u₀)).and (eventually_ge_atTop (1+m₁+u₀)))))
  obtain ⟨f₂,hf₂⟩ := eventually_atTop.1 (width_large m₀ C (by omega))
  obtain ⟨f₃,hf₃⟩ := exists_nat_gt (2 / beta k)
  let f := 2 * (1 + f₀ + f₁ + f₂ + f₃ + n)
  have hf : 0 < f := by unfold f; omega
  have hf' : 2 ≤ beta k * f := by
    rw [mul_comm,← div_le_iff₀ hb]
    exact hf₃.le.trans (by exact_mod_cast (show f₃ ≤ f by unfold f; omega))
  obtain ⟨q,hq⟩ := exists_nat_gt (Q*f)
  obtain ⟨t₀,ht₀,hmods⟩ := mods f (by unfold f; omega)
    (by unfold f; exact even_two_mul _) q
  refine ⟨t₀,ht₀,d,k,C,t,f,q,γ,ξ,c,⟨?_,supply f (by unfold f; omega)⟩,?_⟩
  · intro i
    let m := width f C i
    obtain ⟨collect,⟨hu,hl,prep⟩,hu',hm⟩ := hm₀ m (hf₂ f (by unfold f; omega) i)
    have hm' : 1 ≤ m := by omega
    have hmC : m ≤ m ^ C := le_self_pow₀ hm' (by omega)
    have hpow : m ^ C₀ ≤ m ^ C := pow_le_pow_right₀ hm' hC₀
    have hpow' : quotaSize m ^ C₀ ≤ m ^ C :=
      (Nat.pow_le_pow_left hu C₀).trans hpow
    refine ⟨hm',fit hm' (by omega),hl,?_,collect hg.le ha hf' hq.le,
      spaced hc₁ (by unfold f; omega) (by omega) hmC (quota hd hf (by omega) hpow)⟩
    intro V _ G F A W sub dis exp
    exact prep hmC (quota hd hf hu' hpow') sub dis hf exp
  · intro V _ _ G h
    exact hmods _ le_rfl h.tough (by have := h.order; omega)

theorem connected_bound (make : MarkedConstruction.{u}) :
    ∃ t : ℕ, 0 < t ∧ Works.{u} t := by
  obtain ⟨t₀,ht₀,d,k,C,t,f,q,γ,ξ,c,hs,hm⟩ :=
    V49.setup.{u} make (fun {_} hb ↦ short_quota hb)
  refine ⟨t₀,ht₀,?_⟩
  intro V _ _ G hn ht
  refine hamiltonConnected_of_host ht₀ ?_ hn ht
  intro J hj x y he
  obtain ⟨D,mark⟩ := hm hj he
  exact V49.assemble D mark hs

theorem Works.lift {t : ℕ} (h : Works.{0} t) : Works.{u} t := by
  intro V _ _ G hn ht
  let e := (Fintype.equivFin V).symm
  have hn' : 3 ≤ Fintype.card (Fin (Fintype.card V)) := by simpa
  let f : G.comap e →g G := ⟨e,fun h ↦ h⟩
  exact (h (G.comap e) hn' (ht.relabel e)).map f e.bijective

end

end Chvatal.V49
