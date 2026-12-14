import Chvatal.Modules
import Chvatal.Cells.Collector
import Chvatal.Strands.Quota
import Chvatal.Access
import Chvatal.Reduction
import Chvatal.LocalHall.Complete

/-!
# Choosing the common thresholds for Section 10

The cover used during activation can have a smaller parameter
than the cover at the end. Both use the same sparsity bound.
The lower thresholds on both parameters are uniform in the degree.
Thus one choice of the degree suffices for all levels.
-/

namespace Chvatal.Assembly

open Filter SimpleGraph Modules Cells Rotations Access Access.Scales Strands
open scoped Classical

noncomputable section

universe u

def Quotas : Prop :=
  ∀ {β : ℝ}, 0 < β → ∀ᶠ t : ℕ in atTop,
    ∃ C : ℕ, ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∃ u₀ : ℕ, ∀ {γ : ℝ} {f u M : ℕ},
      γ ≤ γ₀ → 0 < f → u₀ ≤ u → u ^ C ≤ M → LocalHall.ShortQuota.{u} β γ t f u M

structure Ready (d k C t f q m : ℕ) (γ c : ℝ) : Prop where
  positive : 1 ≤ m
  fits : moduleScale m ^ 100 ≤ m ^ C
  leaves : (moduleScale m : ℝ) ^ (0.09 : ℝ) ≤ leafCount t (moduleScale m)
  activate : ∀ {V : Type u} [Fintype V] {G F : SimpleGraph V} {A W : Set V},
      F ≤ G → Disjoint A W → Expands G A t → (∀ v, (F.neighborSet v).ncard ≤ f) →
      (∀ v, beta k * (f : ℝ) ≤ (A ∩ F.neighborSet v).ncard) →
      (∀ v, beta k * (f : ℝ) ≤ (W ∩ F.neighborSet v).ncard) →
      (∀ S : Finset V, S.card ≤ m ^ C → ((F.induce (↑S : Set V)).edgeSet.ncard : ℝ) ≤ γ * f * S.card) →
      Nonempty (Strands.Prepared G F A W t m)
  collect : ∀ {V X S E : Type u} [Fintype V] [Nonempty V] [Fintype X] [Finite S] [Finite E]
      {F J : SimpleGraph V} {R P Z U : Set V},
    ModuleData F J R P Z d k (moduleScale m) f q γ c →
    ∀ (A : Positions U X S (moduleScale m) (touches t (moduleScale m)) (strandOrder m)) (pos : E → X),
    (∀ i, Disjoint (A.strands i) (R ∪ Z)) →
    (∀ u, ({v | pos v = u}.ncard : ℝ) ≤ (t : ℝ) ^ (1.001 : ℝ)) →
    Collected J R P Z m A pos
  spaced : LocalHall.SpacedCover.{u} (beta k) γ t f m (m ^ C)

structure Setup (d k C t f q : ℕ) (γ ξ c : ℝ) : Prop where
  levels : ∀ i, Ready.{u} d k C t f q (width f C i) γ c
  switches : ∀ {V : Type u} [Fintype V] {I : Type u} [Fintype I]
      {K : Type u} {G F : SimpleGraph V} {rank : V → ℕ} {S T E : Set V} {l : ℕ}
      {lev : I → ℕ} (W : I → Rooted G) (D : Reserved G E (Fin 411)),
      Regions G S T rank l K ⌈γ * f⌉₊ f (order f) (beta k) →
      Disjoint S T → Disjoint S E → F ≤ G →
      (∀ v, (F.neighborSet v).ncard ≤ f) →
      (∀ j, ∀ x ∈ S, ξ * f ≤ ((F.neighborSet x ∩ D.targets j).ncard : ℝ)) →
      (∀ b, Disjoint (W b).tree.verts (S ∪ T ∪ E)) →
      (Pairwise fun i j ↦ Disjoint (W i).tree.verts (W j).tree.verts) →
      (∀ b, ∀ x ∈ (W b).leaves, rank x = lev b) → (∀ b, lev b < l) →
      (∀ b, (second (1/(1000*C)) f (lev b) : ℝ) ^ (1 / 100000000 : ℝ) ≤
        (W b).leaves.ncard) → Nonempty (Supply W S T D F)

lemma width_scale (f C i : ℕ) :
    second (1/(1000*C)) f (i-1) = moduleScale (width f C i) := by
  have he : first (1/(1000*C)) f (i-1) = width f C i := by
    rw [first,width,mul_one_div]
  rw [second,moduleScale,he,show (1/10000000000 : ℝ) = 0.0000000001 by norm_num]

lemma width_large (m C : ℕ) (hC : 0 < C) :
    ∀ᶠ f : ℕ in atTop, ∀ i, m ≤ width f C i := by
  have hp : (0 : ℝ) < 1 / (1000 * (C : ℝ)) := by positivity
  filter_upwards [eventually_ge_atTop 1,eventually_power (Nat.cast_nonneg m) hp]
    with f hf hh
  intro i
  exact Nat.le_floor (hh.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hf)
    (div_le_div_of_nonneg_right (one_le_pow₀ (by norm_num)) (by positivity))))

lemma fit {m C : ℕ} (hm : 1 ≤ m) (hC : 1 ≤ C) :
    moduleScale m ^ 100 ≤ m ^ C := by
  have hb : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hs : 1 ≤ moduleScale m :=
    Nat.le_floor (by rw [Nat.cast_one]; exact Real.one_le_rpow hb (by norm_num))
  obtain ⟨hl,hu⟩ := quotaSize_sandwich hm
  exact (pow_le_pow_right₀ hs (by decide : 100 ≤ 200)).trans
    (hl.trans (hu.trans (le_self_pow₀ hm (by omega))))

theorem setup (hquota : Quotas.{u}) :
    ∃ t₀ : ℕ, 0 < t₀ ∧ ∃ d k C t f q : ℕ, ∃ γ ξ c : ℝ,
      Setup.{u} d k C t f q γ ξ c ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V},
        Host G t₀ → Nonempty (Construction G d k C t f q γ ξ c) := by
  obtain ⟨ξ,hξ,mods⟩ := construction.{u}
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

end

end Chvatal.Assembly
