import Chvatal.Modules.Inner

/-!
# The nested choices in Section 5

The input scale fixes the size of the child lists, the cutoffs
and the requested toughness bounds. The output supplies E and
its second set, the disjoint modules, a nonempty core family
within each module, and the two choices in each module.
-/

namespace Chvatal.Modules

open Finset SimpleGraph ShortTrees Join.Sample
open scoped Classical

noncomputable section

universe u

structure Plan where
  f : ℕ
  b : ℕ
  m : ℕ
  m₀ : ℕ
  n₀ : ℕ
  t₁ : ℕ
  t : ℕ
  Q : ℕ
  ρ : ℕ
  QE : ℕ
  ρE : ℕ
  q : ℕ
  Q' : ℕ
  p : ℝ
  e : ℕ
  c₁ : ℝ
  c₂ : ℝ
  ℓ : ℕ
  ℓE : ℕ
  ℓR : ℕ
  firstScale : Scale.{u,u,u} (by norm_num : (0 : ℝ) < 1 / 1000) (by norm_num) ℓ
  toPlus : Ready (1 / 1000) ℓ f Q ρ t
  plusCut : Extra.{u} (1 / 1000) 1 c₁ ℓ
  inside : InnerData.{u} p ℓR f m 5 Q 2 q
  insideCut : Extra.{u} p c₁ c₂ ℓR
  outside : InnerData.{u} (1/100) ℓE f m e QE Q' 1
  plusTough : 1 ≤ Q
  long : ℓ ≤ b
  low : 4*b ≤ f
  budget : 4*f + 1 + f ≤ b^4
  moduleFactor : 2*f*(2*f+1) + 2*f ≤ t
  moduleOrder : 2*t+1 ≤ m₀
  plusOrder : 2000 * (2*Q+1) ≤ m₀
  coreOrder : 2*t₁+1 ≤ n₀
  coreFactor : 2*f*(2*f+1) + 2*f ≤ t₁
  coreExists : 2 * (n₀ + 2*t₁) < t
  coreLists : m * (n₀ + 2*t₁) ≤ ρ
  moduleLists : 4 * m * b * moduleBound m₀ t f ≤ ρE
  load : 4000 * b * m ≤ f

variable {V : Type u} [DecidableEq V] [Fintype V] {G F K : SimpleGraph V}
    {X E : Finset V} {H : ℕ → ℕ} {l : ℕ} {A : Levels V} {r : Plan.{u}}

structure Interior (G F : SimpleGraph V) (X : Finset V) (r : Plan.{u}) where
  plus : Plus G F X r.f r.Q r.ρ r.c₁
  cores : Set (Set V)
  packed : Packed (Core G r.n₀ r.t₁) (↑X : Set V)ᶜ cores
  nonempty : cores.Nonempty
  coreGraph : ∀ i : ↥cores, SimpleGraph (Vertices cores i)
  coreSub : ∀ i, coreGraph i ≤ G.induce i.val
  coreRegular : ∀ i v, ((coreGraph i).neighborSet v).ncard = r.f
  left : Finset V
  remainder : (↑left : Set V) = (↑X : Set V)ᶜ \ ⋃₀ cores
  factor : SimpleGraph ↥(↑X : Set V)
  marks : Finset ↥(↑X : Set V)
  inner : Inner G F X left factor marks r.p r.f 5 2 r.q
  power : Power ((G.induce (↑X : Set V)).induce (↑marks : Set ↥(↑X : Set V))) (1/4) r.c₂

lemma Plan.factor_positive (r : Plan.{u}) : 0 < r.f :=
  (r.inside.scale.pos.trans r.inside.long).trans r.inside.maxLength

lemma interior (h : Plus G F X r.f r.Q r.ρ r.c₁)
    (ht : Tough G r.t) (ho : r.m₀ ≤ Nat.card V) :
    Nonempty (Interior G F X r) := by
  obtain ⟨D, B, hd, hn, he, hc⟩ := h.cores ht (r.moduleOrder.trans ho)
    r.coreExists ((Nat.succ_pos _).trans_le r.coreOrder) r.coreLists
  have hf (i : ↥D) := (hd.good _ i.property).2.2.2.even_factor
    (by rw [Nat.card_coe_set_eq]; exact r.coreOrder.trans (hd.good _ i.property).2.2.1)
    r.factor_positive r.inside.even r.coreFactor
  choose L hl hr using hf
  have hh : 2*r.Q+1 ≤ X.card := by
    have hs := r.plusOrder.trans ho
    rw [Nat.card_eq_fintype_card] at hs
    exact Nat.le_of_mul_le_mul_left (hs.trans h.size.1) (by decide)
  obtain ⟨W, M, hi, hw⟩ := choose_inner r.inside r.insideCut h.tough hh h.degree h.bounds hc
  exact ⟨⟨h, D, hd, hn, L, hl, hr, B, he, W, M, hi, hw h.power⟩⟩

lemma degree_first {f b : ℕ} (hd : ∀ x, (F.neighborSet x).ncard = f)
    (hbf : b ≤ f) (hy : BalancedFirst (firstBank A F K b f) X) :
    DegreeBounds (1 / 1000) f F X := by
  intro x
  have he : offers F univ x ∩ X = offers F X x := by ext; simp [offers, and_comm]
  have hh := hy _ (factor_rows hd hbf x)
  rw [he, factor_card hd] at hh
  have h₁ : (f : ℝ) ≤ 2000 * (offers F X x).card := by exact_mod_cast hh.1
  have h₂ : 200 * ((offers F X x).card : ℝ) ≤ f := by exact_mod_cast hh.2
  constructor <;> linarith

structure Layout (G : SimpleGraph V) (H : ℕ → ℕ) (l : ℕ) (r : Plan.{u}) where
  levels : Levels V
  valid : levels.Valid G H r.b r.f l l
  closed : ∀ i, 1 ≤ i → i ≤ l → levels.Closed G H r.b r.f i
  patch : SimpleGraph V
  merged : levels.Merged G patch r.b r.f
  factor : SimpleGraph V
  sub : factor ≤ G
  degree : ∀ x, (factor.neighborSet x).ncard = r.f
  E : Finset V
  size : Fintype.card V ≤ 2000 * E.card ∧ 200 * E.card ≤ Fintype.card V
  balanced : BalancedFirst (firstBank levels factor patch r.b r.f) E
  tough : Tough (G.induce (↑E : Set V)) r.QE
  expand : Expands G E r.ρE
  modules : Set (Set V)
  packed : Packed (ModuleSet G levels l r.m₀ r.t) (↑E : Set V)ᶜ modules
  left : Finset V
  remainder : (↑left : Set V) = (↑E : Set V)ᶜ \ ⋃₀ modules
  localFactor : SimpleGraph ↥(↑E : Set V)
  selected : Finset ↥(↑E : Set V)
  outside : Inner G factor E left localFactor selected (1/100) r.f r.e r.Q' 1
  moduleGraph : ∀ i, SimpleGraph (Vertices modules i)
  plusSet : Finset (Sigma (Vertices modules))
  sparse : ∀ W ∈ firstBank levels factor patch r.b r.f,
    200 * (W ∩ plusSet.image (place packed.disjoint)).card ≤ W.card
  inside : ∀ i, Interior (G.induce i.val) (moduleGraph i) (part (inc (Vertices modules) i) plusSet) r

theorem layout (h : FirstSelection G H r.b r.f l r.QE r.ρE)
    (hl : 1 ≤ l) (hn : Nat.card V ≤ H l)
    (ho : 2000 * (2*r.QE + 1) ≤ Nat.card V) :
    Nonempty (Layout G H l r) := by
  obtain ⟨A, F, K, E, ha, hc, hk, hs, hd, ht, he, hy, h₁, h₂⟩ := h
  obtain ⟨D, hp⟩ := pack (ModuleSet G A l r.m₀ r.t) (↑E : Set V)ᶜ
  let B := ((↑E : Set V)ᶜ \ ⋃₀ D).toFinset
  have hb : (↑B : Set V) = (↑E : Set V)ᶜ \ ⋃₀ D := Set.coe_toFinset _
  have hbf : r.b ≤ r.f := (Nat.le_mul_of_pos_left _ (by decide : 0 < 4)).trans r.low
  have hch := module_lists ha (r.firstScale.pos.trans r.long) hc hl hn hy he hp
    ((Nat.succ_pos _).trans_le r.moduleOrder) hb.subset r.low r.load r.moduleLists
  have hE : 2*r.QE + 1 ≤ E.card := by
    rw [Nat.card_eq_fintype_card] at ho
    exact Nat.le_of_mul_le_mul_left (ho.trans h₁) (by decide)
  obtain ⟨_, _, hcut⟩ := extra r.outside.pos r.outside.prob
    (Cuts.leaf_transfer.{u} 1) r.ℓE
  obtain ⟨M, U, hu, _⟩ := choose_inner r.outside hcut ht hE hd (degree_first hd hbf hy) hch
  obtain ⟨L, Y, hw, hplus⟩ := choose_plus r.firstScale r.toPlus r.plusCut r.plusTough
    r.long hbf r.budget r.inside.even r.moduleFactor r.moduleOrder (firstBank_ok ha hk hd hbf) hp
  refine ⟨⟨A, ha, hc, K, hk, F, hs, hd, E, ⟨h₁,h₂⟩, hy, ht, he, D, hp, B, hb, M, U,
    hu, L, Y, hw, ?_⟩⟩
  intro i
  apply Classical.choice
  apply interior (hplus i) (hp.good _ i.property).2.2.1.2
  rw [Nat.card_coe_set_eq]
  exact (hp.good _ i.property).2.2.1.1

end

end Chvatal.Modules
