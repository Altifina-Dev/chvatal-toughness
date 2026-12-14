import Chvatal.Modules.Trim

/-!
# First selection inside the modules

Choose a factor in each module and make a single simultaneous
draw across the disjoint union. Membership in an original list
is counted globally. Each module receives its own tough set,
with expansion, power exponent one half and factor bounds.
-/

namespace Chvatal.Modules

open Finset SimpleGraph ShortTrees Join.Sample
open scoped Classical

noncomputable section

universe u

variable {V : Type u} [DecidableEq V] [Fintype V] {G K F : SimpleGraph V}
    {X E : Finset V} {D : Set (Set V)} {A : Levels V} {H : ℕ → ℕ}
    {m ℓ f k b l t Q ρ : ℕ} {c : ℝ}

abbrev Vertices (D : Set (Set V)) (i : ↥D) := ↥(i.val)

def place (hd : D.PairwiseDisjoint id) : Sigma (Vertices D) ↪ V where
  toFun z := z.2.val
  inj' := by
    rintro ⟨i, x⟩ ⟨j, y⟩ he
    change x.val = y.val at he
    have hij : i = j := by
      refine Subtype.ext ?_
      by_contra hn
      exact Set.disjoint_left.mp (hd i.property j.property hn) x.property (he.symm ▸ y.property)
    subst j
    rw [show x = y from Subtype.ext he]

omit [DecidableEq V] [Fintype V] in
lemma empty_bank (ℓ f : ℕ) : Bank (∅ : Set (Finset V)) ℓ f 1 := by
  constructor <;> simp

omit [Fintype V] in
lemma bound_image {W : Type u} [Fintype W] [DecidableEq W] {Y : Finset W} {e : W ↪ V}
    (h : Impact (1 / 1000) e Y X) : 200 * (X ∩ Y.image e).card ≤ X.card := by
  have he : (restrictTo e X ∩ Y).image e = X ∩ Y.image e := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      obtain ⟨hy, hy'⟩ := mem_inter.mp hy
      exact mem_inter.mpr ⟨(mem_filter.mp hy).2, mem_image_of_mem _ hy'⟩
    · intro hx
      obtain ⟨hx, hx'⟩ := mem_inter.mp hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx'
      exact mem_image.mpr ⟨y, mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hx⟩, hy⟩, rfl⟩
  rw [← he, card_image_of_injective _ e.injective]
  have hh : 200 * ((restrictTo e X ∩ Y).card : ℝ) ≤ X.card := by linarith [h.1]
  exact_mod_cast hh

structure Plus (G F : SimpleGraph V) (Y : Finset V) (f Q ρ : ℕ) (c : ℝ) : Prop where
  factor : F ≤ G
  degree : ∀ x, (F.neighborSet x).ncard = f
  bounds : DegreeBounds (1 / 1000) f F Y
  size : Fintype.card V ≤ 2000 * Y.card ∧ 200 * Y.card ≤ Fintype.card V
  tough : Tough (G.induce (↑Y : Set V)) Q
  expand : Expands G Y ρ
  power : Power (G.induce (↑Y : Set V)) (1/2) c

theorem choose_plus {B : Set (Finset V)} {a : ℕ}
    (hs : Scale.{u,u,u} (by norm_num : (0 : ℝ) < 1 / 1000) (by norm_num) ℓ)
    (hr : Ready (1 / 1000) ℓ f Q ρ t) (hx : Extra.{u} (1 / 1000) 1 c ℓ)
    (hQ : 1 ≤ Q) (hℓ : ℓ ≤ b) (hbf : b ≤ f) (ha : a + 1 + f ≤ b^4)
    (hf : Even f) (ht : 2 * f * (2 * f + 1) + 2 * f ≤ t) (hm : 2 * t + 1 ≤ m)
    (hb : Bank B b f a) (hp : Packed (ModuleSet G A l m t) (↑E : Set V)ᶜ D) :
    ∃ (L : ∀ i, SimpleGraph (Vertices D i)) (Y : Finset (Sigma (Vertices D))),
      (∀ W ∈ B, 200 * (W ∩ Y.image (place hp.disjoint)).card ≤ W.card) ∧
        ∀ i, Plus (G.induce i.val) (L i) (part (inc (Vertices D) i) Y) f Q ρ c := by
  let J (i : ↥D) := G.induce i.val
  have ht' (i : ↥D) : Tough (J i) t := (hp.good _ i.property).2.2.1.2
  have ho (i : ↥D) : 2 * t + 1 ≤ Nat.card (Vertices D i) := by
    rw [Nat.card_coe_set_eq]
    exact hm.trans (hp.good _ i.property).2.2.1.1
  have hpow (i : ↥D) : Power (J i) (3/4) 1 := (hp.good _ i.property).2.2.2.1
  have hf' : 0 < f := (hs.pos.trans hℓ).trans hbf
  choose L hL hd using fun i ↦ (ht' i).even_factor (ho i) hf' hf ht
  obtain ⟨Y, hy⟩ := draw (by norm_num : (0 : ℝ) < 1 / 1000) (by norm_num) hs hr hx hQ
    hℓ hbf ha hb (empty_bank _ _) (place hp.disjoint) ht' ho hL hd (Or.inl rfl) hpow
  refine ⟨L, Y, fun W hw ↦ bound_image (hy.impact W (Or.inl hw)), ?_⟩
  intro i
  have hh := hy.power i
  rw [show (3:ℝ)/4 - 1/4 = 1/2 by norm_num] at hh
  exact ⟨hL _, hd _, hy.degree i, initial_size hf' (hd i) (hy.degree i),
    hy.tough i, hy.expand i, hh⟩

end

end Chvatal.Modules
