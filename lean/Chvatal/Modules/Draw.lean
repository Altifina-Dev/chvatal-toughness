import Chvatal.Modules.Restrict
import Chvatal.Modules.Union

/-!
# Simultaneous selection in old and new lists

The input graphs are indexed by disjoint parts of the original
vertex set. The conclusion controls every old list across all
parts and also gives the two-sided bounds at factor neighborhoods
within each part.
-/

namespace Chvatal.Modules

open Finset SimpleGraph ShortTrees Join.Sample
open scoped Classical

noncomputable section

universe u

variable {V J : Type u} [Fintype V] [DecidableEq V] [Fintype J] {Z : J → Type u}
    [∀ i, Fintype (Z i)] [∀ i, DecidableEq (Z i)] [DecidableEq (Sigma Z)]
    {B C : Set (Finset V)} {G F : ∀ i, SimpleGraph (Z i)}
    {p c c' d : ℝ} {a b ℓ f Q ρ t : ℕ}

omit [∀ i, DecidableEq (Z i)] in
lemma part_bounds {Y : Finset (Sigma Z)} (h : DegreeBounds p f (graphs F) Y)
    (i : J) : DegreeBounds p f (F i) (part (inc Z i) Y) := by
  intro x
  have he := (graph_parts F).degree (le_refl _) i x Y
  rw [comap_graphs] at he
  have hh := h (inc Z i x)
  rw [Join.offers_card] at hh
  rw [Join.offers_card, he]
  exact hh

structure Draw (G F : ∀ i, SimpleGraph (Z i)) (e : Sigma Z ↪ V)
    (B C : Set (Finset V)) (Y : Finset (Sigma Z))
    (p d c' : ℝ) (f Q ρ : ℕ) : Prop where
  impact : ∀ D ∈ B ∪ C, Impact p e Y D
  degree : ∀ i, DegreeBounds p f (F i) (part (inc Z i) Y)
  tough : ∀ i, Tough ((G i).induce (↑(part (inc Z i) Y) : Set (Z i))) Q
  expand : ∀ i, Expands (G i) (part (inc Z i) Y) ρ
  power : ∀ i, Power ((G i).induce (↑(part (inc Z i) Y) : Set (Z i))) (d - 1/4) c'

theorem draw (hp : 0 < p) (hp' : p ≤ 1) (hs : Scale.{u,u,u} hp hp' ℓ)
    (hr : Ready p ℓ f Q ρ t) (hx : Extra.{u} p c c' ℓ)
    (hQ : 1 ≤ Q) (hℓ : ℓ ≤ b) (hbf : b ≤ f) (ha : a + 1 + f ≤ b^4)
    (hb : Bank B b f a) (hc : Bank C ℓ f 1) (e : Sigma Z ↪ V)
    (ht : ∀ i, Tough (G i) t) (ho : ∀ i, 2 * t + 1 ≤ Nat.card (Z i))
    (hsub : ∀ i, F i ≤ G i) (hdeg : ∀ i x, ((F i).neighborSet x).ncard = f)
    (hd : d = 3/4 ∨ d = 1/2) (hpow : ∀ i, Power (G i) d c) :
    ∃ Y, Draw G F e B C Y p d c' f Q ρ := by
  have hh : Setup (graphs G) (graphs F) (inc Z) (rowsAt B C (graphs F) e)
      (lengths B C (Sigma Z) f) ℓ f t := by
    refine ⟨graph_parts G, ?_, ho, graphs_mono hsub, degree_graphs hdeg,
      restricted hb hc hs.pos hℓ hbf ha (degree_graphs hdeg) e,
      length_bound hb hc, has_factor _ _ _ _ _⟩
    intro i
    rw [comap_graphs]
    exact ht i
  have hm (i) : Power ((graphs G).comap (inc Z i)) d c := by
    rw [comap_graphs]
    exact hpow i
  obtain ⟨Y, hgood, hlist, hcut⟩ := select_power hp hp' hs hr hh
    (hℓ.trans hbf) hQ hx (fun _ ↦ d) (fun _ ↦ hd) hm
  refine ⟨Y, impact_of_bounds hlist, part_bounds (degree_of_bounds hlist (degree_graphs hdeg)),
    ?_, ?_, ?_⟩
  · intro i
    simpa only [comap_graphs] using (hgood i).1
  · intro i
    simpa only [comap_graphs] using (hgood i).2
  · intro i
    simpa only [comap_graphs] using hcut i

section

variable {W : Type u} [Fintype W] [DecidableEq W] {K L : SimpleGraph W}

structure OneDraw (K L : SimpleGraph W) (e : W ↪ V)
    (B C : Set (Finset V)) (Y : Finset W) (p : ℝ) (f Q ρ : ℕ) : Prop where
  impact : ∀ D ∈ B ∪ C, Impact p e Y D
  degree : DegreeBounds p f L Y
  tough : Tough (K.induce (↑Y : Set W)) Q
  expand : Expands K Y ρ

theorem draw_single (hp : 0 < p) (hp' : p ≤ 1) (hs : Scale.{u,u,u} hp hp' ℓ)
    (hr : Ready p ℓ f Q ρ t) (hℓ : ℓ ≤ b) (hbf : b ≤ f) (ha : a + 1 + f ≤ b^4)
    (hb : Bank B b f a) (hc : Bank C ℓ f 1) (e : W ↪ V)
    (ht : Tough K t) (ho : 2 * t + 1 ≤ Nat.card W)
    (hsub : L ≤ K) (hdeg : ∀ x, (L.neighborSet x).ncard = f) :
    ∃ Y, OneDraw K L e B C Y p f Q ρ := by
  obtain ⟨Y, hq, hex, hlist⟩ := select_one hp hp' hs hr ht ho hsub hdeg
    (restricted hb hc hs.pos hℓ hbf ha hdeg e) (length_bound hb hc) (has_factor _ _ _ _ _)
  exact ⟨Y, impact_of_bounds hlist, degree_of_bounds hlist hdeg, hq, hex⟩

theorem draw_single_power (hp : 0 < p) (hp' : p ≤ 1) (hs : Scale.{u,u,u} hp hp' ℓ)
    (hr : Ready p ℓ f Q ρ t) (hx : Extra.{u} p c c' ℓ)
    (hQ : 1 ≤ Q) (hℓ : ℓ ≤ b) (hbf : b ≤ f) (ha : a + 1 + f ≤ b^4)
    (hb : Bank B b f a) (hc : Bank C ℓ f 1) (e : W ↪ V)
    (ht : Tough K t) (ho : 2 * t + 1 ≤ Nat.card W)
    (hsub : L ≤ K) (hdeg : ∀ x, (L.neighborSet x).ncard = f)
    (hd : d = 3/4 ∨ d = 1/2) (hpow : Power K d c) :
    ∃ Y, OneDraw K L e B C Y p f Q ρ ∧ Power (K.induce (↑Y : Set W)) (d - 1/4) c' := by
  obtain ⟨Y, hq, hex, hlist, hcut⟩ := select_one_power hp hp' hs hr ht ho hsub hdeg
    (restricted hb hc hs.pos hℓ hbf ha hdeg e) (length_bound hb hc) (has_factor _ _ _ _ _)
    (hℓ.trans hbf) hQ hx hd hpow
  exact ⟨Y, ⟨impact_of_bounds hlist, degree_of_bounds hlist hdeg, hq, hex⟩, hcut⟩

end

end

end Chvatal.Modules
