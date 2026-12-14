import Chvatal.Join.Select

/-!
# The order of choices in the sparse selection lemma

The same cutoff for ordinary lists works for all factor degrees and
integer bounds. The power version takes the matching-transfer theorem
as a parameter, so its hypothesis is visible at the graph boundary.
-/

namespace Chvatal.Join.Sample

open Finset ShortTrees
open scoped Classical

noncomputable section

universe u v w

variable {p c c' : ℝ} {ℓ f Q ρ t : ℕ}

theorem sparse_choice (hp : 0 < p) (hp' : p ≤ 1) :
    ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ∀ f : ℕ, ℓ ≤ f → ∀ Q ρ : ℕ, 0 < Q →
      ∃ t₀ : ℕ, 0 < t₀ ∧ ∀ t : ℕ, t₀ ≤ t →
        ∀ {V : Type u} [Fintype V] [DecidableEq V] {I : Type v} [Fintype I]
          {B : Type w} [Fintype B] {Z : B → Type u}
          [∀ i, Fintype (Z i)] [∀ i, DecidableEq (Z i)]
          {G F : SimpleGraph V} {e : ∀ i, Z i ↪ V} {S : I → Finset V} {n : I → ℕ},
          Setup G F e S n ℓ f t →
          ∃ Y : Finset V, Good G e Y Q ρ ∧ ListBounds p S n Y := by
  obtain ⟨ℓ, hs⟩ := scale.{u,v,u} hp hp'
  refine ⟨ℓ, hs.pos, ?_⟩
  intro f hf Q ρ hQ
  obtain ⟨t₀, ht, hr⟩ := ready hp hQ (hs.pos.trans hf) ℓ ρ
  refine ⟨t₀, ht, ?_⟩
  intro t hh V _ _ I _ B _ Z _ _ G F e S n h
  exact select hp hp' hs (hr _ hh) h

theorem sparse_choice_power (hp : 0 < p) (hp' : p ≤ 1) :
    ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ∀ c : ℝ, Transfer.{u} c → ∃ c' : ℝ, 0 < c' ∧
      ∀ f : ℕ, ℓ ≤ f → ∀ Q ρ : ℕ, 0 < Q →
      ∃ t₀ : ℕ, 0 < t₀ ∧ ∀ t : ℕ, t₀ ≤ t →
        ∀ {V : Type u} [Fintype V] [DecidableEq V] {I : Type v} [Fintype I]
          {B : Type w} [Fintype B] {Z : B → Type u}
          [∀ i, Fintype (Z i)] [∀ i, DecidableEq (Z i)]
          {G F : SimpleGraph V} {e : ∀ i, Z i ↪ V} {S : I → Finset V} {n : I → ℕ},
          Setup G F e S n ℓ f t →
          ∀ d : B → ℝ, (∀ i, d i = 3/4 ∨ d i = 1/2) →
          (∀ i, Power (G.comap (e i)) (d i) c) →
          ∃ Y : Finset V, Good G e Y Q ρ ∧ ListBounds p S n Y ∧ Powers G e Y d c' := by
  obtain ⟨ℓ, hs⟩ := scale.{u,v,u} hp hp'
  refine ⟨ℓ, hs.pos, ?_⟩
  intro c hc
  obtain ⟨c', hc', he⟩ := extra hp hp' hc ℓ
  refine ⟨c', hc', ?_⟩
  intro f hf Q ρ hQ
  obtain ⟨t₀, ht, hr⟩ := ready hp hQ (hs.pos.trans hf) ℓ ρ
  refine ⟨t₀, ht, ?_⟩
  intro t hh V _ _ I _ B _ Z _ _ G F e S n h d hd hpow
  exact select_power hp hp' hs (hr _ hh) h hf hQ he d hd hpow

variable {V : Type u} [Fintype V] [DecidableEq V] {I : Type v} [Fintype I]
    {G F : SimpleGraph V} {S : I → Finset V} {n : I → ℕ}

def single (V : Type*) (_ : Unit) : V ↪ V := Function.Embedding.refl V

lemma setup_one (ht : Tough G t) (ho : 2 * t + 1 ≤ Nat.card V) (hs : F ≤ G)
    (hd : ∀ x, (F.neighborSet x).ncard = f) (h : Ordinary ℓ S n)
    (hmax : ∀ i, n i ≤ f) (hfac : FactorLists F f S n) :
    Setup G F (Z := fun _ ↦ V) (single V) S n ℓ f t := by
  refine ⟨⟨?_, ?_, ?_⟩, fun _ ↦ ht, fun _ ↦ ho, hs, hd, h, hmax, hfac⟩
  · exact fun x ↦ ⟨(), in_scope (single V ()) x⟩
  · exact fun i j he ↦ (he (Subsingleton.elim _ _)).elim
  · exact fun i _ _ y _ ↦ in_scope (single V i) y

lemma part_single (Y : Finset V) : part (single V ()) Y = Y := by
  ext x
  exact mem_part

theorem select_one (hp : 0 < p) (hp' : p ≤ 1) (scale : Scale.{u,v,u} hp hp' ℓ)
    (hr : Ready p ℓ f Q ρ t) (ht : Tough G t) (ho : 2 * t + 1 ≤ Nat.card V) (hs : F ≤ G)
    (hd : ∀ x, (F.neighborSet x).ncard = f) (h : Ordinary ℓ S n)
    (hmax : ∀ i, n i ≤ f) (hfac : FactorLists F f S n) :
    ∃ Y : Finset V, Tough (G.induce (↑Y : Set V)) Q ∧ Expands G Y ρ ∧ ListBounds p S n Y := by
  obtain ⟨Y, hg, hb⟩ := select hp hp' scale hr (setup_one ht ho hs hd h hmax hfac)
  have he := hg ()
  rw [part_single] at he
  exact ⟨Y, he.1, he.2, hb⟩

theorem select_one_power (hp : 0 < p) (hp' : p ≤ 1) (scale : Scale.{u,v,u} hp hp' ℓ)
    (hr : Ready p ℓ f Q ρ t) (ht : Tough G t) (ho : 2 * t + 1 ≤ Nat.card V) (hs : F ≤ G)
    (hd : ∀ x, (F.neighborSet x).ncard = f) (h : Ordinary ℓ S n)
    (hmax : ∀ i, n i ≤ f) (hfac : FactorLists F f S n)
    (hf : ℓ ≤ f) (hQ : 1 ≤ Q) (hc : Extra.{u} p c c' ℓ)
    {d : ℝ} (hd' : d = 3/4 ∨ d = 1/2) (hpow : Power G d c) :
    ∃ Y : Finset V, Tough (G.induce (↑Y : Set V)) Q ∧ Expands G Y ρ ∧ ListBounds p S n Y ∧
      Power (G.induce (↑Y : Set V)) (d - 1/4) c' := by
  obtain ⟨Y, hg, hb, hh⟩ := select_power hp hp' scale hr (setup_one ht ho hs hd h hmax hfac)
    hf hQ hc (fun _ ↦ d) (fun _ ↦ hd') (fun _ ↦ hpow)
  have he := hg ()
  have he' := hh ()
  rw [part_single] at he
  have heq := congrArg (fun W : Finset V ↦ Power (G.induce (↑W : Set V)) (d - 1/4) c')
    (part_single Y)
  exact ⟨Y, he.1, he.2, hb, heq.mp he'⟩

end

end Chvatal.Join.Sample
