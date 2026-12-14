import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Set.Card

/-!
# Disjoint paths through two intermediate layers

We use a single application of Hall's theorem. Each intermediate vertex
appears on both sides. Matching it to itself means that it is unused.
Otherwise the matching must pass a path on to the next layer.
-/

namespace Chvatal

variable {A B C D : Type*}

def nextSet (r : A → B → Prop) (s : Set A) : Set B := {b | ∃ a ∈ s, r a b}

theorem hall [Finite A] [Finite B] (r : A → B → Prop)
    (h : ∀ X : Set A, X.ncard ≤ (nextSet r X).ncard) :
    ∃ f : A → B, Function.Injective f ∧ ∀ a, r a (f a) := by
  classical
  let t (a : A) := ({b | r a b} : Set B).toFinite.toFinset
  have hh (s : Finset A) : s.card ≤ (s.biUnion t).card := by
    have e : nextSet r (s : Set A) = ↑(s.biUnion t) := by
      ext
      simp [nextSet, t]
    simpa only [e, Set.ncard_coe_finset] using h (s : Set A)
  obtain ⟨f, hi, hf⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hh
  exact ⟨f,hi,fun a ↦ by simpa [t] using hf a⟩

namespace Layers

theorem split_card [Finite A] [Finite B] (S : Set (A ⊕ B)) :
    S.ncard = (Sum.inl ⁻¹' S).ncard + (Sum.inr ⁻¹' S).ncard := by
  have he : S = Sum.inl '' (Sum.inl ⁻¹' S) ∪ Sum.inr '' (Sum.inr ⁻¹' S) := by
    ext x
    cases x <;> simp
  conv => lhs; rw [he]
  rw [Set.ncard_union_eq Set.disjoint_image_inl_image_inr,
    Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_image_of_injective _ Sum.inr_injective]

def step (r : A → B → Prop) (s : B → C → Prop) (t : C → D → Prop) :
    A ⊕ B ⊕ C → B ⊕ C ⊕ D → Prop
  | .inl a, .inl b => r a b
  | .inr (.inl b), .inl b' => b = b'
  | .inr (.inl b), .inr (.inl c) => s b c
  | .inr (.inr c), .inr (.inl c') => c = c'
  | .inr (.inr c), .inr (.inr d) => t c d
  | _, _ => False

variable {r : A → B → Prop} {s : B → C → Prop} {t : C → D → Prop}

def Cut (r : A → B → Prop) (s : B → C → Prop) (t : C → D → Prop) : Prop :=
  ∀ (U : Set A) (X : Set B) (Y : Set C),
    U.ncard ≤ (nextSet r U \ X).ncard + (nextSet s X \ Y).ncard + (nextSet t Y).ncard

private lemma add_unused [Finite A] {X S Y : Set A} (h1 : X ⊆ Y) (h2 : S ⊆ Y) :
    (S \ X).ncard + X.ncard ≤ Y.ncard := by
  rw [← Set.ncard_union_eq Set.disjoint_sdiff_left]
  exact Set.ncard_le_ncard (Set.union_subset (Set.Subset.trans Set.sdiff_subset h2) h1)

theorem hall_bound [Finite A] [Finite B] [Finite C] [Finite D]
    (h : Cut r s t) (S : Set (A ⊕ B ⊕ C)) :
    S.ncard ≤ (nextSet (step r s t) S).ncard := by
  let T := nextSet (step r s t) S
  let U := Sum.inl ⁻¹' S
  let X := Sum.inl ⁻¹' (Sum.inr ⁻¹' S)
  let Y := Sum.inr ⁻¹' (Sum.inr ⁻¹' S)
  have h1 : (nextSet r U \ X).ncard + X.ncard ≤ (Sum.inl ⁻¹' T).ncard := by
    refine add_unused (fun b hb ↦ ⟨.inr (.inl b), hb, rfl⟩) ?_
    rintro b ⟨a, ha, e⟩
    exact ⟨.inl a, ha, e⟩
  have h2 : (nextSet s X \ Y).ncard + Y.ncard ≤ (Sum.inl ⁻¹' (Sum.inr ⁻¹' T)).ncard := by
    refine add_unused (fun c hc ↦ ⟨.inr (.inr c), hc, rfl⟩) ?_
    rintro c ⟨b, hb, e⟩
    exact ⟨.inr (.inl b), hb, e⟩
  have h3 : (nextSet t Y).ncard ≤ (Sum.inr ⁻¹' (Sum.inr ⁻¹' T)).ncard := by
    refine Set.ncard_le_ncard ?_
    rintro d ⟨c, hc, e⟩
    exact ⟨.inr (.inr c), hc, e⟩
  specialize h U X Y
  change S.ncard ≤ T.ncard
  rw [split_card S, split_card (Sum.inr ⁻¹' S), split_card T, split_card (Sum.inr ⁻¹' T)]
  change U.ncard + (X.ncard + Y.ncard) ≤ _
  omega

/-- Three transitions and disjointness at every stage, including the last. -/
theorem paths [Finite A] [Finite B] [Finite C] [Finite D] (h : Cut r s t) :
    ∃ (f : A → B) (g : A → C) (k : A → D),
      Function.Injective f ∧ Function.Injective g ∧ Function.Injective k ∧
        ∀ a, r a (f a) ∧ s (f a) (g a) ∧ t (g a) (k a) := by
  obtain ⟨m, hm, he⟩ := hall _ (hall_bound h)
  have ex (a : A) : ∃ b, m (.inl a) = .inl b ∧ r a b := by
    have e := he (.inl a)
    rcases eq : m (.inl a) with b|(c|d) <;> rw [eq] at e
    · exact ⟨b, rfl, e⟩
    · exact False.elim e
    · exact False.elim e
  choose f hf rf using ex
  have fi : Function.Injective f := by
    intro x y heq
    apply Sum.inl_injective (β := B ⊕ C)
    apply hm
    rw [hf, hf, heq]
  have ey (a : A) : ∃ c, m (.inr (.inl (f a))) = .inr (.inl c) ∧ s (f a) c := by
    have e := he (.inr (.inl (f a)))
    rcases eq : m (.inr (.inl (f a))) with b|(c|d) <;> rw [eq] at e
    · have hfb : f a = b := e
      have := hm ((hf a).trans ((congrArg Sum.inl hfb).trans eq.symm))
      contradiction
    · exact ⟨c, rfl, e⟩
    · exact False.elim e
  choose g hg sg using ey
  have gi : Function.Injective g := by
    intro x y heq
    have e : m (.inr (.inl (f x))) = m (.inr (.inl (f y))) := by rw [hg, hg, heq]
    exact fi (Sum.inl.inj (Sum.inr.inj (hm e)))
  have ez (a : A) : ∃ d, m (.inr (.inr (g a))) = .inr (.inr d) ∧ t (g a) d := by
    have e := he (.inr (.inr (g a)))
    rcases eq : m (.inr (.inr (g a))) with b|(c|d) <;> rw [eq] at e
    · exact False.elim e
    · have hgc : g a = c := e
      have e' := hg a
      rw [hgc] at e'
      have := Sum.inr.inj (hm (e'.trans eq.symm))
      contradiction
    · exact ⟨d, rfl, e⟩
  choose k hk tk using ez
  refine ⟨f, g, k, fi, gi, ?_, fun a ↦ ⟨rf a, sg a, tk a⟩⟩
  intro x y heq
  have e : m (.inr (.inr (g x))) = m (.inr (.inr (g y))) := by rw [hk, hk, heq]
  exact gi (Sum.inr.inj (Sum.inr.inj (hm e)))

end Layers

end Chvatal
