import Chvatal.Join.Parts
import Chvatal.Join.Matches

/-!
# Lifting local matchings to the disjoint union

Put each matching on the common vertex type. At each vertex the
matching incidence comes entirely from its own part, even though
the ordinary lists may meet arbitrarily many parts.
-/

namespace Chvatal.Join.Sample

open Finset LocalLemma
open scoped Classical

noncomputable section

universe u v

variable {V X : Type*} [DecidableEq V] [DecidableEq X]

def edgeMap (e : X ↪ V) (a : X × X) : V × V := (e a.1, e a.2)

omit [DecidableEq V] [DecidableEq X] in
lemma edge_inj (e : X ↪ V) : Function.Injective (edgeMap e) := by
  intro a b h
  exact Prod.ext (e.injective (Prod.mk.inj h).1) (e.injective (Prod.mk.inj h).2)

def liftMatch (e : X ↪ V) (M : Finset (X × X)) := M.image (edgeMap e)

omit [DecidableEq X] in
@[simp] lemma lift_card (e : X ↪ V) (M : Finset (X × X)) :
    (liftMatch e M).card = M.card := card_image_of_injective _ (edge_inj e)

lemma lift_ends (e : X ↪ V) (a : X × X) :
    ends (edgeMap e a) = (ends a).image e := by
  simp [ends, edgeMap]

lemma lift_good (e : X ↪ V) {M : Finset (X × X)} (h : Matching M) :
    Matching (liftMatch e M) := by
  constructor
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := mem_image.mp ha
    exact e.injective.ne (h.1 b hb)
  · intro a ha b hb hn
    obtain ⟨a, ha', rfl⟩ := mem_image.mp ha
    obtain ⟨b, hb', rfl⟩ := mem_image.mp hb
    change Disjoint (ends (edgeMap e a)) (ends (edgeMap e b))
    rw [lift_ends, lift_ends]
    refine disjoint_left.mpr ?_
    intro z h₁ h₂
    obtain ⟨x, hx, rfl⟩ := mem_image.mp h₁
    obtain ⟨y, hy, he⟩ := mem_image.mp h₂
    rw [e.injective he] at hy
    exact disjoint_left.mp (h.2 ha' hb' (fun he ↦ hn (congrArg (edgeMap e) he))) hx hy

lemma lift_support (e : X ↪ V) (M : Finset (X × X)) :
    support (liftMatch e M) = (support M).image e := by
  simp [support, liftMatch, image_union, image_image, Function.comp_def, edgeMap]

lemma lift_keep [Fintype X] (e : X ↪ V) (M : Finset (X × X)) (P : Finset V) :
    retain (liftMatch e M) P = liftMatch e (retain M (part e P)) := by
  rw [retain, liftMatch, filter_image, liftMatch, retain]
  congr 1
  ext a
  rw [mem_filter, mem_filter]
  exact and_congr_right (fun _ ↦ and_congr mem_part.symm mem_part.symm)

variable {B : Type*} {Z : B → Type*} [Fintype B] [∀ i, Fintype (Z i)]
    [∀ i, DecidableEq (Z i)] {e : ∀ i, Z i ↪ V} {G : SimpleGraph V} {k : ℕ} {ζ : ℝ}

def bundles (e : ∀ i, Z i ↪ V) (H : ∀ i, Finset (Finset (Z i × Z i))) :=
  univ.biUnion (fun i ↦ (H i).image (liftMatch (e i)))

omit [∀ i, Fintype (Z i)] [∀ i, DecidableEq (Z i)] in
lemma mem_bundles {H : ∀ i, Finset (Finset (Z i × Z i))} {M : Finset (V × V)} :
    M ∈ bundles e H ↔ ∃ i, ∃ N ∈ H i, liftMatch (e i) N = M := by
  simp [bundles]

lemma Parts.combine (h : Parts G e) {H : ∀ i, Finset (Finset (Z i × Z i))}
    (hh : ∀ i, Bundle k ζ (H i)) : Bundle k ζ (bundles e H) := by
  constructor
  · intro M hm
    obtain ⟨i, N, hn, rfl⟩ := mem_bundles.mp hm
    exact lift_good _ ((hh i).good _ hn)
  · intro M hm
    obtain ⟨i, N, hn, rfl⟩ := mem_bundles.mp hm
    rw [lift_card]
    exact (hh i).long _ hn
  · intro x r
    obtain ⟨i, hi⟩ := h.cover x
    obtain ⟨y, rfl⟩ := mem_scope.mp hi
    let A := (H i).filter (fun N ↦ y ∈ support N ∧ N.card = r)
    have hsub : (bundles e H).filter (fun M ↦ e i y ∈ support M ∧ M.card = r) ⊆
        A.image (liftMatch (e i)) := by
      intro M hm
      obtain ⟨hm, hy, hr⟩ := mem_filter.mp hm
      obtain ⟨j, N, hn, rfl⟩ := mem_bundles.mp hm
      rw [lift_support] at hy
      obtain ⟨z, hz, he⟩ := mem_image.mp hy
      have heq : i = j := by
        by_contra hn
        exact disjoint_left.mp (h.separate _ _ hn) hi (mem_scope.mpr ⟨z, he⟩)
      subst j
      rw [(e i).injective he] at hz
      rw [lift_card] at hr
      exact mem_image.mpr ⟨N, mem_filter.mpr ⟨hn, hz, hr⟩, rfl⟩
    exact (Nat.cast_le.mpr ((card_le_card hsub).trans card_image_le)).trans ((hh i).freq _ _)

section

variable {W : Type u} [DecidableEq W] [Fintype W] {I : Type v} [Fintype I] {ℓ : ℕ} {p : ℝ}
    {S : I → Finset W} {n : I → ℕ} {H : Finset (Finset (W × W))}

/-- The additional random set is drawn from all vertices. Taking its
union with the existing set retains at least as many matching edges. -/
theorem second_bundle (hp : 0 < p) (hp' : p ≤ 1) (scale : Scale.{u,v,u} hp hp' ℓ)
    (h : Ordinary ℓ S n) (hk : ℓ ≤ k) (hcut : ∀ r : ℕ, k ≤ r →
      2 * Real.exp (rate p / 4 * r) ≤ Real.exp (rate p * r / 2))
    (hb : Bundle k (rate p / 4) H) :
    ∃ U : Finset W, Balanced p S n U ∧ ∀ Y : Finset W, U ⊆ Y →
      ∀ M ∈ H, p ^ 2 / 2 * M.card ≤ ((retain M Y).card : ℝ) := by
  let A (M : ↥H) := support M.val
  let m (M : ↥H) := M.val.card
  have hf : ∀ x r, ((tests A m x r).card : ℝ) ≤ Real.exp (rate p / 4 * r) := by
    intro x r
    refine le_trans (Nat.cast_le.mpr ?_) (hb.freq x r)
    apply card_le_card_of_injOn Subtype.val
    · intro M hm
      obtain ⟨he₁, he₂⟩ := mem_filter.mp hm
      exact mem_filter.mpr ⟨M.property, (mem_filter.mp he₁).2, he₂⟩
    · exact Subtype.val_injective.injOn
  obtain ⟨U, hu, hkeep⟩ := second hp hp' scale h hk hcut (fun M : ↥H ↦ M.val)
    (fun M ↦ hb.good _ M.property) (fun M ↦ hb.long _ M.property) hf
  refine ⟨U, hu, ?_⟩
  intro Y hy M hm
  refine (hkeep ⟨M, hm⟩).trans (Nat.cast_le.mpr (card_le_card ?_))
  intro e he
  obtain ⟨he, he₁, he₂⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨he, hy he₁, hy he₂⟩

end

end

end Chvatal.Join.Sample
