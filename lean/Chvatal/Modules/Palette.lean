import Chvatal.Modules.Colors
import Chvatal.Modules.Union

/-!
# Simultaneous colors on an available set

Two sorts of tests are combined in one application of the
sampling observation. The ordinary lists need only have half
of their entries available. Expansion lists are supplied by
a graph embedded entirely within the available set.
-/

namespace Chvatal.Modules.Probabilities

open Finset SimpleGraph ShortTrees Join.Sample LocalLemma
open scoped Classical

noncomputable section

universe u v

variable {V W I J : Type u} [DecidableEq V] [Fintype V] [Fintype I] [Fintype J]
    {C : Type v} [Fintype C] {p : C → ℝ} {a : ℝ} {ℓ R T : ℕ} {S : I → Finset V}
    {X : Finset V} {n : I → ℕ} {A : J → Finset V} {m : J → ℕ}

def ColoredOn (p : C → ℝ) (X : Finset V) (S : I → Finset V) (Y : C → Finset V) : Prop :=
  (∀ c, Y c ⊆ X) ∧ Pairwise (fun i j ↦ Disjoint (Y i) (Y j)) ∧ ∀ i c,
    p c * (S i ∩ X).card / 2 ≤ (((S i) ∩ Y c).card : ℝ) ∧
      (((S i) ∩ Y c).card : ℝ) ≤ 2 * p c * (S i ∩ X).card

omit [Fintype C] in
lemma mixed (h : Palette.{u,v} a p ℓ) (hs : Ordinary ℓ S n)
    (hx : ∀ i, n i ≤ 2 * (S i ∩ X).card)
    (hA : ∀ j, A j ⊆ X) (hm : ∀ j, (A j).card = m j) (hl : ∀ j, ℓ ≤ m j)
    (hf : ∀ x r, 2 * ((tests A m x r).card : ℝ) ≤ Real.exp (rate a * r / 2)) :
    ∃ Y : C → Finset V, ColoredOn p X S Y ∧
      ∀ j c, p c * (A j).card / 2 ≤ ((A j ∩ Y c).card : ℝ) := by
  let L (i : I) := S i ∩ X
  have hh : Ordinary ℓ L n := by
    refine ⟨fun i ↦ (card_le_card inter_subset_left).trans (hs.size i), hs.long, ?_⟩
    intro x r
    refine (card_le_card ?_).trans (hs.incidence x r)
    intro i hi
    obtain ⟨hz, hr⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_inter.mp (mem_filter.mp hz).2).1⟩, hr⟩
  let F : I ⊕ J → Finset V := Sum.elim L A
  let N : I ⊕ J → ℕ := Sum.elim n m
  have ht : ∀ x r, ((tests F N x r).card : ℝ) ≤ Real.exp (rate a * r / 2) := by
    intro x r
    let f : I ⊕ J → I × Bool ⊕ J := Sum.elim (fun i ↦ .inl (i, true)) Sum.inr
    refine le_trans (Nat.cast_le.mpr ?_) (test_bound hh h.bulk hf x r)
    apply card_le_card_of_injOn f
    · rintro (i | j) hi <;> simpa [f, F, N, tests, testsAt] using hi
    · rintro (i | j) _ (k | l) _ he <;> simp [f] at he ⊢ <;> assumption
  have hsize : ∀ z, (F z).card ≤ 2 * N z := by
    rintro (i | j)
    · exact (hh.size i).trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
    · exact (hm j).le.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
  have havail : ∀ z, N z ≤ 2 * (F z).card := by
    rintro (i | j)
    · exact hx i
    · exact (hm j).ge.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
  have hlong : ∀ z, ℓ ≤ N z := by
    rintro (i | j)
    · exact hs.long i
    · exact hl j
  obtain ⟨U, hd, hu⟩ := h.choose F N hlong hsize havail ht
  refine ⟨fun c ↦ X ∩ U c, ⟨fun _ ↦ inter_subset_left, ?_, ?_⟩, ?_⟩
  · intro c d hne
    exact (hd hne).mono inter_subset_right inter_subset_right
  · intro i c
    rw [← inter_assoc]
    exact hu (.inl i) c
  · intro j c
    rw [← inter_assoc, inter_eq_left.mpr (hA j)]
    exact (hu (.inr j) c).1

variable [DecidableEq W] [Fintype W] {G : SimpleGraph W}

lemma colored_expansion (h : Palette.{u,v} a p ℓ) (hp : Probabilities p a) (hs : Ordinary ℓ S n)
    (hx : ∀ i, n i ≤ 2 * (S i ∩ X).card)
    (e : W ↪ V) (he : ∀ x, e x ∈ X)
    (ht : ℓ ≤ T) (hr : 50 * (R : ℝ) ≤ a / 2 * (49 * T))
    (hex : ∀ I : Set W, G.IsIndepSet I → 100 * T * I.ncard ≤ (neighbors G I).ncard) :
    ∃ Y : C → Finset V, ColoredOn p X S Y ∧ ∀ c, Expands G (part e (Y c)) R := by
  obtain ⟨H, L, hs', hf, hc⟩ := independent_lists (h.pos.trans ht) hex
  let A (D : ↥H) := ((L D.val).toFinset).image e
  let m (D : ↥H) := (L D.val).ncard
  have heq (D : ↥H) : (A D).card = m D := by
    unfold A
    rw [card_image_of_injective _ e.injective, ← Set.ncard_coe_finset, Set.coe_toFinset]
  have hlen : ∀ D, ℓ ≤ m D := by
    intro D
    obtain ⟨hd, hd', _⟩ := hs' D.val D.property
    exact ht.trans ((Nat.le_mul_of_pos_right _ hd).trans_eq hd'.symm)
  have hfreq : ∀ x r, 2 * ((tests A m x r).card : ℝ) ≤ Real.exp (rate a * r / 2) := by
    intro x r
    by_cases hz : (tests A m x r).Nonempty
    case neg =>
      rw [not_nonempty_iff_eq_empty.mp hz]
      simpa using (Real.exp_pos (rate a * r / 2)).le
    obtain ⟨D, hd⟩ := hz
    obtain ⟨hd', hD, _⟩ := hs' D.val D.property
    have hr' : r = T * D.val.ncard := (mem_filter.mp hd).2.symm.trans hD
    obtain ⟨y, _, rfl⟩ := mem_image.mp (mem_filter.mp (mem_filter.mp hd).1).2
    rw [hr']
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 2))
      (h.lists _ _ ht hd')
    have hle : (tests A m (e y) (T * D.val.ncard)).card ≤
        (H.filter (fun E ↦ y ∈ L E ∧ (L E).ncard = T * D.val.ncard)).card := by
      apply card_le_card_of_injOn Subtype.val
      · intro E hE
        obtain ⟨he₁, he₂⟩ := mem_filter.mp hE
        obtain ⟨z, hz, hez⟩ := mem_image.mp (mem_filter.mp he₁).2
        rw [e.injective hez] at hz
        exact mem_filter.mpr ⟨E.property, Set.mem_toFinset.mp hz, he₂⟩
      · exact Subtype.val_injective.injOn
    exact_mod_cast hle.trans (hf _ _ hd')
  have hA (D) : A D ⊆ X := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := mem_image.mp hx
    exact he y
  obtain ⟨Y, hy, hkeep⟩ := mixed h hs hx hA heq hlen hfreq
  refine ⟨Y, hy, ?_⟩
  intro c
  apply Join.expands_of_lists (by linarith [hp.pos]) hr hc
  intro D hd
  let E : ↥H := ⟨D, hd⟩
  have hm := hkeep E c
  have hi : A E ∩ Y c = ((L D).toFinset ∩ part e (Y c)).image e := by
    ext x
    constructor
    · intro hx
      obtain ⟨hx', hy'⟩ := mem_inter.mp hx
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hx'
      exact mem_image.mpr ⟨z, mem_inter.mpr ⟨hz, mem_part.mpr hy'⟩, rfl⟩
    · intro hx
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
      exact mem_inter.mpr ⟨mem_image_of_mem _ (mem_inter.mp hz).1, mem_part.mp (mem_inter.mp hz).2⟩
  rw [hi, heq, card_image_of_injective _ e.injective, ← Set.ncard_coe_finset,
    coe_inter, Set.coe_toFinset] at hm
  change p c * (L D).ncard / 2 ≤ _ at hm
  linarith only [hm, mul_le_mul_of_nonneg_right (hp.lower c) (Nat.cast_nonneg (L D).ncard)]

end

end Chvatal.Modules.Probabilities
