import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Local Hall lemma for lists of distinct edges

The indices distinguish parallel edges. A Hall violation yields a set
of listed edges in which every subset of either side has high total
degree. To find it, maximize the edge count minus a fixed cost per
endpoint, counting the two sides separately. Alternating the two
directions now gives large sets of left vertices at every even radius.
-/

noncomputable section

namespace Chvatal.LocalHall

open Finset
open scoped Classical

variable {V E : Type*} {tail head : E → V} {A : Finset E}
    {B : V → ℕ → Finset V} {Y : Set V} {r p : ℕ} {D L b d : ℝ}

def score (tail head : E → V) (d : ℝ) (A : Finset E) :=
  (A.card : ℝ) - d * ((A.image tail).card + ((A.image head).card : ℝ))

def Dense (tail head : E → V) (d : ℝ) (A : Finset E) : Prop :=
  ∀ C ⊆ A, score tail head d C ≤ score tail head d A

theorem Dense.swap (h : Dense tail head d A) : Dense head tail d A := by
  intro C hC
  simpa only [score, add_comm] using h C hC

theorem Dense.total (h : Dense tail head d A) (hd : 0 ≤ d)
    {T : Finset V} (ht : T ⊆ A.image tail) :
    d * T.card ≤ ((A.filter fun e => tail e ∈ T).card : ℝ) := by
  let C := A.filter fun e => tail e ∉ T
  have hc : C ⊆ A := filter_subset _ _
  have hx : (C.image tail).card + T.card ≤ (A.image tail).card := by
    have hh : Disjoint (C.image tail) T := by
      refine disjoint_left.mpr ?_
      intro v hv hv'
      obtain ⟨e, he, rfl⟩ := mem_image.mp hv
      exact (mem_filter.mp he).2 hv'
    rw [← card_union_of_disjoint hh]
    exact card_le_card (union_subset (image_mono tail hc) ht)
  have hy := card_le_card (image_mono head hc)
  have he : (A.filter fun e => tail e ∈ T).card + C.card = A.card :=
    card_filter_add_card_filter_not _
  have hxy : ((C.image tail).card : ℝ) + T.card + (C.image head).card ≤
      ((A.image tail).card : ℝ) + (A.image head).card := by exact_mod_cast Nat.add_le_add hx hy
  have he' : ((A.filter fun e => tail e ∈ T).card : ℝ) + C.card = A.card := by exact_mod_cast he
  have hs := h C hc
  unfold score at hs
  linarith only [hs, he', mul_le_mul_of_nonneg_left hxy hd]

variable [Fintype E]

def Sparse (tail head : E → V) (B : V → ℕ → Finset V) (r : ℕ) (L : ℝ) : Prop :=
  ∀ x S, S ⊆ B x r →
    ({e | tail e ∈ S ∧ head e ∈ S}.ncard : ℝ) ≤ L * (S : Finset V).card

omit [Fintype E] in
theorem Sparse.swap (h : Sparse tail head B r L) : Sparse head tail B r L := by
  intro x S hs
  simpa only [and_comm] using h x S hs

private theorem advance (h : Dense tail head (2 * L * b) A)
    (hL : 0 < L) (hb : 2 ≤ b) (hsp : Sparse tail head B r L)
    (hm : ∀ x, Monotone (B x)) (hs : ∀ x n e, tail e ∈ B x n → head e ∈ B x (n + 1))
    (x : V) {n : ℕ} (hn : n < r) :
    b * ((A.image tail ∩ B x n).card : ℝ) ≤ ((A.image head ∩ B x (n+1)).card : ℝ) := by
  let T := A.image tail ∩ B x n
  let U := A.image head ∩ B x (n+1)
  have hT : T ⊆ B x r := inter_subset_right.trans (hm x hn.le)
  have hU : U ⊆ B x r := inter_subset_right.trans (hm x hn)
  have hsub : (↑(A.filter fun e => tail e ∈ T) : Set E) ⊆
      {e | tail e ∈ T ∪ U ∧ head e ∈ T ∪ U} := by
    intro e he
    obtain ⟨he, ht⟩ := mem_filter.mp he
    exact ⟨mem_union_left _ ht, mem_union_right _ (mem_inter.mpr
      ⟨mem_image_of_mem _ he, hs _ _ _ (mem_inter.mp ht).2⟩)⟩
  have hc := Set.ncard_le_ncard hsub
  rw [Set.ncard_coe_finset] at hc
  have hu : ((T ∪ U).card : ℝ) ≤ (T.card : ℝ) + U.card := by exact_mod_cast card_union_le T U
  have hl := h.total (by positivity) (show T ⊆ A.image tail from inter_subset_left)
  have h₀ := hl.trans ((Nat.cast_le.mpr hc).trans
    ((hsp x _ (union_subset hT hU)).trans (mul_le_mul_of_nonneg_left hu hL.le)))
  have ht := le_mul_of_one_le_left (Nat.cast_nonneg (α := ℝ) T.card) (show 1 ≤ b by linarith)
  change b * T.card ≤ (U.card : ℝ)
  apply le_of_mul_le_mul_left _ hL
  linarith only [h₀, mul_le_mul_of_nonneg_left ht hL.le]

theorem grow (h : Dense tail head (2 * L * b) A)
    (hL : 0 < L) (hb : 2 ≤ b) (hsp : Sparse tail head B r L)
    (hm : ∀ x, Monotone (B x)) (hs : ∀ x n e, tail e ∈ B x n → head e ∈ B x (n + 1))
    (hs' : ∀ x n e, head e ∈ B x n → tail e ∈ B x (n + 1))
    (x : V) (hx : x ∈ A.image tail) (hc : x ∈ B x 0)
    (i : ℕ) (hi : 2 * i ≤ r) : b ^ (2 * i) ≤ ((A.image tail ∩ B x (2*i)).card : ℝ) := by
  induction i with
  | zero =>
    rw [Nat.mul_zero, pow_zero]
    exact_mod_cast (show 1 ≤ (A.image tail ∩ B x 0).card from
      card_pos.mpr ⟨x, mem_inter.mpr ⟨hx, hc⟩⟩)
  | succ i ih =>
    rw [Nat.mul_succ] at hi ⊢
    rw [pow_succ', pow_succ']
    have h₁ := advance h hL hb hsp hm hs x (show 2*i < r by omega)
    have h₂ := advance h.swap hL hb hsp.swap hm hs' x (show 2*i+1 < r by omega)
    have hb' : 0 ≤ b := by linarith
    exact (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
      (ih (by omega)) hb').trans h₁) hb').trans h₂

private theorem witness {X : Finset V} (hX : (↑X : Set V) ⊆ Y)
    (hdeg : ∀ y ∈ Y, D ≤ ({e | tail e = y}.ncard : ℝ)) (hd : 0 < d)
    (hD : d * (p + 1 : ℝ) ≤ D)
    (hsmall : ((univ.filter fun e => tail e ∈ X).image head).card < X.card * p) :
    ∃ I : Finset E, I.Nonempty ∧ (↑(I.image tail) : Set V) ⊆ Y ∧ Dense tail head d I := by
  let J := univ.filter fun e => tail e ∈ X
  have hsub : J.image tail ⊆ X := by
    intro y hy
    obtain ⟨e, he, rfl⟩ := mem_image.mp hy
    exact (mem_filter.mp he).2
  have hsum : D * X.card ≤ (J.card : ℝ) := by
    have hh (y) (hy : y ∈ X) : D ≤ ((univ.filter fun e => tail e = y).card : ℝ) := by
      rw [← Set.ncard_coe_finset, show (↑(univ.filter fun e => tail e = y) : Set E) =
        {e | tail e = y} by ext; simp]
      exact hdeg y (hX hy)
    have hs := sum_le_sum hh
    rw [sum_const, nsmul_eq_mul, ← Nat.cast_sum, sum_card_fiberwise_eq_card_filter univ X tail, mul_comm] at hs
    exact hs
  have hn : (J.image head).card < X.card * p := hsmall
  have hh : ((J.image tail).card : ℝ) + (J.image head).card < (X.card : ℝ) + X.card * p := by
    exact_mod_cast Nat.add_lt_add_of_le_of_lt (card_le_card hsub) hn
  have hp : 0 < score tail head d J := by
    unfold score
    linarith only [hsum, mul_lt_mul_of_pos_left hh hd,
      mul_le_mul_of_nonneg_right hD (Nat.cast_nonneg (α := ℝ) X.card)]
  obtain ⟨I, hi, hmax⟩ := exists_max_image J.powerset (score tail head d)
    ⟨J, mem_powerset.mpr (Subset.refl _)⟩
  have hi' := mem_powerset.mp hi
  refine ⟨I, ?_, ?_, fun C hC => hmax C (mem_powerset.mpr (hC.trans hi'))⟩
  · have hh' := hp.trans_le (hmax _ (mem_powerset.mpr (Subset.refl _)))
    by_contra hn
    simp [not_nonempty_iff_eq_empty.mp hn, score] at hh'
  · exact fun _ hy => hX (hsub (image_mono tail hi' hy))

variable [Fintype V]

/-- Every vertex in Y receives p different neighbors and each neighbor
is used once at most. Distinct indices may encode parallel edges. -/
theorem assign (tail head : E → V) (Y : Set V) (B : V → ℕ → Finset V)
    (hc : ∀ x, x ∈ B x 0) (hm : ∀ x, Monotone (B x))
    (hs : ∀ x n e, tail e ∈ B x n → head e ∈ B x (n + 1))
    (hs' : ∀ x n e, head e ∈ B x n → tail e ∈ B x (n + 1))
    (hdeg : ∀ y ∈ Y, D ≤ ({e | tail e = y}.ncard : ℝ))
    (hsp : Sparse tail head B r L) (hL : 0 < L) (hb : 2 ≤ b)
    (hD : 2 * L * (p + 1 : ℝ) * b ≤ D)
    (hsmall : ∀ x, ((Y ∩ ↑(B x r)).ncard : ℝ) < b ^ (r - 1) / 2) :
    ∃ a : ↥Y × Fin p ↪ V, ∀ u, ∃ e, tail e = u.1.val ∧ head e = a u := by
  let N (u : ↥Y × Fin p) := (univ.filter fun e => tail e = u.1.val).image head
  have hall (T : Finset (↥Y × Fin p)) : T.card ≤ (T.biUnion N).card := by
    by_contra! hbad
    let X := T.image fun u => u.1.val
    have hx : (↑X : Set V) ⊆ Y := by
      intro y hy
      obtain ⟨u, _, rfl⟩ := mem_image.mp hy
      exact u.1.property
    have ht : T.card ≤ X.card * p := by
      let f (u : ↥Y × Fin p) := (u.1.val, u.2)
      have hi : Function.Injective f :=
        fun _ _ h => Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Prod.mk.inj h).2
      have hh : T.image f ⊆ X ×ˢ (univ : Finset (Fin p)) := by
        intro z hz
        obtain ⟨u, hu, rfl⟩ := mem_image.mp hz
        exact mem_product.mpr ⟨mem_image_of_mem _ hu, mem_univ _⟩
      have hh' := card_le_card hh
      rwa [card_image_of_injective _ hi, card_product, card_univ, Fintype.card_fin] at hh'
    have hN : (univ.filter fun e => tail e ∈ X).image head ⊆ T.biUnion N := by
      intro y hy
      obtain ⟨e, he, rfl⟩ := mem_image.mp hy
      obtain ⟨u, hu, heq⟩ := mem_image.mp (mem_filter.mp he).2
      exact mem_biUnion.mpr ⟨u, hu, mem_image.mpr
        ⟨e, mem_filter.mpr ⟨mem_univ _, heq.symm⟩, rfl⟩⟩
    have hd : 0 < 2 * L * b := by positivity
    obtain ⟨I, hi, hI, hg⟩ := witness hx hdeg hd
      (show 2 * L * b * (p + 1 : ℝ) ≤ D by rwa [mul_right_comm])
      ((card_le_card hN).trans_lt (hbad.trans_le ht))
    obtain ⟨e, he⟩ := hi
    let x := tail e
    have hl := grow hg hL hb hsp hm hs hs' x (mem_image_of_mem _ he) (hc x)
      (r / 2) (by omega)
    have hsub : (↑(I.image tail ∩ B x (2 * (r / 2))) : Set V) ⊆ Y ∩ ↑(B x r) := by
      intro v hv
      exact ⟨hI (mem_inter.mp hv).1, hm x (by omega) (mem_inter.mp hv).2⟩
    have hh := Set.ncard_le_ncard hsub
    rw [Set.ncard_coe_finset] at hh
    have hu := (hl.trans (Nat.cast_le.mpr hh)).trans_lt (hsmall x)
    have hh' : b ^ (r - 1) ≤ b ^ (2 * (r / 2)) :=
      pow_le_pow_right₀ (by linarith) (by omega)
    linarith [show 0 ≤ b ^ (r - 1) by positivity]
  obtain ⟨f, hi, hf⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).mp hall
  refine ⟨⟨f, hi⟩, fun u => ?_⟩
  obtain ⟨e, he, he'⟩ := mem_image.mp (hf u)
  exact ⟨e, (mem_filter.mp he).2, he'⟩

end Chvatal.LocalHall
