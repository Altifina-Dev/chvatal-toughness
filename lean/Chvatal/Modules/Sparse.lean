import Chvatal.Modules.Levels
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Sparsity within a level

A subgraph with too many edges still has positive excess after
deleting a vertex of degree less than the ceiling of the density
threshold. Repeated deletion therefore yields an available patch.
-/

namespace Chvatal.Modules

open Finset SimpleGraph ShortTrees
open scoped Classical

noncomputable section

variable {V : Type*} [DecidableEq V] [Fintype V] {G K : SimpleGraph V}
    {X D : Finset V} {b f : ℕ}

def volume (K : SimpleGraph V) (X : Finset V) := ∑ x ∈ X, (offers K X x).card

omit [DecidableEq V] [Fintype V] in
lemma vol_mono (K : SimpleGraph V) (X : Finset V) :
    volume K X ≤ X.card * X.card := by
  refine le_trans (sum_le_sum (g := fun _ ↦ X.card)
    (fun x _ ↦ card_le_card (filter_subset _ _))) ?_
  simp

omit [Fintype V] in
lemma vol_insert {v : V} (hv : v ∉ X) :
    volume K (insert v X) = volume K X + 2 * (offers K X v).card := by
  have hh (x : V) : (offers K (insert v X) x).card =
      (offers K X x).card + if K.Adj v x then 1 else 0 := by
    by_cases h : K.Adj x v
    · have he : offers K (insert v X) x = insert v (offers K X x) := by
        ext y
        by_cases hy : y = v
        · subst y
          exact iff_of_true (mem_filter.mpr ⟨mem_insert_self _ _, h⟩) (mem_insert_self _ _)
        · simp [offers, hy]
      rw [he, card_insert_of_notMem (fun hv' : v ∈ offers K X x ↦ hv (mem_filter.mp hv').1), ite_eq_left h.symm]
    · have he : offers K (insert v X) x = offers K X x := by
        ext y
        by_cases hy : y = v
        · subst y
          simp [offers, h]
        · simp [offers, hy]
      rw [he, ite_eq_right (fun h' ↦ h h'.symm), add_zero]
  unfold volume
  rw [sum_insert hv, hh, sum_congr rfl (fun x _ ↦ hh x), sum_add_distrib, ← sum_filter]
  have he : X.filter (K.Adj v) = offers K X v := rfl
  rw [he]
  simp [two_mul]
  omega

omit [Fintype V] in
lemma dense_patch {X : Finset V} {δ : ℝ} (hb : b = ⌈δ⌉₊)
    (hkg : K ≤ G) (hmax : ∀ x ∈ X, (offers K X x).card ≤ f)
    (hvol : 2 * δ * X.card < (volume K X : ℝ)) :
    ∃ D ⊆ X, Patch G b f D := by
  by_cases hh : ∀ x ∈ X, b ≤ (offers K X x).card
  · have hn : X.Nonempty := by
      by_contra hn
      simp [not_nonempty_iff_eq_empty.mp hn, volume] at hvol
    exact ⟨X, Subset.refl _, hn, K, hkg, fun x hx ↦ ⟨hh x hx, hmax x hx⟩⟩
  push Not at hh
  obtain ⟨x, hx, hd⟩ := hh
  let Y := X.erase x
  have he : insert x Y = X := insert_erase hx
  have hxy : x ∉ Y := notMem_erase _ _
  have hs : Y ⊆ X := erase_subset _ _
  have hmono (v : V) : (offers K Y v).card ≤ (offers K X v).card :=
    card_le_card (filter_subset_filter _ hs)
  have he' : volume K X = volume K Y + 2 * (offers K Y x).card := by
    conv => lhs; rw [← he]
    exact vol_insert hxy
  have hc : X.card = Y.card + 1 := by
    conv => lhs; rw [← he]
    exact card_insert_of_notMem hxy
  have h' : ((offers K Y x).card : ℝ) < δ := by
    rw [hb] at hd
    exact Nat.lt_ceil.mp ((hmono _).trans_lt hd)
  have hy : 2 * δ * Y.card < (volume K Y : ℝ) := by
    rw [he', hc] at hvol
    push_cast at hvol
    linarith
  obtain ⟨D, hD, hp⟩ := dense_patch hb hkg
    (fun v hv ↦ (hmono v).trans (hmax v (hs hv))) hy
  exact ⟨D, hD.trans hs, hp⟩
termination_by X.card
decreasing_by exact card_erase_lt_of_mem hx

omit [DecidableEq V] [Fintype V] in
lemma volume_edges (K : SimpleGraph V) (X : Finset V) :
    volume K X = 2 * ((K.induce (↑X : Set V)).edgeFinset).card := by
  rw [← sum_degrees_eq_twice_card_edges]
  unfold volume
  rw [← Finset.sum_attach]
  change ∑ x ∈ X.attach, (offers K X x.val).card =
    ∑ y : ↥X, (K.induce (↑X : Set V)).degree y
  have he : (univ : Finset ↥X) = X.attach := by ext; simp
  rw [he]
  refine sum_congr rfl ?_
  intro x _
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  rw [← card_image_of_injective ((K.induce (↑X : Set V)).neighborFinset x) Subtype.val_injective]
  congr 1
  ext v
  constructor
  · intro hv
    obtain ⟨hv, hv'⟩ := mem_filter.mp hv
    exact mem_image.mpr ⟨⟨v, hv⟩, Set.mem_toFinset.mpr hv', rfl⟩
  · intro hv
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hv
    have hza : (K.induce (↑X : Set V)).Adj x z := (mem_neighborFinset _ _ _).mp hz
    exact mem_filter.mpr ⟨z.property, hza⟩

/-- The universal sparsity inequality on a set. The degree bound
is needed only inside the tested subset itself. -/
def Sparse (G : SimpleGraph V) (D : Finset V) (f m : ℕ) (δ : ℝ) : Prop :=
  ∀ X ⊆ D, X.card ≤ m → ∀ K ≤ G, (∀ x ∈ X, (offers K X x).card ≤ f) →
    (((K.induce (↑X : Set V)).edgeFinset).card : ℝ) ≤ δ * X.card

lemma Levels.sparse {A : Levels V} {H : ℕ → ℕ} {l : ℕ} {δ : ℝ} {M : ℕ → ℕ}
    (hc : ∀ i, 1 ≤ i → i ≤ l → A.Closed G H b f i) (hb : b = ⌈δ⌉₊)
    (h₁ : (M 1 : ℝ) ≤ δ) (hm : ∀ i, 2 ≤ i → i ≤ l → M i ≤ H (i-1))
    (i : ℕ) (hi : 1 ≤ i) (hl : i ≤ l) (hd : ∀ x ∈ D, A.level x = i) :
    Sparse G D f (M i) δ := by
  intro X hx hX K hk hmax
  by_contra! hvol
  have he : 2 * δ * X.card < (volume K X : ℝ) := by
    rw [volume_edges]
    push_cast
    linarith
  by_cases hi' : i = 1
  · subst i
    have hh : (X.card : ℝ) ≤ δ := (Nat.cast_le.mpr hX).trans h₁
    have h' : (volume K X : ℝ) ≤ (X.card : ℝ) * X.card := by exact_mod_cast vol_mono K X
    nlinarith [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg X.card)]
  · obtain ⟨U, hu, hp⟩ := dense_patch hb hk hmax he
    refine (hc (i-1) (by omega) (by omega)).stopPatch U ?_
      ((card_le_card hu).trans (hX.trans (hm i (by omega) hl))) hp
    intro x h
    exact mem_filter.mpr ⟨mem_univ _, by rw [hd x (hx (hu h))]; omega⟩

end

end Chvatal.Modules
