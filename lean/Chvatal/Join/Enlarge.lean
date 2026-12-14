import Chvatal.Join
import Chvatal.DegreeTree.Attachments

/-!
# Enlarging a sampled starting set

This is the deterministic use of Sections 4.2 and 4.3 in Section 4.4.
A sample with sufficient factor neighborhoods and independent-set
expansion can be enlarged to a tough set, gaining at most two vertices
on each list. The enlargement admits a subcubic tree and the outside
vertices attach as leaves with bounded load.
-/

namespace Chvatal.Join

open Finset ShortTrees
open scoped Classical

variable {V : Type*} [DecidableEq V] [Fintype V] {G F : SimpleGraph V}
    {P : Finset V} {q R : ℕ} {t : ℝ}

omit [DecidableEq V] in
lemma tough_on_univ (h : Tough G q) (ht : t ≤ q) :
    ToughOn G univ t := by
  intro Z hZ
  let W := (↑(univ : Finset V) : Set V)
  let A := Subtype.val '' Z
  let H := (G.induce W).induce Zᶜ
  let f : G.induce Aᶜ →g H :=
    ⟨fun x ↦ ⟨⟨x.val, mem_univ _⟩, fun hx ↦ x.property ⟨_, hx, rfl⟩⟩, fun hx ↦ hx⟩
  have hf : Function.Surjective (SimpleGraph.ConnectedComponent.map f) := by
    intro z
    obtain ⟨v, rfl⟩ := z.exists_rep
    have hv : v.val.val ∈ Aᶜ := by
      rintro ⟨w, hw, he⟩
      exact v.property (Subtype.ext he ▸ hw)
    exact ⟨(G.induce Aᶜ).connectedComponentMk ⟨v.val.val, hv⟩, rfl⟩
  have hc := Nat.card_le_card_of_surjective _ hf
  have hh := h A (hZ.trans hc)
  unfold A at hh
  rw [Set.ncard_image_of_injective _ Subtype.val_injective] at hh
  have hq := (Nat.mul_le_mul_left q hc).trans hh
  exact (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _)).trans (by exact_mod_cast hq)

omit [Fintype V] in
lemma offers_union (G : SimpleGraph V) (P I : Finset V) :
    (↑(I.biUnion (offers G P)) : Set V) = neighbors G (↑I : Set V) ∩ ↑P := by
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, hx⟩ := mem_biUnion.mp hx
    obtain ⟨hx', he⟩ := mem_filter.mp hx
    exact ⟨⟨y, hy, he⟩, hx'⟩
  · rintro ⟨⟨y, hy, he⟩, hx⟩
    exact mem_biUnion.mpr ⟨y, hy, mem_filter.mpr ⟨hx, he⟩⟩

omit [DecidableEq V] [Fintype V] in
lemma offers_card (F : SimpleGraph V) (P : Finset V) (x : V) :
    (offers F P x).card = (F.neighborSet x ∩ (↑P : Set V)).ncard := by
  rw [← Set.ncard_coe_finset]
  have h : (↑(offers F P x) : Set V) = F.neighborSet x ∩ (↑P : Set V) := by
    ext y
    exact mem_filter.trans and_comm
  rw [h]

omit [Fintype V] in
/-- Use the covering conclusion of the independent-list lemma after
the sample has retained an α fraction of each list. -/
theorem expands_of_lists {T : ℕ} {α : ℝ} (ha : 0 ≤ α)
    (hsize : 50 * (R : ℝ) ≤ α * (49 * T))
    {H : Finset (Set V)} {L : Set V → Set V}
    (hcover : ∀ I : Set V, G.IsIndepSet I → ∃ U : Finset (Set V),
      U ⊆ H ∧ (∀ D ∈ U, L D ⊆ neighbors G I) ∧
      (∀ D ∈ U, ∀ E ∈ U, D ≠ E → Disjoint (L D) (L E)) ∧
      49 * T * I.ncard ≤ 50 * ∑ D ∈ U, (L D).ncard)
    (hretain : ∀ D ∈ H, α * (L D).ncard ≤
      (((L D) ∩ (↑P : Set V)).ncard : ℝ)) : Expands G P R := by
  intro I hi
  obtain ⟨U, hU, hsub, hdis, hsum⟩ := hcover _ hi
  let A (D : Set V) := (L D ∩ (↑P : Set V)).toFinset
  have hd : (↑U : Set (Set V)).PairwiseDisjoint A := by
    intro D hD E hE hne
    refine disjoint_left.mpr ?_
    intro x h₁ h₂
    exact Set.disjoint_left.mp (hdis D hD E hE hne)
      (Set.mem_toFinset.mp h₁).1 (Set.mem_toFinset.mp h₂).1
  have hs : U.biUnion A ⊆ I.biUnion (offers G P) := by
    intro x hx
    obtain ⟨D, hD, hx⟩ := mem_biUnion.mp hx
    obtain ⟨h₁, h₂⟩ := Set.mem_toFinset.mp hx
    obtain ⟨v, hv, he⟩ := hsub _ hD h₁
    exact mem_biUnion.mpr ⟨v, hv, mem_filter.mpr ⟨h₂, he⟩⟩
  have hh : α * (∑ D ∈ U, (L D).ncard : ℕ) ≤ ((U.biUnion A).card : ℝ) := by
    rw [card_biUnion hd, Nat.cast_sum, Nat.cast_sum, mul_sum]
    apply sum_le_sum
    intro D hD
    rw [← Set.ncard_coe_finset, Set.coe_toFinset]
    exact hretain _ (hU hD)
  rw [Set.ncard_coe_finset] at hsum
  have hl : 49 * (T : ℝ) * I.card ≤ 50 * (∑ D ∈ U, (L D).ncard : ℕ) := by
    exact_mod_cast hsum
  have hu : (R : ℝ) * I.card ≤ ((U.biUnion A).card : ℝ) := by
    linarith only [mul_le_mul_of_nonneg_right hsize (Nat.cast_nonneg I.card),
      mul_le_mul_of_nonneg_left hl ha, hh]
  exact le_trans (by exact_mod_cast hu : R * I.card ≤ (U.biUnion A).card) (card_le_card hs)

/-- In an ordinary family, summing over the f possible lengths gives
at most f^5 lists through a vertex and at most f^6 vertices in them. -/
theorem ordinary_frequency (H : Finset (Set V)) (f : ℕ)
    (hsize : ∀ W ∈ H, 0 < W.ncard ∧ W.ncard ≤ f)
    (hcount : ∀ x : V, ∀ n : ℕ, (H.filter (fun W ↦ x ∈ W ∧ W.ncard = n)).card ≤ n ^ 4)
    (x : V) : {y | Together (↑H : Set (Set V)) x y}.ncard ≤ f ^ 6 := by
  let A := H.filter (fun W ↦ x ∈ W)
  let B := (range f).image Nat.succ
  have hB : B.card = f := by
    unfold B
    rw [card_image_of_injective _ Nat.succ_injective, card_range]
  have hA : A.card ≤ f * f ^ 4 := by
    have hsub : ∀ W ∈ A, W.ncard ∈ B := by
      intro W hw
      obtain ⟨hl, hh⟩ := hsize W (mem_filter.mp hw).1
      exact mem_image.mpr ⟨W.ncard - 1, mem_range.mpr (by omega), by omega⟩
    have hh := sum_card_fiberwise_eq_card_filter A B Set.ncard
    rw [filter_eq_self.mpr hsub] at hh
    have hf : (∑ _n ∈ B, f ^ 4) = f * f ^ 4 :=
      (sum_const_nat (fun _ _ ↦ rfl)).trans (by rw [hB])
    rw [← hh, ← hf]
    apply sum_le_sum
    intro n hn
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hn
    have hle : m.succ ≤ f := mem_range.mp hm
    have h := (hcount x m.succ).trans (Nat.pow_le_pow_left hle 4)
    simpa [A, filter_filter] using h
  have hs : {y | Together (↑H : Set (Set V)) x y} ⊆
      (↑(A.biUnion (fun W ↦ W.toFinset)) : Set V) := by
    rintro y ⟨W, hw, hx, hy⟩
    exact mem_biUnion.mpr ⟨W, mem_filter.mpr ⟨hw, hx⟩, Set.mem_toFinset.mpr hy⟩
  have h := Set.ncard_le_ncard hs
  rw [Set.ncard_coe_finset] at h
  refine h.trans (card_biUnion_le.trans ?_)
  have hf : (∑ _W ∈ A, f) = A.card * f := sum_const_nat (fun _ _ ↦ rfl)
  have hc : (∑ W ∈ A, W.toFinset.card) ≤ ∑ _W ∈ A, f := by
    apply sum_le_sum
    intro W hw
    rw [← Set.ncard_coe_finset, Set.coe_toFinset]
    exact (hsize _ (mem_filter.mp hw).1).2
  rw [hf] at hc
  exact hc.trans ((Nat.mul_le_mul_right f hA).trans (by apply le_of_eq; ring))

/-- The deterministic conclusion after the first sample in Section 4.4.
The second sampling step and its component estimate are separate. -/
theorem finish_sample {r : Parameters} {Q k a : ℕ} {lists : Set (Set V)}
    (hq : 1 ≤ Q) (hj : 8 * Q ≤ r.j) (ha : r.j ≤ a)
    (hr : (r.j + 1) * (r.m + a) ≤ R) (hex : Expands G P R)
    (hp : P.Nonempty) (hf : F ≤ G) (hdeg : ∀ v, (F.neighborSet v).ncard = r.f)
    (hinc : ∀ x, r.μ * r.f ≤ ((F.neighborSet x ∩ (↑P : Set V)).ncard : ℝ))
    (hlam : r.lam ≤ 1) (hk : 1 ≤ r.μ * k)
    (ht : Tough G q) (ht' : r.t ≤ q)
    (hfreq : ∀ x, {y | Together lists x y}.ncard ≤ r.D) :
    ∃ Y : Finset V, P ⊆ Y ∧
      (∀ U : Finset V, Y ⊆ U → Tough (G.induce (↑U : Set V)) Q ∧ Expands G U R) ∧
      (∀ W ∈ lists, ((↑Y : Set V) ∩ W).ncard ≤ ((↑P : Set V) ∩ W).ncard + 2) ∧
      ∃ T ≤ G, T.IsTree ∧ (T.induce (↑Y : Set V)).IsTree ∧
        (∀ v : ↥(↑Y : Set V), ((T.induce (↑Y : Set V)).neighborSet v).ncard ≤ 3) ∧
        (∀ v ∈ Y, (T.neighborSet v).ncard ≤ 3 + k) ∧
        ∀ v ∉ Y, ∃ u ∈ Y, T.neighborSet v = {u} := by
  have hinc' : ∀ x ∈ (univ : Finset V), r.μ * r.f ≤ ((offers F P x).card : ℝ) :=
    fun x _ ↦ by rw [offers_card]; exact hinc x
  have hout : ∀ x ∈ P, r.lam * r.f ≤ ((offers F univ x).card : ℝ) := by
    intro x _
    rw [offers_card, coe_univ, Set.inter_univ, hdeg]
    exact (mul_le_mul_of_nonneg_right hlam (Nat.cast_nonneg _)).trans (one_mul _).le
  obtain ⟨E, _, hlist, hgood⟩ := tough_enlargement hj ha hr hex hp hf
    (fun v ↦ (hdeg v).le) (Or.inl (subset_univ _)) hinc' hout (tough_on_univ ht ht') hfreq
  let Y := P ∪ E
  have hpy : P ⊆ Y := subset_union_left
  refine ⟨Y, hpy, ?_, ?_, ?_⟩
  · intro U hu
    refine ⟨hgood U hu, fun I hi ↦ (hex I hi).trans (card_le_card ?_)⟩
    intro x hx
    obtain ⟨y, hy, hx'⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨y, hy, filter_subset_filter _ (hpy.trans hu) hx'⟩
  · intro W hw
    have hsub : ((↑Y : Set V) ∩ W) ⊆ ((↑P : Set V) ∩ W) ∪ ((↑E : Set V) ∩ W) := by
      intro x hx
      rcases mem_union.mp hx.1 with h | h
      · exact Or.inl ⟨h, hx.2⟩
      · exact Or.inr ⟨h, hx.2⟩
    exact (Set.ncard_le_ncard hsub).trans
      ((Set.ncard_union_le _ _).trans (Nat.add_le_add_left (hlist W hw) _))
  · have hy : (↑Y : Set V).Nonempty := hp.mono hpy
    have hmin : ∀ v ∉ (↑Y : Set V), r.f ≤ (F.neighborSet v ∩ (↑Y : Set V)).ncard * k := by
      intro v _
      have hsub : F.neighborSet v ∩ (↑P : Set V) ⊆ F.neighborSet v ∩ (↑Y : Set V) :=
        fun _ h ↦ ⟨h.1, hpy h.2⟩
      have hh := (hinc v).trans (Nat.cast_le.mpr (Set.ncard_le_ncard hsub))
      have hc : (r.f : ℝ) ≤ ((F.neighborSet v ∩ (↑Y : Set V)).ncard : ℝ) * k := by
        linarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg k),
          mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg r.f)]
      exact_mod_cast hc
    exact (hgood Y (Subset.refl _)).extend_by_leaves hq hy r.hf hf
      (fun v ↦ (hdeg v).le) hmin

/-- Taking the node size first and then the toughness. Each of the two
terms in the path-cost inequality uses at most half the budget. -/
noncomputable def sampleParameters {p : ℝ} {Q f t : ℕ} (hp : 0 < p)
    (hQ : 0 < Q) (hf : 0 < f) (ht : 0 < t)
    (hcost : 8 * (100 * (Q : ℝ)) * (2 + (f : ℝ) ^ 6 + 1 / (p / 2)) ≤ t) :
    Parameters where
  f := f
  j := 100 * Q
  D := f ^ 6
  m := 8 * (100 * Q) * (2 + f ^ 6)
  t := t
  lam := 1
  μ := p / 2
  hf := hf
  hj := by omega
  hm := by positivity
  ht := by positivity
  hμ := by positivity
  hlam := by norm_num
  cost := by
    have ht' : (0 : ℝ) < t := by positivity
    have hm : (0 : ℝ) < 8 * (100 * (Q : ℝ)) * (2 + (f : ℝ)^6) := by positivity
    push_cast
    rw [mul_add]
    apply le_trans (b := 1 / 2 + 1 / 2)
    · apply add_le_add
      · rw [← mul_div_assoc, div_le_iff₀ ht']
        linarith only [hcost]
      · rw [← mul_div_assoc, div_le_iff₀ hm, div_one]
        exact le_of_eq (by ring)
    · norm_num

end Chvatal.Join
