import Chvatal.Join.Initial

/-!
# Enlarging samples in disjoint graphs

A graph on a single part is completed outside that part for the
partition lemma. All vertices added this way are universal, so the
only new independent sets to consider have size at most one.
The subsequent joins take place in the original graph and share
one conflict system, including for lists that meet several parts.
-/

namespace Chvatal.Join.Sample

open Finset ShortTrees SimpleGraph
open scoped Classical

noncomputable section

variable {V B : Type*} [DecidableEq V] [Fintype V] {G F : SimpleGraph V}
    {P L : Finset V} {R Q : ℕ} {r : Parameters}

def complete (G : SimpleGraph V) (L : Finset V) : SimpleGraph V where
  Adj x y := G.Adj x y ∨ x ≠ y ∧ (x ∉ L ∨ y ∉ L)
  symm := ⟨by
    rintro x y (h | ⟨h, hx⟩)
    · exact Or.inl h.symm
    · exact Or.inr ⟨h.symm, hx.symm⟩⟩
  loopless := ⟨by
    rintro x (h | h)
    · exact h.ne rfl
    · exact h.1 rfl⟩

omit [DecidableEq V] [Fintype V] in
lemma complete_induce {U : Finset V} (hu : U ⊆ L) :
    (complete G L).induce (↑U : Set V) = G.induce (↑U : Set V) := by
  ext x y
  constructor
  · rintro (h | ⟨_, h | h⟩)
    · exact h
    · exact (h (hu x.property)).elim
    · exact (h (hu y.property)).elim
  · exact Or.inl

omit [Fintype V] in
lemma complete_expands (hex : Expands G P R) (hne : L.Nonempty)
    (hclosed : ∀ x ∈ L, G.neighborSet x ⊆ (↑L : Set V)) :
    Expands (complete G L) (P ∩ L) R := by
  have hsub {I : Finset V} (hI : I ⊆ L) : I.biUnion (offers G P) ⊆
      I.biUnion (offers (complete G L) (P ∩ L)) := by
    intro x hx
    obtain ⟨y, hy, hx⟩ := mem_biUnion.mp hx
    obtain ⟨hx', he⟩ := mem_filter.mp hx
    exact mem_biUnion.mpr ⟨y, hy, mem_filter.mpr
      ⟨mem_inter.mpr ⟨hx', hclosed _ (hI hy) he⟩, Or.inl he⟩⟩
  intro I hi
  by_cases hs : I ⊆ L
  · have h : G.IsIndepSet (↑I : Set V) := G.isIndepSet_iff.mpr
      (fun x hx y hy hn he ↦ (complete G L).isIndepSet_iff.mp hi hx hy hn (Or.inl he))
    exact (hex I h).trans (card_le_card (hsub hs))
  obtain ⟨x, hx, hx'⟩ := not_subset.mp hs
  have he : I = {x} := by
    apply Subset.antisymm _ (singleton_subset_iff.mpr hx)
    intro y hy
    refine mem_singleton.mpr (by_contra fun hn ↦ ?_)
    exact (complete G L).isIndepSet_iff.mp hi hy hx hn (Or.inr ⟨hn, Or.inr hx'⟩)
  obtain ⟨z, hz⟩ := hne
  have hz' : G.IsIndepSet (↑({z} : Finset V) : Set V) := by
    rw [coe_singleton]
    exact G.isIndepSet_iff.mpr (by simp)
  rw [he]
  refine (hex {z} hz').trans (card_le_card ((hsub (singleton_subset_iff.mpr hz)).trans ?_))
  intro y hy
  obtain ⟨w, hw, hy⟩ := mem_biUnion.mp hy
  have hyv := (mem_filter.mp hy).1
  have hL := (mem_inter.mp hyv).2
  exact mem_biUnion.mpr ⟨x, mem_singleton_self _, mem_filter.mpr
    ⟨hyv, Or.inr ⟨fun h ↦ hx' (h ▸ hL), Or.inl hx'⟩⟩⟩

omit [Fintype V] in
lemma complete_links {K : Finset (Route V)} {b : V → V} (h : Links G P b K) :
    Links (complete G L) P b K := by
  refine ⟨?_, h.joins⟩
  intro p hp
  obtain ⟨hx, hy, hh⟩ := h.valid p hp
  exact ⟨hx, hy, fun c hc ↦ hh c (fun _ hx _ hy he ↦ hc _ hx _ hy (Or.inl he))⟩

lemma local_part (hj : 8 * Q ≤ r.j) (hr : (r.j + 1) * (r.m + r.j) ≤ R)
    (hex : Expands G P R) (hne : L.Nonempty)
    (hclosed : ∀ x ∈ L, G.neighborSet x ⊆ (↑L : Set V)) (hf : F ≤ G)
    (hdeg : ∀ x, (F.neighborSet x).ncard = r.f)
    (hinc : ∀ x, r.μ * r.f ≤ ((F.neighborSet x ∩ (↑P : Set V)).ncard : ℝ))
    (hlam : r.lam ≤ 1) (ht : ToughOn G L r.t) :
    ∃ b : Fin r.j → V → V, (∀ j, Input r G F (P ∩ L) L (b j)) ∧
      ∀ K : Fin r.j → Finset (Route V), (∀ j, Links G (P ∩ L) (b j) (K j)) →
      Separate K → ∀ U : Finset V, U ⊆ L → P ∩ L ⊆ U →
        (∀ j, ∀ p ∈ K j, p.used ⊆ U) → Tough (G.induce (↑U : Set V)) Q := by
  have hc : ∀ x ∈ L, F.neighborSet x ⊆ (↑L : Set V) :=
    fun x hx ↦ (neighborSet_mono hf x).trans (hclosed x hx)
  have hin : ∀ x ∈ L, r.μ * r.f ≤ ((offers F (P ∩ L) x).card : ℝ) := by
    intro x hx
    rw [offers_card, coe_inter, ← Set.inter_assoc,
      Set.inter_eq_self_of_subset_left (Set.inter_subset_left.trans (hc _ hx))]
    exact hinc x
  have hout : ∀ x ∈ P ∩ L, r.lam * r.f ≤ ((offers F L x).card : ℝ) := by
    intro x hx
    rw [offers_card, Set.inter_eq_self_of_subset_left (hc _ (mem_inter.mp hx).2), hdeg]
    exact (mul_le_mul_of_nonneg_right hlam (Nat.cast_nonneg _)).trans (one_mul _).le
  have hp : (P ∩ L).Nonempty := by
    obtain ⟨x, hx⟩ := hne
    have hh := lt_of_lt_of_le (mul_pos r.hμ (Nat.cast_pos.mpr r.hf)) (hin x hx)
    exact (card_pos.mp (Nat.cast_pos.mp hh)).mono (filter_subset _ _)
  obtain ⟨b, hb, hres⟩ := short_trees hp r.hj r.hm (le_refl _) hr (complete_expands hex hne hclosed)
  refine ⟨b, fun j ↦ ⟨hf, fun v ↦ (hdeg v).le, hb j, hp, Or.inl inter_subset_right,
    hin, hout, ht⟩, ?_⟩
  intro K hk hd U hu hpu hin'
  rw [← complete_induce hu]
  intro D hD
  have hh := (Nat.mul_le_mul_right _ hj).trans
    (hres K (fun j ↦ complete_links (hk j)) hd U hpu hin' D hD)
  rw [Nat.mul_assoc] at hh
  omega

/-- The first enlargement for a family of disjoint parts of the graph.
The sample and the budget of two additions per list are global. -/
theorem enlarge [Fintype B] (L : B → Finset V) {lists : Set (Set V)}
    (hj : 8 * Q ≤ r.j) (hr : (r.j + 1) * (r.m + r.j) ≤ R)
    (hex : Expands G P R) (hne : ∀ i, (L i).Nonempty)
    (hdis : ∀ i j, i ≠ j → Disjoint (L i) (L j))
    (hclosed : ∀ i, ∀ x ∈ L i, G.neighborSet x ⊆ (↑(L i) : Set V)) (hf : F ≤ G)
    (hdeg : ∀ x, (F.neighborSet x).ncard = r.f)
    (hinc : ∀ x, r.μ * r.f ≤ ((F.neighborSet x ∩ (↑P : Set V)).ncard : ℝ))
    (hlam : r.lam ≤ 1) (ht : ∀ i, ToughOn G (L i) r.t)
    (hfreq : ∀ x, {y | Together lists x y}.ncard ≤ r.D) :
    ∃ Y : Finset V, P ⊆ Y ∧
      (∀ W ∈ lists, ((↑Y : Set V) ∩ W).ncard ≤ ((↑P : Set V) ∩ W).ncard + 2) ∧
      ∀ U : Finset V, Y ⊆ U → ∀ i, Tough (G.induce (↑(U ∩ L i) : Set V)) Q := by
  choose b hb hres using fun i ↦
    local_part hj hr hex (hne i) (hclosed i) hf hdeg hinc hlam (ht i)
  let D : Family r V B :=
    { G := G, F := F, scope := L, L := L, P := fun k ↦ P ∩ L k.1,
      b := fun k ↦ b k.1 k.2, separate := hdis, supportL := fun _ ↦ Subset.refl _,
      supportP := fun _ ↦ inter_subset_right, input := fun k ↦ hb k.1 k.2,
      outside := fun k l he ↦ by rw [he]; exact sdiff_disjoint,
      lists := lists, frequency := hfreq }
  obtain ⟨T, _, _, hlink, hshort, hsep, hfree⟩ := D.join
  let E := univ.biUnion (fun k ↦ (D.routes T k).biUnion Route.inside)
  have he : ∀ x ∈ E, ∃ k, ∃ p ∈ D.routes T k, x ∈ p.inside := by
    intro x hx
    obtain ⟨k, _, hk⟩ := mem_biUnion.mp hx
    exact ⟨k, mem_biUnion.mp hk⟩
  refine ⟨P ∪ E, subset_union_left, ?_, ?_⟩
  · intro W hw
    have hg : ((↑E : Set V) ∩ W).ncard ≤ 2 := by
      by_cases hn : ((↑E : Set V) ∩ W).Nonempty
      case neg => simp [Set.not_nonempty_iff_eq_empty.mp hn]
      obtain ⟨x, hxe, hxw⟩ := hn
      obtain ⟨k, p, hip, hxp⟩ := he x hxe
      have hsub : (↑E : Set V) ∩ W ⊆ (↑p.inside : Set V) := by
        intro y hy
        obtain ⟨l, q, hjq, hyq⟩ := he y hy.1
        have hh : (k, p) = (l, q) := by
          by_contra hn
          exact (hfree _ _ _ hip _ hjq hn).2 x hxp y hyq ⟨W, hw, hxw, hy.2⟩
        exact (Prod.mk.inj hh).2 ▸ hyq
      have hc := Set.ncard_le_ncard hsub
      rw [Set.ncard_coe_finset] at hc
      exact hc.trans (hshort _ _ hip).inside.2
    rw [coe_union, Set.union_inter_distrib_right]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left hg _)
  · intro U hu i
    have hpu := (union_subset_iff.mp hu).1
    have heu := (union_subset_iff.mp hu).2
    have hs : P ∩ L i ⊆ U ∩ L i := inter_subset_inter hpu (Subset.refl _)
    refine hres i (fun j ↦ D.routes T (i, j)) (fun j ↦ hlink (i, j)) (hsep i) _
      inter_subset_right hs ?_
    intro j p hp
    have h' := (hlink (i, j)).valid p hp
    refine insert_subset (hs h'.1) (insert_subset (hs h'.2.1) ?_)
    intro x hx
    exact mem_inter.mpr ⟨heu (mem_biUnion.mpr
      ⟨(i, j), mem_univ _, mem_biUnion.mpr ⟨p, hp, hx⟩⟩),
      (mem_sdiff.mp ((hshort (i, j) _ hp).inside.1 hx)).1⟩

end

end Chvatal.Join.Sample
