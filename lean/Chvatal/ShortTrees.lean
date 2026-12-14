import Chvatal.ShortTrees.Count

/-!
# Toughness from trees of short paths (Section 4.2)

The label maps give the desired partitions before any connecting
paths are chosen. Any vertex-disjoint family of routes joining their
nodes then gives the deletion bound s times the number of components
at most eight times the deletion size whenever two components remain.
This implies the stated s/100 estimate and its application with s = 100Q.
-/

namespace Chvatal.ShortTrees

open Finset
open scoped Classical

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {P U : Finset V}
    {s m a R : ℕ}

/-- Turn a deletion inside an induced graph into an ambient deletion
and a label for each surviving component. -/
lemma label_components (G : SimpleGraph V) (U : Finset V) (D : Set ↥(↑U : Set V)) :
    ∃ (S : Finset V) (c : V → V), S.card = D.ncard ∧
      ConstantOnEdges G (U \ S) c ∧
      Nat.card ((G.induce (↑U : Set V)).induce Dᶜ).ConnectedComponent ≤
        ((U \ S).image c).card := by
  let W := (↑U : Set V)
  let H := (G.induce W).induce Dᶜ
  let A := Subtype.val '' D
  let S := A.toFinset
  have hs : S.card = D.ncard := by
    rw [← Set.ncard_image_of_injective D Subtype.val_injective, ← Set.ncard_coe_finset,
      Set.coe_toFinset]
  have hsurv : ∀ v : ↥(Dᶜ : Set W), v.val.val ∈ U \ S := by
    intro v
    refine mem_sdiff.mpr ⟨v.val.property, fun h ↦ ?_⟩
    obtain ⟨w, hw, he⟩ := Set.mem_toFinset.mp h
    exact v.property (Subtype.ext he ▸ hw)
  have he : ∀ v, v ∈ U \ S → ∃ w : ↥(Dᶜ : Set W), w.val.val = v := by
    intro v hv
    obtain ⟨hu, hn⟩ := mem_sdiff.mp hv
    have hh : (⟨v, hu⟩ : W) ∉ D := fun h ↦
      hn (Set.mem_toFinset.mpr ⟨_, h, rfl⟩)
    exact ⟨⟨⟨v, hu⟩, hh⟩, rfl⟩
  let f (z : H.ConnectedComponent) := Classical.choose z.exists_rep
  have hf : ∀ z, H.connectedComponentMk (f z) = z :=
    fun z ↦ Classical.choose_spec z.exists_rep
  let c (x : V) := if hx : x ∈ U \ S then
    (f (H.connectedComponentMk (Classical.choose (he x hx)))).val.val else x
  have hc : ∀ w : ↥(Dᶜ : Set W),
      c w.val.val = (f (H.connectedComponentMk w)).val.val := by
    intro w
    unfold c
    rw [dite_eq_left (hsurv w)]
    have heq : Classical.choose (he _ (hsurv w)) = w :=
      Subtype.ext (Subtype.ext (Classical.choose_spec (he _ (hsurv w))))
    rw [heq]
  refine ⟨S, c, hs, ?_, ?_⟩
  · intro x hx y hy hadj
    obtain ⟨u, rfl⟩ := he x hx
    obtain ⟨v, rfl⟩ := he y hy
    have hh : H.Adj u v := hadj
    rw [hc, hc, SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hh]
  · have hm : ∀ z : H.ConnectedComponent, (f z).val.val ∈ (U \ S).image c := by
      intro z
      exact mem_image.mpr ⟨_, hsurv (f z), by rw [hc, hf]⟩
    let j (z : H.ConnectedComponent) : ↥((U \ S).image c) := ⟨_, hm z⟩
    have hi : Function.Injective j := by
      intro x y heq
      have hh : f x = f y := Subtype.ext (Subtype.ext (congrArg (fun a : ↥((U \ S).image c) ↦ a.val) heq))
      exact (hf x).symm.trans ((congrArg H.connectedComponentMk hh).trans (hf y))
    have hb := Nat.card_le_card_of_injective j hi
    rw [Nat.card_eq_fintype_card (α := ↥((U \ S).image c)), Fintype.card_coe] at hb
    exact hb

/-- The partitions and the toughness guarantee of Section 4.2. The
connection condition only needs the nodes to be joined by the routes. -/
theorem short_trees (hp : P.Nonempty) (hs : 0 < s) (hm : 0 < m)
    (ha : s ≤ a) (hr : (s + 1) * (m + a) ≤ R) (hex : Expands G P R) :
    ∃ b : Fin s → V → V, (∀ i, Large P m (b i)) ∧
      ∀ (K : Fin s → Finset (Route V)), (∀ i, Links G P (b i) (K i)) → Separate K →
      ∀ U : Finset V, P ⊆ U → (∀ i, ∀ p ∈ K i, p.used ⊆ U) →
      ∀ D : Set ↥(↑U : Set V),
        2 ≤ Nat.card ((G.induce (↑U : Set V)).induce Dᶜ).ConnectedComponent →
        s * Nat.card ((G.induce (↑U : Set V)).induce Dᶜ).ConnectedComponent ≤ 8 * D.ncard := by
  obtain ⟨x, _⟩ := hp
  have : Nonempty V := ⟨x⟩
  obtain ⟨F, B, pack⟩ := get_packing G hm a P
  obtain ⟨C⟩ := get_children pack.bare hex hr
  choose b hb using get_partition C pack hm
  refine ⟨b, fun i ↦ (hb i).1, ?_⟩
  intro K hk hsep U hu hin D hd
  obtain ⟨S, c, heq, hc, hsize⟩ := label_components G U D
  have hr' : s ≤ R := (Nat.le_succ s).trans
    ((Nat.le_mul_of_pos_right _ (by omega : 0 < m + a)).trans hr)
  have hlo := (Nat.mul_le_mul_left s hsize).trans
    (count_labels pack C hs ha hr' hex (fun i ↦ (hb i).2) hk hsep hu hin hc)
  have hhi := Nat.mul_le_mul_left s hd
  rw [Nat.mul_two] at hhi
  omega

/-- In particular, 100Q partitions suffice for integral Q-toughness. -/
theorem for_toughness {Q : ℕ} (hp : P.Nonempty) (hq : 0 < Q) (hm : 0 < m)
    (ha : 100 * Q ≤ a) (hr : (100 * Q + 1) * (m + a) ≤ R) (hex : Expands G P R) :
    ∃ b : Fin (100 * Q) → V → V, (∀ i, Large P m (b i)) ∧
      ∀ (K : Fin (100 * Q) → Finset (Route V)), (∀ i, Links G P (b i) (K i)) →
      Separate K → ∀ U : Finset V, P ⊆ U → (∀ i, ∀ p ∈ K i, p.used ⊆ U) →
        Tough (G.induce (↑U : Set V)) Q := by
  obtain ⟨b, hb, h⟩ := short_trees hp (by omega : 0 < 100 * Q) hm ha hr hex
  refine ⟨b, hb, ?_⟩
  intro K hk hd U hu hin D hc
  have hh := h K hk hd U hu hin D hc
  rw [Nat.mul_assoc] at hh
  omega

end Chvatal.ShortTrees
