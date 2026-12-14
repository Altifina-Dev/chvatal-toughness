import Chvatal.Basic
import Chvatal.DegreeTree
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Attaching the complement as leaves

In Section 4.4 the first enlarged set is tough and every outside vertex
has many factor neighbors in it. Hall's theorem on k copies of each
possible parent lets us extend a subcubic spanning tree by leaves.
The integer hypothesis f ≤ k times the number of eligible neighbors is
the consequence of choosing k at least 2/p when that number is at least pf/2.
-/

namespace Chvatal

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Finite V] {G F : SimpleGraph V} {q f k : ℕ} {Y : Set V}

theorem Tough.subcubic_tree [Nonempty V] (ht : Tough G q) (hq : 1 ≤ q) :
    ∃ T ≤ G, T.IsTree ∧ ∀ v, (T.neighborSet v).ncard ≤ 3 := by
  let := Fintype.ofFinite V
  apply exists_degree_bounded_tree G (fun _ ↦ 3) (fun _ ↦ by decide)
  intro S
  by_cases hc : 2 ≤ Nat.card (G.induce (↑S : Set V)ᶜ).ConnectedComponent
  · have hb := ht _ hc
    rw [Set.ncard_coe_finset] at hb
    have hh := (Nat.mul_le_mul_right _ hq).trans hb
    simp only [one_mul] at hh
    simpa using hh.trans (Nat.le_add_left _ 1)
  · exact (Nat.le_of_lt_succ (Nat.lt_of_not_ge hc)).trans (Nat.le_add_right _ _)

namespace DegreeTree

/-- Each slot receives at most f offers. A vertex with at least f
available slots therefore satisfies Hall's inequality collectively
with every other subset of vertices. -/
theorem choose_parents (F : SimpleGraph V) (Y : Set V) (k : ℕ) (hf : 0 < f)
    (hdeg : ∀ v, (F.neighborSet v).ncard ≤ f)
    (hmin : ∀ v ∉ Y, f ≤ (F.neighborSet v ∩ Y).ncard * k) :
    ∃ p : ↥(Yᶜ : Set V) → V, (∀ x, p x ∈ Y ∧ F.Adj x.val (p x)) ∧
      ∀ v, {x | p x = v}.ncard ≤ k := by
  let := Fintype.ofFinite V
  let O (x : ↥(Yᶜ : Set V)) :=
    (F.neighborSet x.val ∩ Y).toFinset ×ˢ (univ : Finset (Fin k))
  have hall : ∀ B : Finset ↥(Yᶜ : Set V), B.card ≤ (B.biUnion O).card := by
    intro B
    apply Nat.le_of_mul_le_mul_right _ hf
    apply card_mul_le_card_mul (fun x z ↦ z ∈ O x)
    · intro x hx
      have hsub : O x ⊆ (B.biUnion O).bipartiteAbove (fun x z ↦ z ∈ O x) x :=
        fun _ hz ↦ mem_filter.mpr ⟨mem_biUnion.mpr ⟨x, hx, hz⟩, hz⟩
      refine le_trans ?_ (card_le_card hsub)
      unfold O
      rw [card_product, card_univ, Fintype.card_fin, ← Set.ncard_coe_finset, Set.coe_toFinset]
      exact hmin x.val x.property
    · intro z _
      let D := B.bipartiteBelow (fun x z ↦ z ∈ O x) z
      have hsub : Subtype.val '' (↑D : Set ↥(Yᶜ : Set V)) ⊆ F.neighborSet z.1 := by
        rintro _ ⟨x, hx, rfl⟩
        have h := (mem_product.mp (mem_filter.mp hx).2).1
        exact (show F.Adj x.val z.1 from (Set.mem_toFinset.mp h).1).symm
      have hb := (Set.ncard_le_ncard hsub).trans (hdeg _)
      rw [Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset] at hb
      exact hb
  obtain ⟨r, hr, hO⟩ := (all_card_le_biUnion_card_iff_existsInjective' O).mp hall
  refine ⟨fun x ↦ (r x).1, ?_, ?_⟩
  · intro x
    have h := Set.mem_toFinset.mp (mem_product.mp (hO x)).1
    exact ⟨h.2, h.1⟩
  · intro v
    let D := {x | (r x).1 = v}
    have hi : Function.Injective (fun x : D ↦ (r x.val).2) := by
      intro x y heq
      exact Subtype.ext (hr (Prod.ext (x.property.trans y.property.symm) heq))
    have hb := Nat.card_le_card_of_injective _ hi
    rw [Nat.card_coe_set_eq, Nat.card_fin] at hb
    exact hb

section

variable (T : SimpleGraph Y) (p : ↥(Yᶜ : Set V) → V)

def graft : SimpleGraph V where
  Adj u v := G.Adj u v ∧
    ((∃ (hu : u ∈ Y) (hv : v ∈ Y), T.Adj ⟨u, hu⟩ ⟨v, hv⟩) ∨
      (∃ h : u ∉ Y, p ⟨u, h⟩ = v) ∨ (∃ h : v ∉ Y, p ⟨v, h⟩ = u))
  symm := ⟨by
    rintro u v ⟨h, ⟨hu, hv, ha⟩ | h' | h'⟩
    · exact ⟨h.symm, Or.inl ⟨hv, hu, ha.symm⟩⟩
    · exact ⟨h.symm, Or.inr (Or.inr h')⟩
    · exact ⟨h.symm, Or.inr (Or.inl h')⟩⟩
  loopless := ⟨fun _ h ↦ h.1.ne rfl⟩

omit [Finite V] in
lemma graft_leaf (G : SimpleGraph V) (hp : ∀ a, p a ∈ Y) (x : ↥(Yᶜ : Set V)) :
    ((graft (G := G) T p).neighborSet x.val) ⊆ {p x} := by
  rintro v ⟨_, ⟨h, _⟩ | ⟨_, heq⟩ | ⟨hv, heq⟩⟩
  · exact (x.property h).elim
  · exact heq.symm
  · exact (x.property (heq ▸ hp ⟨v, hv⟩)).elim

omit [Finite V] in
lemma graft_connected (ht : T ≤ G.induce Y) (hc : T.Connected)
    (hp : ∀ x, p x ∈ Y ∧ G.Adj x.val (p x)) : (graft (G := G) T p).Connected := by
  let R := graft (G := G) T p
  let incl : T →g R :=
    ⟨Subtype.val, fun {x y} h ↦ ⟨ht h, Or.inl ⟨x.property, y.property, h⟩⟩⟩
  have hr : ∀ x, ∃ u : Y, R.Reachable x u.val := by
    intro x
    by_cases hx : x ∈ Y
    · exact ⟨⟨x, hx⟩, Reachable.rfl⟩
    let a : ↥(Yᶜ : Set V) := ⟨x, hx⟩
    have ha : R.Adj x (p a) := ⟨(hp a).2, Or.inr (Or.inl ⟨hx, rfl⟩)⟩
    exact ⟨⟨p a, (hp a).1⟩, ha.reachable⟩
  have : Nonempty V := Nonempty.map Subtype.val hc.nonempty
  constructor
  intro x y
  obtain ⟨u, hu⟩ := hr x
  obtain ⟨v, hv⟩ := hr y
  exact (hu.trans ((hc.preconnected u v).map incl)).trans hv.symm

lemma graft_degree (G : SimpleGraph V) (v : Y) (hload : ∀ u, {x | p x = u}.ncard ≤ k) :
    ((graft (G := G) T p).neighborSet v.val).ncard ≤ (T.neighborSet v).ncard + k := by
  have hsub : (graft (G := G) T p).neighborSet v.val ⊆
      Subtype.val '' (T.neighborSet v) ∪ Subtype.val '' {x | p x = v.val} := by
    rintro w ⟨_, ⟨_, hw, ha⟩ | ⟨h, _⟩ | ⟨hw, heq⟩⟩
    · exact Or.inl ⟨⟨w, hw⟩, ha, rfl⟩
    · exact (h v.property).elim
    · exact Or.inr ⟨⟨w, hw⟩, heq, rfl⟩
  exact (Set.ncard_le_ncard hsub).trans ((Set.ncard_union_le _ _).trans
    (Nat.add_le_add (Set.ncard_image_le) (le_trans Set.ncard_image_le (hload _))))

end

end DegreeTree

/-- A spanning tree with a subcubic core and the remaining vertices
attached as leaves. The total degree of a core vertex is at most 3 + k. -/
theorem Tough.extend_by_leaves (ht : Tough (G.induce Y) q) (hq : 1 ≤ q)
    (hy : Y.Nonempty) (hf : 0 < f) (hfg : F ≤ G)
    (hdeg : ∀ v, (F.neighborSet v).ncard ≤ f)
    (hmin : ∀ v ∉ Y, f ≤ (F.neighborSet v ∩ Y).ncard * k) :
    ∃ T ≤ G, T.IsTree ∧ (T.induce Y).IsTree ∧
      (∀ v : Y, ((T.induce Y).neighborSet v).ncard ≤ 3) ∧
      (∀ v ∈ Y, (T.neighborSet v).ncard ≤ 3 + k) ∧
      ∀ v ∉ Y, ∃ u ∈ Y, T.neighborSet v = {u} := by
  have : Nonempty Y := hy.to_subtype
  obtain ⟨A, ha, htree, hthree⟩ := ht.subcubic_tree hq
  obtain ⟨p, hp, hload⟩ := DegreeTree.choose_parents F Y k hf hdeg hmin
  have hconn := DegreeTree.graft_connected A p ha htree.connected
    (fun x ↦ ⟨(hp x).1, hfg (hp x).2⟩)
  obtain ⟨T, ht', hT⟩ := hconn.exists_isTree_le
  have hleaf : ∀ x : ↥(Yᶜ : Set V), T.neighborSet x.val ⊆ {p x} :=
    fun x ↦ (neighborSet_mono ht' _).trans
      (DegreeTree.graft_leaf A p G (fun a ↦ (hp a).1) x)
  have hsub : T.induce Y ≤ A := by
    intro x y he
    rcases (ht' (show T.Adj x.val y.val from he)).2 with ⟨_, _, ha'⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact ha'
    · exact (h x.property).elim
    · exact (h y.property).elim
  have hpre := hT.connected.preconnected.induce_of_degree_eq_one (s := Y)
    (fun v hv ↦ fun _ hu _ hw ↦ Set.subsingleton_singleton (hleaf ⟨v, hv⟩ hu) (hleaf ⟨v, hv⟩ hw))
  refine ⟨T, fun _ _ he ↦ (ht' he).1, hT, ⟨⟨hpre⟩, hT.isAcyclic.induce Y⟩,
    fun v ↦ (Set.ncard_le_ncard (neighborSet_mono hsub v)).trans (hthree v), ?_, ?_⟩
  · intro v hv
    exact (Set.ncard_le_ncard (neighborSet_mono ht' v)).trans
      ((DegreeTree.graft_degree A p G ⟨v, hv⟩ hload).trans (Nat.add_le_add_right (hthree _) _))
  · intro v hv
    let x : ↥(Yᶜ : Set V) := ⟨v, hv⟩
    have hne : v ≠ p x := fun h ↦ hv (h ▸ (hp x).1)
    obtain ⟨u, hu⟩ := (hT.connected.preconnected v (p x)).nonempty_neighborSet_left hne
    have heq : u = p x := hleaf x hu
    exact ⟨p x, (hp x).1, Set.Subset.antisymm (hleaf x)
      (Set.singleton_subset_iff.mpr (heq ▸ hu))⟩

end Chvatal
