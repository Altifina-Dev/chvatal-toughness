import Chvatal.MakeSwitch
import Chvatal.Access.Transport
import Chvatal.Access.Rounds
import Chvatal.Access.Core

/-!
# Choices for all starts in a patch, with explicit integer bounds
-/

namespace Chvatal.Access

open SimpleGraph MakeSwitch
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {S Y W : Set V} {x y : V} {d t B : ℕ}

lemma induced_degree (G : SimpleGraph V) (Y : Set V) (x : Y) :
    ((G.induce Y).neighborSet x).ncard = (G.neighborSet x.val ∩ Y).ncard := by
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective, neighborSet_induce,
    Set.image_preimage_eq_inter_range, Subtype.range_val]

/-- A switch entirely in S and an access from x. The initial vertex x
is excluded from the use count. -/
structure PatchChoice (G : SimpleGraph V) (S : Set V) (B : ℕ) (x : V) where
  item : AccessedSwitch G x
  inside : item.switch.vertices ⊆ S
  subset : item.vertices \ {x} ⊆ S
  small : (item.vertices \ {x}).ncard ≤ B

def PatchChoice.support (c : PatchChoice G S B x) := c.item.vertices \ {x}

lemma via_edge (hx : x ∉ S) (hy : Y ⊆ S \ W) (e : G.Adj x y)
    (T : AccessedSwitch G y) (hs : T.vertices ⊆ Y) (hb : T.vertices.ncard ≤ B)
    [Finite V] :
    ∃ c : PatchChoice G S B x, Disjoint c.support W := by
  have hd (z) (hz : z ∈ e.toWalk.support) (hz' : z ∈ T.vertices) : z = y := by
    rw [Adj.support_toWalk, List.mem_cons, List.mem_singleton] at hz
    exact hz.resolve_left fun he ↦ hx (he ▸ (hy (hs hz')).1)
  let A := T.prepend e.toWalk e.isPath_toWalk hd
  have he : A.vertices \ {x} ⊆ T.vertices := by
    unfold A
    rw [AccessedSwitch.prepend_vertices]
    rintro z ⟨hz | hz, hn⟩
    · change z ∈ e.toWalk.support at hz
      rw [Adj.support_toWalk, List.mem_cons, List.mem_singleton] at hz
      exact (hz.resolve_left hn).symm ▸ T.start_mem
    · exact hz
  have hs' : T.vertices ⊆ S \ W := hs.trans hy
  refine ⟨⟨A, fun z hz ↦ (hs' (.inl hz)).1, fun z hz ↦ (hs' (he hz)).1,
    (Set.ncard_le_ncard he).trans hb⟩, ?_⟩
  exact Set.disjoint_left.mpr fun _ hz ↦ (hs' (he hz)).2

def sizeBound (d n : ℕ) :=
  coefficient (denominator (4 * d)) * (Nat.log 2 n + 1) ^ 4

def loadBound (d n : ℕ) := (Nat.log 2 n + 1) * (2 * (d * (2 * d + 1)) * sizeBound d n)

lemma size_pos (d n : ℕ) : 0 < sizeBound d n := by
  have hc : 0 < coefficient (denominator (4 * d)) := by unfold coefficient; omega
  unfold sizeBound
  positivity

lemma size_mono {m n : ℕ} (d : ℕ) (h : m ≤ n) : sizeBound d m ≤ sizeBound d n :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.log_mono_right h)) _)

lemma load_mono {m n : ℕ} (d : ℕ) (h : m ≤ n) : loadBound d m ≤ loadBound d n :=
  Nat.mul_le_mul (Nat.succ_le_succ (Nat.log_mono_right h))
    (Nat.mul_le_mul_left _ (size_mono d h))

variable [Fintype V]

lemma from_neighbor (hd : 0 < d) (ht : threshold (4 * d) ≤ t)
    (hi : ∀ x, (G.neighborSet x).ncard ≤ t) (hx : x ∉ S) (hy : Y ⊆ S \ W)
    (lo : ∀ x ∈ Y, t ≤ 4 * d * (G.neighborSet x ∩ Y).ncard)
    (h : ∃ y ∈ Y, G.Adj x y) :
    ∃ c : PatchChoice G S (sizeBound d (Fintype.card V)) x, Disjoint c.support W := by
  obtain ⟨y, hy', e⟩ := h
  have h₁ (z : Y) : t ≤ 4 * d * ((G.induce Y).neighborSet z).ncard := by
    rw [induced_degree]; exact lo z z.property
  have h₂ (z : Y) : ((G.induce Y).neighborSet z).ncard ≤ t := by
    rw [induced_degree]
    exact (Set.ncard_le_ncard Set.inter_subset_left).trans (hi _)
  obtain ⟨T, hb⟩ := of_degree_ratio (G.induce Y) ⟨y, hy'⟩ (by positivity) ht h₁ h₂
  let f : G.induce Y →g G := (Embedding.induce Y).toHom
  have hf : Function.Injective f := Subtype.val_injective
  refine via_edge (y := f ⟨y, hy'⟩) hx hy e (T.map f hf) ?_ ?_
  · rw [AccessedSwitch.map_vertices]
    rintro z ⟨w, _, rfl⟩
    exact w.property
  · rw [AccessedSwitch.map_vertices, Set.ncard_image_of_injective _ hf]
    exact hb.trans (size_mono d (Fintype.card_le_of_injective _ hf))

abbrev Request (G : SimpleGraph V) (S : Set V) (B : ℕ) (x : ↥(Sᶜ)) : Type _ :=
  PatchChoice G S B x.val

theorem patch (hd : 0 < d) (ht : threshold (4 * d) ≤ t)
    (lo : ∀ x, t ≤ d * (G.neighborSet x ∩ S).ncard)
    (hi : ∀ x, (G.neighborSet x).ncard ≤ t) :
    ∃ f : ∀ x, Request G S (sizeBound d (Fintype.card V)) x,
      ∀ z, {x | z ∈ (f x).support}.ncard ≤ loadBound d (Fintype.card V) := by
  let B := sizeBound d (Fintype.card V)
  let P (x) (c : Request G S B x) := c.support
  have avoid (W : Set V) : (blocked P W).ncard ≤ d * (2 * d + 1) * W.ncard := by
    obtain ⟨Y, hy, hmin, hbad⟩ := survivor ((threshold_pos (by positivity)).trans_le ht) lo hi W
    have hs : Subtype.val '' blocked P W ⊆ unreachable G Y := by
      rintro x ⟨z, hz, rfl⟩ h
      exact hz (from_neighbor hd ht hi z.property hy hmin h)
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
    exact (Set.ncard_le_ncard hs).trans hbad
  have hn : (Set.univ : Set ↥(Sᶜ)).ncard < 2 ^ (Nat.log 2 (Fintype.card V) + 1) := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card]
    exact lt_of_le_of_lt (Fintype.card_le_of_injective _ Subtype.val_injective)
      (Nat.lt_pow_succ_log_self (by decide) _)
  obtain ⟨f, hf⟩ := rounds P (size_pos _ _) (fun _ c ↦ c.small) avoid _ _ hn
  refine ⟨f, fun z ↦ ?_⟩
  exact (Set.ncard_le_ncard (show {x | z ∈ (f x).support} ⊆ users P Set.univ f z from
    fun _ h ↦ ⟨Set.mem_univ _, h⟩)).trans (hf z)

end Chvatal.Access
