import Chvatal.Access.Bundles

/-!
# Grouping the switches by their available exits

Only the sets of available exits are needed for further joins. Connectivity
can be tested by colorings with two colors. A coloring constant on the
exits of each current group and on the ends of each new path is constant
on every merged group.
-/

namespace Chvatal.Access

open SimpleGraph

variable {V A : Type*} {G : SimpleGraph V} {X E : Set V} {Q R : Set (SwitchPath G)}
    {U : A → Set V} {n : ℕ}

def Flat (c : V → Bool) (X : Set V) := ∀ x ∈ X, ∀ y ∈ X, c x = c y

def Agrees (Q : Set (SwitchPath G)) (c : V → Bool) := ∀ p ∈ Q, Flat c p.ends

def pool (U : A → Set V) := {z | ∃ a, z ∈ U a}

structure Groups (X : Set V) (U : A → Set V) : Prop where
  subset : ∀ a, U a ⊆ X
  apart : Pairwise fun i j ↦ Disjoint (U i) (U j)
  minimum : ∀ a, 3 ≤ (U a).ncard

def Almost (U : A → Set V) (n : ℕ) :=
  ∀ a b, a ≠ b → n+2 ≤ (U a).ncard ∨ n+2 ≤ (U b).ncard

structure Joins (U : A → Set V) (Q : Set (SwitchPath G)) : Prop where
  ends : pairedEnds Q ⊆ pool U
  connected : ∀ c, (∀ a, Flat c (U a)) → Agrees Q c → Flat c (pool U)

def CanJoin (G : SimpleGraph V) (X E : Set V) (n : ℕ) (A : Type*) :=
  ∀ U : A → Set V, Groups X U → Almost U n →
    ∃ Q : Set (SwitchPath G), Bundle X E Q ∧ Joins U Q

lemma Joins.trivial [Subsingleton A] (U : A → Set V) :
    Joins U (∅ : Set (SwitchPath G)) := by
  refine ⟨by simp [pairedEnds], ?_⟩
  rintro c hc _ x ⟨a, ha⟩ y ⟨b, hb⟩
  exact hc a _ ha _ (Subsingleton.elim b a ▸ hb)

namespace Groups

variable (h : Groups X U)
include h

lemma unique {a b : A} {z : V} (ha : z ∈ U a) (hb : z ∈ U b) : a = b := by
  by_contra hn
  exact Set.disjoint_left.mp (h.apart hn) ha hb

lemma representatives [Finite V] : ∃ f : A → V, (∀ a, f a ∈ U a) ∧ Function.Injective f := by
  have hn (a) : (U a).Nonempty :=
    (Set.ncard_pos (Set.toFinite _)).mp (lt_of_lt_of_le (by decide : 0 < 3) (h.minimum a))
  choose f hf using hn
  exact ⟨f, hf, fun a b he ↦ h.unique (hf a) (he.symm ▸ hf b)⟩

end Groups

/-- A block is a pair joined by one path or a singleton omitted from
the round. The set B indexes the groups taking part. -/
def Blocks (B : Set A) (f : A → V) (Q : Set (SwitchPath G)) : Set (Set A) :=
  {s | (∃ p ∈ Q, s = f ⁻¹' p.ends) ∨ ∃ a, a ∉ B ∧ s = {a}}

namespace Blocks

variable {B : Set A} {f : A → V}

lemma source (ends : pairedEnds Q = f '' B) (hf : Function.Injective f) {p : SwitchPath G}
    (hp : p ∈ Q) {a} (ha : f a ∈ p.ends) : a ∈ B := by
  have he : f a ∈ pairedEnds Q := ⟨p, hp, ha⟩
  obtain ⟨b, hb, eq⟩ := ends ▸ he
  exact hf eq ▸ hb

lemma cover (ends : pairedEnds Q = f '' B) (a : A) : ∃ s ∈ Blocks B f Q, a ∈ s := by
  by_cases h : a ∈ B
  · have he : f a ∈ pairedEnds Q := ends.symm ▸ Set.mem_image_of_mem f h
    obtain ⟨p, hp, ha⟩ := he
    exact ⟨_, .inl ⟨p, hp, rfl⟩, ha⟩
  exact ⟨_, .inr ⟨a, h, rfl⟩, rfl⟩

lemma unique (hq : Bundle X E Q) (ends : pairedEnds Q = f '' B) (hf : Function.Injective f)
    {s t : Set A} (hs : s ∈ Blocks B f Q) (ht : t ∈ Blocks B f Q)
    {a : A} (ha : a ∈ s) (hb : a ∈ t) : s = t := by
  rcases hs with ⟨p, hp, rfl⟩ | ⟨b, h, rfl⟩ <;>
    rcases ht with ⟨q, hq', rfl⟩ | ⟨c, h', rfl⟩
  · have he : p = q := by
      by_contra hn
      exact Set.disjoint_left.mp (hq.disjoint hp hq' hn) (p.ends_subset ha) (q.ends_subset hb)
    rw [he]
  · exact (h' ((show a = c from hb) ▸ source ends hf hp ha)).elim
  · exact (h ((show a = b from ha) ▸ source ends hf hq' hb)).elim
  · exact congrArg singleton ((show a = b from ha).symm.trans hb)

lemma pair_members (ends : pairedEnds Q = f '' B) (hf : Function.Injective f)
    {p : SwitchPath G} (hp : p ∈ Q) :
    ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ f a = p.src ∧ f b = p.dst ∧ f ⁻¹' p.ends = {a, b} := by
  have hs : p.src ∈ pairedEnds Q := ⟨p, hp, .inl rfl⟩
  have ht : p.dst ∈ pairedEnds Q := ⟨p, hp, .inr rfl⟩
  obtain ⟨a, ha, he⟩ := ends ▸ hs
  obtain ⟨b, hb, he'⟩ := ends ▸ ht
  refine ⟨a, ha, b, hb, fun h ↦ p.ne (he.symm.trans ((congrArg f h).trans he')), he, he', ?_⟩
  ext i
  change (f i = p.src ∨ f i = p.dst) ↔ (i = a ∨ i = b)
  rw [← he, ← he', hf.eq_iff, hf.eq_iff]

end Blocks

end Chvatal.Access
