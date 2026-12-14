import Chvatal.Access.Groups

/-!
# Merging pairs of groups

Every active group spends one exit. A pair of groups with u and v
available exits therefore has u + v − 2 exits after joining. Inactive
groups keep all their exits.
-/

namespace Chvatal.Access

open SimpleGraph

variable {V A : Type*} {G : SimpleGraph V} {X E : Set V} {Q R : Set (SwitchPath G)}
    {U : A → Set V} {B : Set A} {f : A → V} {n : ℕ}

def merged (U : A → Set V) (B : Set A) (f : A → V)
    (Q : Set (SwitchPath G)) (s : Blocks B f Q) :=
  {z | ∃ a ∈ s.val, z ∈ U a} \ (f '' B)

lemma merged_subset : pool (merged U B f Q) ⊆ pool U \ (f '' B) := by
  rintro z ⟨s, ⟨a, _, hz⟩, hn⟩
  exact ⟨⟨a, hz⟩, hn⟩

structure Round (X E : Set V) (U : A → Set V) (B : Set A)
    (f : A → V) (Q : Set (SwitchPath G)) : Prop where
  groups : Groups X U
  chosen : ∀ a, f a ∈ U a
  bundle : Bundle X E Q
  ends : pairedEnds Q = f '' B

namespace Round

variable (h : Round X E U B f Q)
include h

lemma inj : Function.Injective f :=
  fun a b he ↦ h.groups.unique (h.chosen a) (he.symm ▸ h.chosen b)

lemma singleton (s : Blocks B f Q) {a} (hn : a ∉ B) (hs : s.val = {a}) :
    merged U B f Q s = U a := by
  ext z
  constructor
  · rintro ⟨⟨b, hb, hz⟩, _⟩
    rw [hs] at hb
    exact (show b = a from hb) ▸ hz
  · intro hz
    refine ⟨⟨a, hs.symm ▸ Set.mem_singleton _, hz⟩, ?_⟩
    rintro ⟨b, hb, rfl⟩
    exact hn (h.groups.unique (h.chosen b) hz ▸ hb)

lemma pair (s : Blocks B f Q) {a b} (ha : a ∈ B) (hb : b ∈ B) (hs : s.val = {a, b}) :
    merged U B f Q s = (U a \ {f a}) ∪ (U b \ {f b}) := by
  have fresh (i) (z) (hz : z ∈ U i) (hn : z ∉ ({f i} : Set V)) : z ∉ f '' B := by
    rintro ⟨j, _, rfl⟩
    exact hn (congrArg f (h.groups.unique (h.chosen j) hz))
  ext z
  constructor
  · rintro ⟨⟨i, hi, hz⟩, hn⟩
    rw [hs] at hi
    rcases hi with rfl | rfl
    · exact .inl ⟨hz, fun e ↦ hn ⟨_, ha, Eq.symm e⟩⟩
    · exact .inr ⟨hz, fun e ↦ hn ⟨_, hb, Eq.symm e⟩⟩
  · rintro (⟨hz, hn⟩ | ⟨hz, hn⟩)
    · exact ⟨⟨a, by rw [hs]; exact .inl rfl, hz⟩, fresh _ _ hz hn⟩
    · exact ⟨⟨b, by rw [hs]; exact .inr rfl, hz⟩, fresh _ _ hz hn⟩

lemma pair_card [Finite V] (s : Blocks B f Q) {a b} (ha : a ∈ B) (hb : b ∈ B)
    (hne : a ≠ b) (hs : s.val = {a, b}) :
    (merged U B f Q s).ncard + 2 = (U a).ncard + (U b).ncard := by
  rw [h.pair s ha hb hs, Set.ncard_union_eq
    ((h.groups.apart hne).mono Set.sdiff_subset Set.sdiff_subset)]
  have := Set.ncard_sdiff_singleton_add_one (h.chosen a)
  have := Set.ncard_sdiff_singleton_add_one (h.chosen b)
  omega

lemma kind [Finite V] (s : Blocks B f Q) :
    (∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ s.val = {a, b} ∧
      (merged U B f Q s).ncard + 2 = (U a).ncard + (U b).ncard) ∨
    (∃ a, a ∉ B ∧ s.val = {a} ∧ merged U B f Q s = U a) := by
  rcases s.property with ⟨p, hp, he⟩ | ⟨a, ha, he⟩
  · obtain ⟨a, ha, b, hb, hne, _, _, hs⟩ := Blocks.pair_members h.ends h.inj hp
    exact .inl ⟨a, ha, b, hb, hne, he.trans hs, h.pair_card s ha hb hne (he.trans hs)⟩
  · exact .inr ⟨a, ha, he, h.singleton s ha he⟩

lemma groups_after [Finite V] : Groups X (merged U B f Q) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro s z ⟨⟨a, _, hz⟩, _⟩
    exact h.groups.subset a hz
  · intro s t hn
    refine Set.disjoint_left.mpr ?_
    rintro z ⟨⟨a, ha, hz⟩, _⟩ ⟨⟨b, hb, hw⟩, _⟩
    have eq := h.groups.unique hz hw
    exact hn (Subtype.ext (Blocks.unique h.bundle h.ends h.inj s.property t.property ha (eq.symm ▸ hb)))
  · intro s
    rcases h.kind s with ⟨a, _, b, _, _, _, he⟩ | ⟨a, _, _, he⟩
    · have := h.groups.minimum a
      have := h.groups.minimum b
      omega
    · rw [he]; exact h.groups.minimum a

lemma same_color {c : V → Bool} (hc : ∀ i, Flat c (U i)) (agree : Agrees Q c)
    (s : Blocks B f Q) {a b : A} (ha : a ∈ s.val) (hb : b ∈ s.val)
    {x y : V} (hx : x ∈ U a) (hy : y ∈ U b) : c x = c y := by
  rcases s.property with ⟨p, hp, he⟩ | ⟨i, _, he⟩
  · rw [he] at ha hb
    exact (hc a _ hx _ (h.chosen a)).trans
      ((agree p hp _ ha _ hb).trans (hc b _ (h.chosen b) _ hy))
  · rw [he] at ha hb
    exact hc i _ ((show a = i from ha) ▸ hx) _ ((show b = i from hb) ▸ hy)

lemma joins [Finite V] (next : Joins (merged U B f Q) R) : Joins U (Q ∪ R) := by
  refine ⟨?_, fun c hc agree ↦ ?_⟩
  · rw [pairedEnds_union, h.ends]
    exact Set.union_subset (by rintro _ ⟨a, _, rfl⟩; exact ⟨a, h.chosen a⟩)
      (next.ends.trans (merged_subset.trans Set.sdiff_subset))
  have agreeQ : Agrees Q c := fun p hp ↦ agree p (.inl hp)
  have flat (s) : Flat c (merged U B f Q s) := by
    rintro z ⟨⟨a, ha, hz⟩, _⟩ w ⟨⟨b, hb, hw⟩, _⟩
    exact h.same_color hc agreeQ s ha hb hz hw
  have lift (z) (hz : z ∈ pool U) : ∃ w ∈ pool (merged U B f Q), c z = c w := by
    obtain ⟨a, ha⟩ := hz
    obtain ⟨s, hs, hm⟩ := Blocks.cover h.ends a
    let t : Blocks B f Q := ⟨s, hs⟩
    have hn := h.groups_after.minimum t
    obtain ⟨w, hw⟩ := (Set.ncard_pos (Set.toFinite _)).mp (show 0 < (merged U B f Q t).ncard by omega)
    obtain ⟨b, hb, hw'⟩ := hw.1
    exact ⟨w, ⟨t, hw⟩, h.same_color hc agreeQ t hm hb ha hw'⟩
  intro z hz w hw
  obtain ⟨x, hx, he⟩ := lift z hz
  obtain ⟨y, hy, he'⟩ := lift w hw
  exact he.trans ((next.connected c flat (fun p hp ↦ agree p (.inr hp)) _ hx _ hy).trans he'.symm)

end Round

end Chvatal.Access
