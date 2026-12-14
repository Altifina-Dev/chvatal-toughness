import Chvatal.Strands.Paths

/-!
# The paths still leading to switches

The set O consists of vertices with access to switches. The set X
records ends whose attachments are outstanding. They can coincide
only at a singleton. The reachability field rules out a separate cycle.
After joining the matching and the contact edges, the only outstanding
ends are the contacts T, all outside U.
-/

namespace Chvatal.Strands

open SimpleGraph
open scoped Classical

variable {V W : Type*} {G H B : SimpleGraph V} {J : SimpleGraph W} {U O X T : Set V}

structure Leads (G : SimpleGraph V) (U O X : Set V) (H : SimpleGraph V) : Prop where
  sub : H ≤ G
  degree : ∀ x, (H.neighborSet x).ncard + (if x ∈ X then 1 else 0) +
    (if x ∈ O then 1 else 0) = if x ∈ U then 2 else 0
  reaches : ∀ x ∈ U, ∃ y ∈ O, H.Reachable x y

structure Links (G : SimpleGraph V) (U O T : Set V) (H : SimpleGraph V) : Prop
    extends Leads G (U ∪ T) O T H where
  apart : Disjoint U T
  old : O ⊆ U

namespace Leads

variable (h : Leads G U O X H)
include h

lemma targets : X ⊆ U := by
  intro x hx
  have hh := h.degree x
  by_contra hn
  simp [hx, hn] at hh

lemma old : O ⊆ U := by
  intro x hx
  have hh := h.degree x
  by_contra hn
  simp [hx, hn] at hh

lemma support [Finite V] {x y : V} (he : H.Adj x y) : x ∈ U := by
  have hh := h.degree x
  by_contra hn
  rw [ite_eq_right hn] at hh
  have := (Set.ncard_pos (Set.toFinite _)).mpr (show (H.neighborSet x).Nonempty from ⟨y, he⟩)
  omega

theorem map (e : V ↪ W) (sub : G.map e ≤ J) :
    Leads J (e '' U) (e '' O) (e '' X) (H.map e) := by
  refine ⟨((map_monotone e) h.sub).trans sub, ?_, ?_⟩
  · intro w
    by_cases hw : w ∈ Set.range e
    · obtain ⟨v, rfl⟩ := hw
      rw [neighborSet_map, Set.ncard_image_of_injective _ e.injective]
      simpa only [e.injective.mem_set_image] using h.degree v
    have off (A : Set V) : w ∉ e '' A := fun ⟨v, _, h⟩ ↦ hw ⟨v, h⟩
    have empty : (H.map e).neighborSet w = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun y hy ↦ ?_
      obtain ⟨v, _, _, h, _⟩ := (map_adj e H _ _).mp hy
      exact hw ⟨v, h⟩
    simp [empty, off]
  · rintro _ ⟨v, hv, rfl⟩
    obtain ⟨u, hu, hr⟩ := h.reaches _ hv
    let f : H →g H.map e := ⟨e, fun {_ _} a ↦ map_adj_apply.mpr a⟩
    exact ⟨e u, ⟨u, hu, rfl⟩, hr.map f⟩

end Leads

lemma Links.map (h : Links G U O T H) (e : V ↪ W) (sub : G.map e ≤ J) :
    Links J (e '' U) (e '' O) (e '' T) (H.map e) := by
  have hh := h.toLeads.map e sub
  rw [Set.image_union] at hh
  refine ⟨hh, Set.disjoint_left.mpr ?_, Set.image_mono h.old⟩
  rintro _ ⟨v, hv, rfl⟩ ⟨u, hu, he⟩
  exact Set.disjoint_left.mp h.apart hv (e.injective he ▸ hu)

lemma Result.leads [Finite V] {L : Set (SwitchPath G)}
    (h : Result H L U (tips B U) X) (old : Original G U B) (a : Activated G B X H) :
    Leads G U (tips B U) X H := by
  refine ⟨a.sub, a.incidence old, ?_⟩
  intro x hx
  by_cases hm : x ∈ tips B U ∩ X
  · exact ⟨x, hm.1, Reachable.rfl⟩
  obtain ⟨p, hp, hv⟩ := (h.cover x).mpr ⟨hx, hm⟩
  have hs : p.src ∈ p.ends := .inl rfl
  have hd : p.dst ∈ p.ends := .inr rfl
  have ends : p.src ∈ Access.pairedEnds L := ⟨p, hp, hs⟩
  rw [h.ends] at ends
  rcases ends.1 with h₁ | h₂
  · exact ⟨p.src, h₁, p.reaches (h.components.sub _ hp) hv (p.ends_subset hs)⟩
  · exact ⟨p.dst, h.old p hp _ hs _ hd p.ne h₂,
      p.reaches (h.components.sub _ hp) hv (p.ends_subset hd)⟩

end Chvatal.Strands
