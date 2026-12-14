import Chvatal.Access.Merge

/-!
# Doubling the number of available exits

In a round with odd group count, omit the exceptional small group if
there is one. All other groups spend one exit. A final round with two
chosen exits absorbs the exceptional group.
-/

namespace Chvatal.Access

open SimpleGraph

variable {V A : Type*} {G : SimpleGraph V} {X E E' : Set V} {Q R : Set (SwitchPath G)}
    {U : A → Set V} {B : Set A} {f : A → V} {n : ℕ}

lemma choose_active [Finite A] (h : Almost U n) :
    ∃ B : Set A, Even B.ncard ∧ (Bᶜ : Set A).Subsingleton ∧
      ∀ a ∈ B, ∀ b, b ∉ B → n+2 ≤ (U a).ncard := by
  by_cases he : Even (Set.univ : Set A).ncard
  · exact ⟨Set.univ, he, by simp, by simp⟩
  have hn : (Set.univ : Set A).Nonempty := by
    by_contra h'
    rw [Set.not_nonempty_iff_eq_empty.mp h', Set.ncard_empty] at he
    exact he ⟨0, rfl⟩
  obtain ⟨a, _, hm⟩ := Set.Finite.exists_minimalFor
    (fun a ↦ (U a).ncard) Set.univ (Set.toFinite _) hn
  let B := (Set.univ : Set A) \ {a}
  have eq (b) : b ∉ B ↔ b = a := by simp [B]
  have hev : Even B.ncard := by
    have hc : B.ncard + 1 = (Set.univ : Set A).ncard :=
      Set.ncard_sdiff_singleton_add_one (Set.mem_univ _)
    rw [Nat.even_iff] at he ⊢
    omega
  refine ⟨B, hev, fun b hb c hc ↦ ((eq _).mp hb).trans ((eq _).mp hc).symm, ?_⟩
  intro b hb c hc
  have hne : b ≠ a := hb.2
  rcases h b a hne with h' | h'
  · exact h'
  · have hba : (U a).ncard ≤ (U b).ncard := le_of_not_gt fun hlt ↦
      hlt.not_ge (hm (Set.mem_univ _) hlt.le)
    exact h'.trans hba

lemma Groups.start [Finite V] (h : Groups X U) (T : ExitTree G X E) (he : Even B.ncard) :
    ∃ f : A → V, ∃ Q : Set (SwitchPath G), Round X E U B f Q := by
  obtain ⟨f, hf, inj⟩ := h.representatives
  have hs : f '' B ⊆ X := by
    rintro z ⟨a, _, rfl⟩
    exact h.subset a (hf a)
  obtain ⟨Q, hQ, ends, _⟩ := T.pair hs (by rw [Set.ncard_image_of_injective _ inj]; exact he)
  exact ⟨f, Q, h, hf, hQ, ends⟩

namespace Round

variable [Finite V] (h : Round X E U B f Q)
include h

lemma double (old : Almost U n) (single : (Bᶜ : Set A).Subsingleton)
    (omit_small : ∀ a ∈ B, ∀ b, b ∉ B → n+2 ≤ (U a).ncard) :
    Almost (merged U B f Q) (2*n) := by
  have bad (s) (hs : (merged U B f Q s).ncard < 2*n+2) :
      ∃ a ∈ s.val, a ∉ B ∨ (a ∈ B ∧ (U a).ncard < n+2) := by
    rcases h.kind s with ⟨a, ha, b, hb, _, eq, hc⟩ | ⟨a, ha, eq, _⟩
    · rw [eq]
      by_cases h₁ : (U a).ncard < n+2
      · exact ⟨a, .inl rfl, .inr ⟨ha, h₁⟩⟩
      exact ⟨b, .inr rfl, .inr ⟨hb, by omega⟩⟩
    · exact ⟨a, by rw [eq]; exact rfl, .inl ha⟩
  intro s t hn
  by_contra! hst
  obtain ⟨a, ha, h₁⟩ := bad s hst.1
  obtain ⟨b, hb, h₂⟩ := bad t hst.2
  have hne : a ≠ b := by
    intro he
    exact hn (Subtype.ext (Blocks.unique h.bundle h.ends h.inj s.property t.property ha (he.symm ▸ hb)))
  rcases h₁ with ha' | ⟨ha', ha''⟩ <;> rcases h₂ with hb' | ⟨hb', hb''⟩
  · exact hne (single ha' hb')
  · exact hb''.not_ge (omit_small b hb' a ha')
  · exact ha''.not_ge (omit_small a ha' b hb')
  · exact (old a b hne).elim ha''.not_ge hb''.not_ge

lemma catch_up (old : Almost U n) (omit_large : ∀ a, a ∉ B → n+2 ≤ (U a).ncard)
    (s) : n+2 ≤ (merged U B f Q s).ncard := by
  rcases h.kind s with ⟨a, _, b, _, hn, _, hc⟩ | ⟨a, ha, _, he⟩
  · have := old a b hn
    have := h.groups.minimum a
    have := h.groups.minimum b
    omega
  · rw [he]; exact omit_large _ ha

lemma combine (hx : Disjoint X (E ∪ E')) (he : Disjoint E E')
    (hr : Bundle X E' R) (next : Joins (merged U B f Q) R) :
    Bundle X (E ∪ E') (Q ∪ R) ∧ Joins U (Q ∪ R) := by
  have hd : Disjoint (pairedEnds Q) (pairedEnds R) := by
    rw [h.ends]
    exact Set.disjoint_left.mpr fun _ hz hw ↦ (merged_subset (next.ends hw)).2 hz
  exact ⟨h.bundle.union hr hx he hd, h.joins next⟩

end Round

universe u v

/-- All but possibly one group have at least n + 2 exits. -/
def Ready {V : Type u} (G : SimpleGraph V) (X E : Set V) (n : ℕ) : Prop :=
  ∀ (A : Type v) [Finite A], CanJoin G X E n A

/-- Every group has at least n + 2 exits. -/
def Full {V : Type u} (G : SimpleGraph V) (X E : Set V) (n : ℕ) : Prop :=
  ∀ {A : Type v} [Finite A] (U : A → Set V), Groups X U → (∀ a, n+2 ≤ (U a).ncard) →
    ∃ Q : Set (SwitchPath G), Bundle X E Q ∧ Joins U Q

variable [Finite V]

lemma Ready.step (next : Ready.{_, v} G X E' (2*n)) (T : ExitTree G X E)
    (hx : Disjoint X (E ∪ E')) (he : Disjoint E E') : Ready.{_, v} G X (E ∪ E') n := by
  intro A _ U h old
  obtain ⟨B, hev, hs, ho⟩ := choose_active old
  obtain ⟨f, Q, hQ⟩ := h.start T hev
  obtain ⟨R, hR, hnext⟩ := next (Blocks B f Q) _ hQ.groups_after (hQ.double old hs ho)
  exact ⟨_, hQ.combine hx he hR hnext⟩

lemma Full.catch_up (next : Full.{_, v} G X E' n) (T : ExitTree G X E)
    (hx : Disjoint X (E ∪ E')) (he : Disjoint E E') : Ready.{_, v} G X (E ∪ E') n := by
  intro A _ U h old
  by_cases large : ∀ a, n+2 ≤ (U a).ncard
  · obtain ⟨Q, hQ, hj⟩ := next U h large
    exact ⟨Q, hQ.enlarge Set.subset_union_right, hj⟩
  push Not at large
  obtain ⟨a, ha⟩ := large
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact ⟨∅, Bundle.empty, Joins.trivial _⟩
  obtain ⟨b, hb⟩ := exists_ne a
  let B : Set A := {a, b}
  have hev : Even B.ncard := by
    unfold B
    rw [Set.ncard_insert_of_notMem (show a ∉ ({b} : Set A) from hb.symm), Set.ncard_singleton]
    exact ⟨1, rfl⟩
  obtain ⟨f, Q, hQ⟩ := h.start T hev
  have hlo (c) (hc : c ∉ B) : n+2 ≤ (U c).ncard :=
    (old c a (fun h ↦ hc (.inl h))).resolve_right ha.not_ge
  obtain ⟨R, hR, hnext⟩ := next _ hQ.groups_after (hQ.catch_up old hlo)
  exact ⟨_, hQ.combine hx he hR hnext⟩

end Chvatal.Access
