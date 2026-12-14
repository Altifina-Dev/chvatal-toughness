import Chvatal.Access.Majority

/-!
# Realizing the chosen pairs in the network

An edge of a star is used when its terminal is chosen. A unit that
represents a single edge either chooses both its terminals or neither.
These rules leave degree zero or two at the center of each star.
-/

namespace Chvatal.Access.Network

variable {V E : Type*} {N : Network V E} {x y z : V} {e : E} {B : Set E}
    {C : V ⊕ E → Set V}

def picked (N : Network V E) (C : V ⊕ E → Set V) :=
  {e | e ∈ N.active ∧ ∃ x ∈ N.term, x ∈ N.ends e ∧ x ∈ C (N.unitOf e)}

namespace Family.Chosen

variable (q : N.units.Chosen y (N.unitOf '' B) C)
    (hi : N.Independent) (reg : N.Regular) (p : N.Prescription y B)
include q

lemma direct (e : E) : C (.inr e) ⊆ N.ends e := by
  intro x hx
  obtain ⟨_, a, ha, he⟩ := q.sub _ hx
  exact (unit_right he).1 ▸ ha.2

include hi reg

lemma picked_at (hx : x ∈ N.term) (he : e ∈ N.inc x) :
    e ∈ N.picked C ↔ x ∈ C (N.unitOf e) := by
  refine ⟨?_, fun h ↦ ⟨he.1, x, hx, he.2, h⟩⟩
  rintro ⟨_, a, ha, ha', hac⟩
  cases h : N.unitOf e with
  | inl z =>
    obtain ⟨hm, hz⟩ := (unit_left hi reg he.1).mp h
    let u : N.inc z := ⟨e, he.1, hm⟩
    have eq := (mate_eq hi reg hz u ha ha').symm.trans (mate_eq hi reg hz u hx he.2)
    rw [h] at hac
    exact eq ▸ hac
  | inr b =>
    have eq := (unit_right h).1
    rw [h] at hac
    subst b
    have hc : (C (.inr e)).ncard = 2 := (q.pair _).resolve_left
      (fun he ↦ Set.notMem_empty a (he ▸ hac))
    obtain ⟨u, v, _, hu⟩ := reg.pair e he.1
    have ht : (N.ends e).ncard ≤ (C (.inr e)).ncard := by
      rw [hu, hc]
      exact (Set.ncard_insert_le _ _).trans (by simp)
    rw [Set.eq_of_subset_of_ncard_le (q.direct e) ht (by rw [hu]; simp)]
    exact he.2

variable [Finite E]

include p in
lemma prescribed_edges : N.picked C ∩ N.inc y = B := by
  ext e
  constructor
  · rintro ⟨hs, he⟩
    obtain ⟨a, ha, eq⟩ := (q.prescribed _).mp ((q.picked_at hi reg p.terminal he).mp hs)
    exact unit_inj hi reg p p.terminal (p.allowed ha) he eq ▸ ha
  · intro he
    exact ⟨(q.picked_at hi reg p.terminal (p.allowed he)).mpr
      ((q.prescribed _).mpr ⟨e, he, rfl⟩), p.allowed he⟩

include p in
lemma cap [Finite V] (hx : x ∈ N.term) : (N.picked C ∩ N.inc x).ncard ≤ 300 := by
  refine le_trans (Set.ncard_le_ncard_of_injOn N.unitOf ?_
    ((unit_inj hi reg p hx).mono Set.inter_subset_right)) (q.bound x hx)
  exact fun _ h ↦ (q.picked_at hi reg hx h.2).mp h.1

include p in
lemma even (hz : z ∉ N.term) : Even (N.picked C ∩ N.inc z).ncard := by
  let L : Set (N.inc z) := {a | a.val ∈ N.picked C}
  have he : Subtype.val '' L = N.picked C ∩ N.inc z := by
    ext e
    exact ⟨by rintro ⟨a, h, rfl⟩; exact ⟨h, a.property⟩,
      fun h ↦ ⟨⟨e, h.2⟩, h.1, rfl⟩⟩
  have hm : mate hi reg hz '' L = C (.inl z) := by
    ext x
    constructor
    · rintro ⟨a, ha, rfl⟩
      have h := (q.picked_at hi reg (mate_term hi reg hz a) (mate_inc hi reg hz a)).mp ha
      rw [mate_unit hi reg hz a] at h
      exact h
    · intro hx
      obtain ⟨a, rfl⟩ := (mate_range hi reg hz).ge (q.sub _ hx)
      refine ⟨a, (q.picked_at hi reg (mate_term hi reg hz a) (mate_inc hi reg hz a)).mpr ?_, rfl⟩
      rw [mate_unit hi reg hz a]
      exact hx
  rw [← he, Set.ncard_image_of_injective _ Subtype.val_injective,
    ← Set.ncard_image_of_injective _ (mate_inj hi reg hz p), hm]
  rcases q.pair (.inl z) with h | h <;> simp [h]

omit [Finite E] in
lemma spoke {c : V → Bool} (hc : N.Respects (N.picked C) y c)
    (hz : z ∉ N.term) (hx : x ∈ C (.inl z)) (hne : x ≠ y) (hy : y ∈ N.term) :
    c x = c z := by
  obtain ⟨ht, a, ha, he⟩ := q.sub _ hx
  have hz' := ((unit_left hi reg ha.1).mp he).1
  let u : N.inc z := ⟨a, ha.1, hz'⟩
  have hp := (q.picked_at hi reg ht ha).mpr (he.symm ▸ hx)
  have no : y ∉ N.ends a := fun hm ↦ hne
    ((mate_eq hi reg hz u ht ha.2).symm.trans (mate_eq hi reg hz u hy hm))
  exact hc a hp no _ ha.2 _ hz'

omit [Finite E] in
include p in
lemma connected_picked [Finite V] (c : V → Bool) (hc : N.Respects (N.picked C) y c) :
    Same c (N.targets y B) := by
  have ht : Same c (N.term \ {y}) := by
    apply q.connected
    rintro (z | a) hn u hu v hv
    · have hnot : z ∉ N.term := by
        obtain ⟨_, b, hb, he⟩ := q.sub _ hu
        exact ((unit_left hi reg hb.1).mp he).2
      have h (x) (hx : x ∈ C (.inl z)) :=
        q.spoke hi reg hc hnot hx (fun eq ↦ hn (eq ▸ hx)) p.terminal
      exact (h u hu).trans (h v hv).symm
    · obtain ⟨hu', e, he, he'⟩ := q.sub _ hu
      have eq := (unit_right he').1
      subst a
      have hp := (q.picked_at hi reg hu' he).mpr (he'.symm ▸ hu)
      have no : y ∉ N.ends e := by
        intro hy
        exact hn (he' ▸ (q.picked_at hi reg p.terminal ⟨he.1, hy⟩).mp hp)
      exact hc e hp no _ (q.direct _ hu) _ (q.direct _ hv)
  have lift (z) (hz : z ∈ N.targets y B) : ∃ w ∈ N.term \ {y}, c z = c w := by
    by_cases h : z ∈ N.term
    · exact ⟨z, ⟨h, hz.1⟩, rfl⟩
    obtain ⟨a, ha, hm⟩ := hz.2.resolve_left h
    have he := (unit_left hi reg (p.allowed ha).1).mpr ⟨hm, h⟩
    have hy := (q.prescribed _).mpr (Set.mem_image_of_mem N.unitOf ha)
    rw [he] at hy
    have hcard := (q.pair (.inl z)).resolve_left (fun eq ↦ Set.notMem_empty _ (eq ▸ hy))
    obtain ⟨w, hw, hne⟩ := Set.exists_ne_of_one_lt_ncard
      (show 1 < (C (.inl z)).ncard by omega) y
    exact ⟨w, ⟨(q.sub _ hw).1, hne⟩, (q.spoke hi reg hc h hw hne p.terminal).symm⟩
  intro x hx z hz
  obtain ⟨u, hu, he⟩ := lift x hx
  obtain ⟨v, hv, he'⟩ := lift z hz
  exact he.trans ((ht _ hu _ hv).trans he'.symm)

include p in
theorem realize [Finite V] : N.Solution y B (N.picked C) :=
  ⟨fun _ h ↦ h.1, q.prescribed_edges hi reg p, fun _ ↦ q.cap hi reg p,
    fun _ ↦ q.even hi reg p, q.connected_picked hi reg p⟩

end Family.Chosen

end Chvatal.Access.Network
