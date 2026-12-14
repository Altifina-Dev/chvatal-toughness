import Chvatal.Access.Network

/-!
# Contracting the far side of a tight cut

Keeping one side and replacing its complement by z preserves each
incidence on the kept side. The incidences at z are exactly the cut.
Inactive vertices outside the kept side have degree zero.
-/

namespace Chvatal.Access.Network

open scoped Classical

variable {V E : Type*} (N : Network V E) (A : Set V) (z : V)

noncomputable def collapse (A : Set V) (z x : V) := if x ∈ A then x else z

noncomputable def side : Network V E where
  active := N.touches A
  ends e := collapse A z '' N.ends e
  term := insert z (N.term ∩ A)

variable {N A z} {y x : V} {e : E} {B : Set E}

lemma side_mem (hz : z ∉ A) (hx : x ∈ A) :
    x ∈ (N.side A z).ends e ↔ x ∈ N.ends e := by
  constructor
  · rintro ⟨w, hw, he⟩
    unfold collapse at he
    split at he
    · exact he ▸ hw
    · exact (hz (he.symm ▸ hx)).elim
  · exact fun h ↦ ⟨x, h, by simp [collapse, hx]⟩

lemma side_inc (N : Network V E) (hz : z ∉ A) (hx : x ∈ A) :
    (N.side A z).inc x = N.inc x := by
  ext e
  exact ⟨fun h ↦ ⟨h.1.1, (side_mem hz hx).mp h.2⟩,
    fun h ↦ ⟨⟨h.1, x, h.2, hx⟩, (side_mem hz hx).mpr h.2⟩⟩

lemma side_term (N : Network V E) (hz : z ∉ A) (hx : x ∈ A) :
    x ∈ (N.side A z).term ↔ x ∈ N.term := by
  have hn : x ≠ z := fun e ↦ hz (e ▸ hx)
  simp [side, hn, hx]

lemma side_dead (N : Network V E) (hx : x ∉ A) (hn : x ≠ z) :
    (N.side A z).inc x = ∅ := by
  refine Set.eq_empty_of_forall_notMem ?_
  rintro e ⟨_, w, _, he⟩
  unfold collapse at he
  split at he
  · rename_i h; exact hx (he ▸ h)
  · exact hn he.symm

lemma side_cut (N : Network V E) (hz : z ∉ A) :
    (N.side A z).inc z = N.cut A := by
  ext e
  constructor
  · rintro ⟨ha, u, hu, he⟩
    refine ⟨ha, ha.1, u, hu, ?_⟩
    intro h
    exact hz ((show u = z by simpa [collapse, h] using he) ▸ h)
  · rintro ⟨ha, _, u, hu, hn⟩
    exact ⟨ha, u, hu, by simp [collapse, show u ∉ A from hn]⟩

lemma side_pre (hz : z ∉ A) (hy : y ∈ A) (pre : N.Prescription y B) :
    (N.side A z).Prescription y B := by
  refine ⟨(N.side_term hz hy).mpr pre.terminal, ⟨z, .inl rfl, fun e ↦ hz (e.symm ▸ hy)⟩,
    ?_, pre.some, pre.cap⟩
  rw [N.side_inc hz hy]
  exact pre.allowed

lemma lift_split (hz : z ∈ N.term) (hz' : z ∉ A) {U : Set V} (hs : (N.side A z).split U) :
    N.split (collapse A z ⁻¹' U) := by
  have same (x) (hx : x ∈ (N.side A z).term) : x ∈ N.term ∧ collapse A z x = x := by
    rcases hx with rfl | ⟨hm, ha⟩
    · exact ⟨hz, by simp [collapse, hz']⟩
    · exact ⟨hm, by simp [collapse, ha]⟩
  obtain ⟨⟨a, ha, ha'⟩, ⟨b, hb, hb'⟩⟩ := hs
  exact ⟨⟨a, (same a ha).1, by change collapse A z a ∈ U; rw [(same a ha).2]; exact ha'⟩,
    ⟨b, (same b hb).1, by change collapse A z b ∉ U; rw [(same b hb).2]; exact hb'⟩⟩

lemma lift_cut (N : Network V E) (A : Set V) (z : V) (U : Set V) :
    N.cut (collapse A z ⁻¹' U) ⊆ (N.side A z).cut U := by
  rintro e ⟨⟨he, a, ha, ha'⟩, _, b, hb, hb'⟩
  have ht : e ∈ N.touches A := by
    by_cases h : a ∈ A
    · exact ⟨he, a, ha, h⟩
    by_cases h' : b ∈ A
    · exact ⟨he, b, hb, h'⟩
    change collapse A z a ∈ U at ha'
    change collapse A z b ∉ U at hb'
    simp [collapse, h, h'] at ha' hb'
    exact (hb' ha').elim
  exact ⟨⟨ht, _, ⟨a, ha, rfl⟩, ha'⟩, ht, _, ⟨b, hb, rfl⟩, hb'⟩

variable [Finite E]

lemma Regular.side (reg : N.Regular) (hz : z ∈ N.term) (hz' : z ∉ A)
    (tight : (N.cut A).ncard = 400) : (N.side A z).Regular := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro e ⟨he, x, hx, ha⟩
    obtain ⟨w, hn, eq⟩ := reg.mate (x := x) (e := e) ⟨he, hx⟩
    refine ⟨x, collapse A z w, ?_, ?_⟩
    · unfold collapse
      split
      · exact hn
      · exact fun e ↦ hz' (e ▸ ha)
    · change collapse A z '' N.ends e = _
      rw [eq, Set.image_insert_eq, Set.image_singleton]
      simp only [collapse, ha, ite_true]
  · rintro x (rfl | ⟨hx, ha⟩)
    · rw [N.side_cut hz', tight]
    · rw [N.side_inc hz' ha, reg.large x hx]
  · intro x hn
    by_cases hx : x ∈ A
    · rw [N.side_inc hz' hx]
      exact reg.small x fun h ↦ hn (.inr ⟨h, hx⟩)
    rw [N.side_dead hx (show x ≠ z from fun he ↦ hn (.inl he)), Set.ncard_empty]
    decide
  · intro U hs
    exact (reg.cuts _ (lift_split hz hz' hs)).trans (Set.ncard_le_ncard (N.lift_cut A z U))

/-- The nonterminal edge consumes a place on the cut in addition
to the incidences of the terminal z. At least one edge at z therefore
remains entirely on the far side and disappears on contraction. -/
lemma Regular.smaller (reg : N.Regular) (hz : z ∈ N.term) (hz' : z ∉ A)
    (tight : (N.cut A).ncard = 400) (he : e ∈ N.cut A) (hn : N.internal e) :
    (N.side A z).active.ncard < N.active.ncard := by
  have hs : N.touches A ⊆ N.active := fun _ h ↦ h.1
  by_contra! h
  have eq := Set.eq_of_subset_of_ncard_le hs h
  have sub : N.inc z ⊆ N.cut A := by
    intro a ha
    exact ⟨eq.symm ▸ ha.1, ha.1, z, ha.2, hz'⟩
  have same := Set.eq_of_subset_of_ncard_le sub (by rw [tight, reg.large _ hz])
  exact hn z (show e ∈ N.inc z from same.symm ▸ he).2 hz

end Chvatal.Access.Network
