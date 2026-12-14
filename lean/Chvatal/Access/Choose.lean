import Chvatal.Access.Forest
import Chvatal.Access.Balance

/-!
# Joining the prescribed pairs and the forest

If only one other label exists, the prescribed pairs alone suffice.
Otherwise their load is at most 200, leaving room for the forest.
-/

namespace Chvatal.Access.Network.Family

open scoped Classical

variable {V K : Type*} {M : Family V K} {y : V} {P : Set K} [Finite V] [Finite K]

lemma Request.parts (p : M.Request y P) (h : M.Valid) :
    ∃ (a : P → V) (C : K → Set V), (∀ k, a k ∈ M.members k.val \ {y}) ∧
      (M.rest y P).Extra C ∧ ∀ x, {k | a k = x}.ncard + {k | x ∈ C k}.ncard ≤ 300 := by
  by_cases many : (M.labels \ {y}).Nontrivial
  · obtain ⟨a, ha, hc⟩ := p.balance h many
    obtain ⟨C, hC⟩ := (h.rest_spare p.terminal p.allowed p.cap).select p.other
    exact ⟨a, C, ha, hC, fun x ↦ Nat.add_le_add (hc x) (hC.bound x)⟩
  have hs : (M.labels \ {y}).Subsingleton := by
    intro x hx z hz
    exact Classical.byContradiction fun hn ↦ many ⟨x, hx, z, hz, hn⟩
  choose a ha using p.candidate h
  refine ⟨a, fun _ ↦ ∅, ha, ⟨by simp, by simp, by simp, ?_⟩, ?_⟩
  · exact fun c _ _ hx _ hz ↦ congrArg c (hs hx hz)
  · intro x
    have hc : {k | a k = x}.ncard ≤ 300 := (Set.ncard_le_card _).trans p.cap
    simpa using hc

theorem Request.choose (p : M.Request y P) (h : M.Valid) : ∃ D, M.Chosen y P D := by
  obtain ⟨a, C, ha, hC, hc⟩ := p.parts h
  let D (k : K) := if hk : k ∈ P then ({y, a ⟨k, hk⟩} : Set V) else C k
  have empty (k) (hk : k ∈ P) : C k = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ hx ↦ (hC.sub k hx).2.2 hk
  have avoid (k) : y ∉ C k := fun hy ↦ (hC.sub k hy).1.2 rfl
  have use (k) : y ∈ D k ↔ k ∈ P := by
    by_cases hk : k ∈ P <;> simp [D, hk, avoid k]
  refine ⟨D, ?_, ?_, use, ?_, ?_⟩
  · intro k
    unfold D
    split
    · rename_i hk
      rintro x (rfl | rfl)
      · exact ⟨p.terminal, p.allowed hk⟩
      · exact (ha _).1
    · intro x hx
      exact ⟨(hC.sub _ hx).1.1, (hC.sub _ hx).2.1⟩
  · intro k
    unfold D
    split
    · rename_i hk
      have hn : a ⟨k, hk⟩ ≠ y := (ha _).2
      exact .inr (Set.ncard_pair hn.symm)
    · exact hC.pair _
  · intro x _
    by_cases hx : x = y
    · subst x
      rw [show {k | y ∈ D k} = P from Set.ext use]
      exact p.cap
    have sub : {k | x ∈ D k} ⊆ Subtype.val '' {k | a k = x} ∪ {k | x ∈ C k} := by
      intro k hk
      change x ∈ D k at hk
      unfold D at hk
      split at hk
      · rename_i hp
        exact .inl ⟨⟨k, hp⟩, Eq.symm (Or.resolve_left hk hx), rfl⟩
      · exact .inr hk
    refine (Set.ncard_le_ncard sub).trans ((Set.ncard_union_le _ _).trans ?_)
    rw [Set.ncard_image_of_injective _ Subtype.val_injective]
    exact hc x
  · intro c hsame
    apply hC.connected c
    intro k
    by_cases hk : k ∈ P
    · rw [empty k hk]
      simp [Same]
    · have eq : D k = C k := by simp [D, hk]
      rw [← eq]
      exact hsame _ (mt (use k).mp hk)

end Chvatal.Access.Network.Family
