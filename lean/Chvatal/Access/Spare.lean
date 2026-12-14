import Chvatal.Access.Units

/-!
# At least fifty remaining units cross every cut

Apply the original bound of 400 to each side separately. A unit counted
on both sides meets both parts. Every other counted unit either meets both
parts or contains the distinguished label.
-/

namespace Chvatal.Access.Network.Family

variable {V K : Type*} {M : Family V K} {y : V} {P : Set K}

structure Spare (M : Family V K) : Prop where
  degree : ∀ x ∈ M.labels, (M.list x).ncard ≤ 400
  size : ∀ k, (M.members k).ncard ≤ 3
  cuts : ∀ A, (M.labels ∩ A).Nonempty → (M.labels \ A).Nonempty →
    50 ≤ (M.across A).ncard

def rest (M : Family V K) (y : V) (P : Set K) : Family V K :=
  ⟨M.labels \ {y}, fun x ↦ M.list x \ P⟩

lemma Valid.rest_spare [Finite V] [Finite K] (h : M.Valid) (hy : y ∈ M.labels)
    (hp : P ⊆ M.list y) (hc : P.ncard ≤ 300) : (M.rest y P).Spare := by
  refine ⟨fun x hx ↦ ?_, fun k ↦ ?_, ?_⟩
  · exact (Set.ncard_le_ncard Set.sdiff_subset).trans (h.degree x hx.1).le
  · exact (Set.ncard_le_ncard (show (M.rest y P).members k ⊆ M.members k from
      fun _ hx ↦ ⟨hx.1.1, hx.2.1⟩)).trans (h.size k)
  intro A h₁ h₂
  let L := (M.rest y P).labels ∩ A
  let R := (M.rest y P).labels \ A
  let U := (M.rest y P).across A
  have hcL : 400 ≤ (M.across L).ncard := by
    obtain ⟨z, hz⟩ := h₁
    exact h.cuts L ⟨z, hz.1.1, hz⟩ ⟨y, hy, fun e ↦ e.1.2 rfl⟩
  have hcR : 400 ≤ (M.across R).ncard := by
    obtain ⟨z, hz⟩ := h₂
    exact h.cuts R ⟨z, hz.1.1, hz⟩ ⟨y, hy, fun e ↦ e.1.2 rfl⟩
  have both (k) (u v) (hu : u ∈ M.members k) (hv : v ∈ M.members k)
      (hl : u ∈ L) (hr : v ∈ R) (hn : k ∉ P) : k ∈ U :=
    ⟨⟨u, ⟨hl.1, hu.2, hn⟩, hl.2⟩, ⟨v, ⟨hr.1, hv.2, hn⟩, hr.2⟩⟩
  have hi : M.across L ∩ M.across R ⊆ P ∪ U := by
    rintro k ⟨⟨⟨u, hu, hl⟩, _⟩, ⟨v, hv, hr⟩, _⟩
    exact or_iff_not_imp_left.mpr (both k u v hu hv hl hr)
  have he : M.across L ∪ M.across R ⊆ M.list y ∪ U := by
    intro k hk
    refine or_iff_not_imp_left.mpr fun hn ↦ ?_
    have hne (x) (hx : x ∈ M.members k) : x ∈ (M.rest y P).labels :=
      ⟨hx.1, fun h ↦ hn ((show x = y from h) ▸ hx.2)⟩
    rcases hk with ⟨⟨u, hu, hl⟩, v, hv, hv'⟩ | ⟨⟨v, hv, hr⟩, u, hu, hu'⟩
    · exact both k u v hu hv hl ⟨hne v hv, fun e ↦ hv' ⟨hne v hv, e⟩⟩ (mt (@hp k) hn)
    · have ha : u ∈ A := Classical.byContradiction fun e ↦ hu' ⟨hne u hu, e⟩
      exact both k u v hu hv ⟨hne u hu, ha⟩ hr (mt (@hp k) hn)
  have hi' := (Set.ncard_le_ncard hi).trans (Set.ncard_union_le _ _)
  have he' := (Set.ncard_le_ncard he).trans (Set.ncard_union_le _ _)
  have hsum := Set.ncard_union_add_ncard_inter (M.across L) (M.across R)
  have := h.degree y hy
  change 50 ≤ U.ncard
  omega

end Chvatal.Access.Network.Family
