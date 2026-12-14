import Chvatal.Access.Units
import Chvatal.Layers

/-!
# Assigning the prescribed pairs

Hall's theorem suffices for the bound of 200 per terminal. Two possible
targets already give 400 places, more than all the prescribed requests.
If only one target is possible, the cut around that target and y gives
the required bound.
-/

namespace Chvatal.Access.Network.Family

variable {V K : Type*} {M : Family V K} {y x : V} {P : Set K}

structure Request (M : Family V K) (y : V) (P : Set K) : Prop where
  terminal : y ∈ M.labels
  other : (M.labels \ {y}).Nonempty
  allowed : P ⊆ M.list y
  cap : P.ncard ≤ 300

variable [Finite K]

lemma Request.candidate (p : M.Request y P) (h : M.Valid) (k : P) :
    (M.members k.val \ {y}).Nonempty := by
  have hc := h.cuts {y} ⟨y, p.terminal, rfl⟩ p.other
  have sub : M.across {y} ⊆ M.list y := by
    rintro u ⟨⟨a, ha, he⟩, _⟩
    exact (show a = y from he) ▸ ha.2
  have he := Set.eq_of_subset_of_ncard_le sub ((h.degree _ p.terminal).trans_le hc)
  exact (show k.val ∈ M.across {y} from he.symm ▸ p.allowed k.property).2

lemma Request.forced (p : M.Request y P) (h : M.Valid)
    (many : (M.labels \ {y}).Nontrivial)
    (hx : x ∈ M.labels \ {y}) (T : Set P)
    (single : ∀ k ∈ T, ∀ z ∈ M.members k.val \ {y}, z = x) :
    T.ncard ≤ 200 := by
  obtain ⟨z, hz, hn⟩ := many.exists_ne x
  have hs : (M.labels \ {x, y}).Nonempty := ⟨z, hz.1, by
    rintro (he | he)
    · exact hn he
    · exact hz.2 he⟩
  let A := Subtype.val '' T
  have hA : A ⊆ M.list y := by rintro _ ⟨k, _, rfl⟩; exact p.allowed k.property
  have hB : A ⊆ M.list x := by
    rintro _ ⟨k, hk, rfl⟩
    obtain ⟨a, ha⟩ := p.candidate h k
    exact single k hk a ha ▸ ha.1.2
  have sub : M.across {x,y} ⊆ (M.list x \ A) ∪ (M.list y \ A) := by
    rintro t ⟨⟨u, hu, he⟩, v, hv, hn'⟩
    have hnot : t ∉ A := by
      rintro ⟨k, hk, rfl⟩
      have hy : v ∉ ({y} : Set V) := fun he ↦ hn' (.inr he)
      exact hn' (.inl (single _ hk _ ⟨hv, hy⟩))
    rcases he with rfl | rfl
    · exact .inl ⟨hu.2, hnot⟩
    · exact .inr ⟨hu.2, hnot⟩
  have hc := (h.cuts {x,y} ⟨y, p.terminal, .inr rfl⟩ hs).trans
    ((Set.ncard_le_ncard sub).trans (Set.ncard_union_le _ _))
  have ha := Set.ncard_sdiff_add_ncard_of_subset hA
  have hb := Set.ncard_sdiff_add_ncard_of_subset hB
  have ht : A.ncard = T.ncard := Set.ncard_image_of_injective _ Subtype.val_injective
  rw [h.degree y p.terminal] at ha
  rw [h.degree x hx.1] at hb
  omega

lemma Request.balance [Finite V] (p : M.Request y P) (h : M.Valid)
    (many : (M.labels \ {y}).Nontrivial) :
    ∃ a : P → V, (∀ k, a k ∈ M.members k.val \ {y}) ∧ ∀ x, {k | a k = x}.ncard ≤ 200 := by
  let r (k : P) (z : V × Fin 200) := z.1 ∈ M.members k.val \ {y}
  have bound (T : Set P) : T.ncard ≤ (nextSet r T).ncard := by
    let W := {x | ∃ k ∈ T, x ∈ M.members k.val \ {y}}
    have he : nextSet r T = W ×ˢ (Set.univ : Set (Fin 200)) := by ext; simp [nextSet, W, r]
    rw [he, Set.ncard_prod, Set.ncard_univ, Nat.card_fin]
    by_cases hw : 1 < W.ncard
    · have hT : T.ncard ≤ 300 := (Set.ncard_le_card T).trans p.cap
      omega
    rcases T.eq_empty_or_nonempty with ht | ⟨k, hk⟩
    · rw [ht, Set.ncard_empty]; exact Nat.zero_le _
    obtain ⟨x, hx⟩ := p.candidate h k
    have hx' : x ∈ W := ⟨k, hk, hx⟩
    have hW := Set.ncard_le_one_iff_subsingleton.mp (le_of_not_gt hw)
    have h₁ := p.forced h many (x := x) ⟨hx.1.1, hx.2⟩ T
      (fun a ha z hz ↦ hW ⟨a, ha, hz⟩ hx')
    have h₂ : W.ncard = 1 := Set.ncard_eq_one.mpr ⟨x, hW.eq_singleton_of_mem hx'⟩
    omega
  obtain ⟨a, inj, ha⟩ := hall r bound
  refine ⟨fun k ↦ (a k).1, ha, fun x ↦ ?_⟩
  refine le_trans (Set.ncard_le_ncard_of_injOn (fun k ↦ (a k).2)
    (t := Set.univ) (fun _ _ ↦ Set.mem_univ _) ?_) (by simp)
  intro k hk t ht he
  exact inj (Prod.ext (Eq.trans hk (Eq.symm ht)) he)

end Chvatal.Access.Network.Family
