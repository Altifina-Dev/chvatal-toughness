import Chvatal.Access.Choose
import Chvatal.Access.Pull

/-!
# Solving the terminal network

The prescription is carried on individual edge labels through all
contractions. A singleton prescription then gives connectivity of the
whole terminal set.
-/

namespace Chvatal.Access.Network

variable {V E : Type*} {N : Network V E} {y : V} {B S : Set E}

lemma Solution.all (q : N.Solution y B S) (reg : N.Regular) (p : N.Prescription y B)
    (c : V → Bool) (hc : ∀ e ∈ S, Same c (N.ends e)) : Same c N.term := by
  obtain ⟨e, he⟩ := p.some
  obtain ⟨z, hn, heq⟩ := reg.mate (p.allowed he)
  have hz : z ∈ N.ends e := by rw [heq]; exact .inr rfl
  have hs : e ∈ S ∩ N.inc y := q.prescribed.symm ▸ he
  have color (x) (hx : x ∈ N.term) : c x = c z := by
    by_cases h : x = y
    · exact h.symm ▸ hc _ hs.1 _ hs.2.2 _ hz
    · exact q.connected c (fun a ha _ ↦ hc a ha) _ ⟨h, .inl hx⟩ _
        ⟨hn.symm, .inr ⟨e, he, hz⟩⟩
  exact fun _ hx _ hu ↦ (color _ hx).trans (color _ hu).symm

variable [Finite V] [Finite E]

theorem solve (reg : N.Regular) (p : N.Prescription y B) : ∃ S, N.Solution y B S := by
  refine reduce ?_ N reg y B p
  intro M r hi x D pr
  have req : M.units.Request x (M.unitOf '' D) := by
    obtain ⟨z, hz, hn⟩ := pr.other
    exact ⟨pr.terminal, ⟨z, hz, hn⟩, Set.image_mono pr.allowed,
      (Set.ncard_image_le).trans pr.cap⟩
  obtain ⟨C, hC⟩ := req.choose (units_valid hi r pr)
  exact ⟨_, hC.realize hi r pr⟩

theorem Regular.connect (reg : N.Regular) (many : N.term.Nontrivial) :
    ∃ S ⊆ N.active, (∀ x, x ∉ N.term → Even (S ∩ N.inc x).ncard) ∧
      ∀ c, (∀ e ∈ S, Same c (N.ends e)) → Same c N.term := by
  obtain ⟨y, hy, z, hz, hn⟩ := many
  obtain ⟨e, he⟩ := (Set.ncard_pos (Set.toFinite _)).mp
    (show 0 < (N.inc y).ncard by rw [reg.large _ hy]; decide)
  have pr : N.Prescription y {e} :=
    ⟨hy, ⟨z, hz, hn.symm⟩, Set.singleton_subset_iff.mpr he, Set.singleton_nonempty _, by simp⟩
  obtain ⟨S, hS⟩ := solve reg pr
  exact ⟨S, hS.sub, hS.even, hS.all reg pr⟩

end Chvatal.Access.Network
