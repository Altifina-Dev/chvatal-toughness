import Chvatal.Access.Glue

/-!
# Reduction to independent nonterminals

If removal of an edge between nonterminals spoils a cut, this edge
crosses a tight cut. Contract the two sides in turn and transfer the
chosen incidences from the first contraction to the second. The number
of active edges strictly decreases in both contractions. This leaves
vertices of degree two in place for the independent case, where they
represent a choice of a pair.
-/

namespace Chvatal.Access.Network

variable {V E : Type*} {N : Network V E} {A : Set V} {y z : V} {B S : Set E} {e : E}

def drop (N : Network V E) (e : E) : Network V E :=
  {N with active := N.active \ {e}}

lemma drop_inc (N : Network V E) (e : E) (x : V) :
    (N.drop e).inc x = N.inc x \ {e} := by
  ext a
  exact ⟨fun h ↦ ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h ↦ ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩

lemma drop_cut (N : Network V E) (e : E) (A : Set V) :
    (N.drop e).cut A = N.cut A \ {e} := by
  ext a
  constructor
  · rintro ⟨⟨⟨h, hn⟩, hu⟩, _, hv⟩
    exact ⟨⟨⟨h, hu⟩, h, hv⟩, hn⟩
  · rintro ⟨⟨⟨h, hu⟩, _, hv⟩, hn⟩
    exact ⟨⟨⟨h, hn⟩, hu⟩, ⟨h, hn⟩, hv⟩

lemma drop_terminal (hn : N.internal e) (hx : z ∈ N.term) :
    (N.drop e).inc z = N.inc z := by
  rw [drop_inc]
  exact Set.Subset.antisymm Set.sdiff_subset (fun a h ↦
    ⟨h, fun eq ↦ hn z ((show a = e from eq) ▸ h.2) hx⟩)

lemma Prescription.drop (p : N.Prescription y B) (hn : N.internal e) :
    (N.drop e).Prescription y B :=
  ⟨p.terminal, p.other, by rw [drop_terminal hn p.terminal]; exact p.allowed, p.some, p.cap⟩

lemma Solution.restore (h : (N.drop e).Solution y B S) : N.Solution y B S := by
  have he (x) : S ∩ N.inc x = S ∩ (N.drop e).inc x := by
    rw [drop_inc]
    exact Set.Subset.antisymm (fun _ hm ↦ ⟨hm.1, hm.2, (h.sub hm.1).2⟩)
      (fun _ hm ↦ ⟨hm.1, hm.2.1⟩)
  refine ⟨fun _ h' ↦ (h.sub h').1, (he y).trans h.prescribed,
    fun x hx ↦ ?_, fun x hx ↦ ?_, h.connected⟩
  · rw [he]; exact h.cap x hx
  · rw [he]; exact h.even x hx

def Independent (N : Network V E) := ∀ e ∈ N.active, ¬N.internal e

variable [Finite E]

lemma Regular.deletion (reg : N.Regular) (hn : N.internal e)
    (loose : ¬∃ A, N.split A ∧ e ∈ N.cut A ∧ (N.cut A).ncard = 400) :
    (N.drop e).Regular := by
  refine ⟨fun a h ↦ reg.pair a h.1, ?_, ?_, ?_⟩
  · intro x hx
    rw [drop_terminal hn hx]; exact reg.large x hx
  · intro x hx
    rw [drop_inc]; exact (Set.ncard_le_ncard Set.sdiff_subset).trans (reg.small x hx)
  · intro A hs
    rw [drop_cut]
    have h := reg.cuts A hs
    by_cases he : e ∈ N.cut A
    · have h' : (N.cut A).ncard ≠ 400 := fun eq ↦ loose ⟨A, hs, he, eq⟩
      have := Set.ncard_sdiff_singleton_add_one he
      omega
    · exact h.trans (Set.ncard_le_ncard (fun a ha ↦ ⟨ha, fun eq ↦ he ((show a = e from eq) ▸ ha)⟩))

omit [Finite E] in
lemma orient_cut (hs : N.split A) (he : e ∈ N.cut A) (tight : (N.cut A).ncard = 400)
    (y : V) : ∃ U, y ∈ U ∧ N.split U ∧ e ∈ N.cut U ∧ (N.cut U).ncard = 400 := by
  by_cases hy : y ∈ A
  · exact ⟨A, hy, hs, he, tight⟩
  · exact ⟨Aᶜ, hy, hs.compl, by rw [cut_compl]; exact he, by rw [cut_compl]; exact tight⟩

theorem reduce (base : ∀ M : Network V E, M.Regular → M.Independent →
    ∀ x D, M.Prescription x D → ∃ T, M.Solution x D T)
    (N : Network V E) (reg : N.Regular) (y : V) (B : Set E) (pre : N.Prescription y B) :
    ∃ S, N.Solution y B S := by
  by_cases hi : N.Independent
  · exact base N reg hi _ _ pre
  unfold Independent at hi
  push Not at hi
  obtain ⟨e, he, hn⟩ := hi
  by_cases hc : ∃ A, N.split A ∧ e ∈ N.cut A ∧ (N.cut A).ncard = 400
  · obtain ⟨U, hs, hu, ht⟩ := hc
    obtain ⟨A, hy, hs, hcut, tight⟩ := orient_cut hs hu ht y
    obtain ⟨z, hz, hz'⟩ := hs.2
    have hne : z ≠ y := fun eq ↦ hz' (eq.symm ▸ hy)
    have regL := reg.side hz hz' tight
    have preL := side_pre hz' hy pre
    have hL := reg.smaller hz hz' tight hcut hn
    obtain ⟨S, h⟩ := reduce base _ regL y B preL
    let D := S ∩ (N.side A z).inc z
    have hy' : y ∉ Aᶜ := fun h ↦ h hy
    have tight' : (N.cut Aᶜ).ncard = 400 := by rw [cut_compl, tight]
    have hcut' : e ∈ N.cut Aᶜ := by rw [cut_compl]; exact hcut
    have preR : (N.side Aᶜ y).Prescription y D := by
      refine ⟨.inl rfl, ⟨z, .inr ⟨hz, hz'⟩, hne⟩, ?_, h.uses regL preL (.inl rfl) hne,
        h.cap z (.inl rfl)⟩
      unfold D
      rw [N.side_cut hz', N.side_cut hy', cut_compl]
      exact Set.inter_subset_right
    have hR := reg.smaller pre.terminal hy' tight' hcut' hn
    obtain ⟨T, g⟩ := reduce base _ (reg.side pre.terminal hy' tight') y D preR
    exact ⟨S ∪ T, glue hy hz' hz h g⟩
  · have hlt : (N.drop e).active.ncard < N.active.ncard := by
      have h := Set.ncard_sdiff_singleton_add_one he
      change (N.active \ {e}).ncard < _
      omega
    obtain ⟨S, h⟩ := reduce base _ (reg.deletion hn hc) y B (pre.drop hn)
    exact ⟨S, h.restore⟩
termination_by N.active.ncard

end Chvatal.Access.Network
