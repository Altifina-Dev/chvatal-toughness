import Chvatal.Access.Deletion

/-!
# Choosing the extra pairs

Every two pairs from the same unit have a common label. Freedom from
conflicts makes their units distinct and gives the degree bound of 100.
-/

namespace Chvatal.Access.Network.Family

open scoped Classical

variable {V K : Type*} {M : Family V K} {F : Finset M.Edge} {b : M.Bins}

def selected (F : Finset M.Edge) (k : K) := {x | ∃ e ∈ F, e.key = k ∧ x ∈ e.ends}

lemma Bins.injective {x : V} {e f : M.Edge} (free : b.conflicts.Free F)
    (he : e ∈ F) (hf : f ∈ F) (hx : x ∈ e.ends) (hx' : x ∈ f.ends)
    (eq : b.bin x e.key = b.bin x f.key) : e = f :=
  Classical.byContradiction fun hn ↦ free e he f hf ⟨hn, x, hx, hx', eq⟩

lemma Bins.unique [Finite V] (h : M.Spare) (free : b.conflicts.Free F)
    {e f : M.Edge} (he : e ∈ F) (hf : f ∈ F) (eq : e.key = f.key) : e = f := by
  by_cases hd : Disjoint e.ends f.ends
  · have hs : e.ends ∪ f.ends ⊆ M.members f.key := Set.union_subset (eq ▸ e.sub) f.sub
    have hc := (Set.ncard_le_ncard hs).trans (h.size _)
    rw [Set.ncard_union_eq hd, e.size, f.size] at hc
    omega
  · obtain ⟨x, hx, hx'⟩ := Set.not_disjoint_iff.mp hd
    exact Bins.injective free he hf hx hx' (congrArg (b.bin x) eq)

structure Extra (M : Family V K) (C : K → Set V) : Prop where
  sub : ∀ k, C k ⊆ M.members k
  pair : ∀ k, C k = ∅ ∨ (C k).ncard = 2
  bound : ∀ x, {k | x ∈ C k}.ncard ≤ 100
  connected : ∀ c, (∀ k, Same c (C k)) → Same c M.labels

theorem Spare.select [Finite V] [Finite K] (h : M.Spare) (hne : M.labels.Nonempty) :
    ∃ C, M.Extra C := by
  let := Fintype.ofFinite V
  let := Fintype.ofFinite K
  obtain ⟨b⟩ := h.bins
  obtain ⟨F, hf, free⟩ := h.forest b hne
  refine ⟨selected F, ?_, ?_, ?_, ?_⟩
  · rintro k x ⟨e, _, rfl, hx⟩
    exact e.sub hx
  · intro k
    rcases (selected F k).eq_empty_or_nonempty with h₀ | ⟨x, e, he, rfl, _⟩
    · exact .inl h₀
    right
    have heq : selected F e.key = e.ends := by
      ext z
      refine ⟨?_, fun hz ↦ ⟨e, he, rfl, hz⟩⟩
      rintro ⟨f, hf', eq, hz⟩
      exact Bins.unique h free hf' he eq ▸ hz
    rw [heq, e.size]
  · intro x
    refine le_trans (Set.ncard_le_ncard_of_injOn (b.bin x)
      (t := Set.univ) (fun _ _ ↦ Set.mem_univ _) ?_) (by simp)
    rintro k ⟨e, he, rfl, hx⟩ t ⟨f, hf', rfl, hx'⟩ heq
    exact congrArg Edge.key (Bins.injective free he hf' hx hx' heq)
  · intro c hc x hx z hz
    have link := hf.spans (h.all_linked ⟨x, hx⟩ ⟨z, hz⟩)
    exact link.map_eq (fun v ↦ c v.val) (fun e he ↦
      hc e.key _ ⟨e, he, rfl, .inl rfl⟩ _ ⟨e, he, rfl, .inr rfl⟩)

end Chvatal.Access.Network.Family
