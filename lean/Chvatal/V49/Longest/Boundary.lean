import Chvatal.V49.Longest.Detour

namespace Chvatal.V49.Longest

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {x y a b c d : V} {p : G.Walk x y}

variable {t : ℕ}

lemma stays_outside (z : ↥(outside p))
    (v : ↥((contacts p z)ᶜ : Set V))
    (h : (G.induce (contacts p z)ᶜ).Reachable
      ⟨z.val,fun hz ↦ z.property hz.1⟩ v) :
    ∃ hv : v.val ∈ outside p, (G.induce (outside p)).Reachable z ⟨v.val,hv⟩ := by
  rw [reachable_eq_reflTransGen] at h
  induction h with
  | refl => exact ⟨z.property,.rfl⟩
  | @tail w u _ he ih =>
    obtain ⟨hw,hr⟩ := ih
    have e : G.Adj w.val u.val := he
    have hu : u.val ∈ outside p := fun hm ↦
      u.property ⟨hm,⟨w.val,hw⟩,hr,e.symm⟩
    exact ⟨hu, hr.trans (Adj.reachable (show
      (G.induce (outside p)).Adj ⟨w.val,hw⟩ ⟨u.val,hu⟩ from e))⟩

/-- Deleting all contacts separates the outside component from at
least one path vertex. This is the only connectivity estimate used. -/
lemma MaxPath.boundary [Finite V] (h : MaxPath p) (hne : x ≠ y)
    (ht : Tough G t) (z : ↥(outside p)) : 2 * t ≤ (contacts p z).ncard := by
  by_contra! hsmall
  have hall (u) (hu : u ∈ p.support) : u ∈ contacts p z := by
    by_contra hnu
    obtain ⟨hout,_⟩ := stays_outside z ⟨u,hnu⟩ (ht.preconnected_delete hsmall _ _)
    exact hout hu
  obtain ⟨b,hb⟩ := successor p.start_mem_support hne
  exact h.next_free hb (hall x p.start_mem_support) (hall b (in_support hb).2)

/-- The successors of the contacts, together with one vertex of the
outside component, form an independent set. The only possible lost
successor is that of the final vertex. -/
theorem MaxPath.independent [Finite V] (h : MaxPath p) (hne : x ≠ y)
    (ht : Tough G t) (z : ↥(outside p)) : ∃ I : Set V, G.IsIndepSet I ∧ 2 * t ≤ I.ncard := by
  let S := contacts p z \ {y}
  choose f hf using fun i : ↥S ↦ successor i.property.1.1
    (show i.val ≠ y from i.property.2)
  have hinj : Function.Injective f := by
    intro i j e
    by_contra hn
    exact different h.path (hf i) (hf j) (fun h ↦ hn (Subtype.ext h)) e
  have hz (i : ↥S) : ¬ G.Adj (f i) z.val :=
    fun e ↦ h.next_free (hf i) i.property.1 ⟨(in_support (hf i)).2,z,.rfl,e⟩
  have hout : z.val ∉ Set.range f := by
    rintro ⟨i,hi⟩
    exact z.property (hi ▸ (in_support (hf i)).2)
  refine ⟨insert z.val (Set.range f),?_,?_⟩
  · rintro a (rfl|⟨i,rfl⟩) b (rfl|⟨j,rfl⟩) hab
    · exact (hab rfl).elim
    · exact fun e ↦ hz j e.symm
    · exact hz i
    · exact h.separate (hf i) (hf j) (fun e ↦ hab (congrArg f (Subtype.ext e)))
        i.property.1 j.property.1
  · rw [Set.ncard_insert_of_notMem hout, Set.ncard_range_of_injective hinj,
      Nat.card_coe_set_eq]
    have hs : contacts p z ⊆ insert y S := by
      intro i hi
      by_cases he : i = y
      · exact .inl he
      · exact .inr ⟨hi,he⟩
    exact (h.boundary hne ht z).trans ((Set.ncard_le_ncard hs).trans (Set.ncard_insert_le _ _))

end Chvatal.V49.Longest
