import Chvatal.Conflict.Exchange

/-!
# Named ends, quotas and separated moves

A state specifies the position of every named end. A move has a fixed
source name and destination. The source position may depend on the
state. The only geometric assumption here is that, after one of several
separated moves, the other moves can still be used together.
-/

namespace Chvatal.Rotations

open Finset
open scoped Classical

structure System (S N V M : Type*) where
  pos : S → N → V
  src : M → N
  dst : M → V
  usable : S → Finset M → Prop
  nil : ∀ s, usable s ∅
  mono : ∀ {s L K}, K ⊆ L → usable s L → usable s K
  play : ∀ {s m L}, m ∉ L → usable s (insert m L) →
    ∃ t, usable t L ∧ pos t (src m) = dst m ∧ ∀ i, i ≠ src m → pos t i = pos s i

namespace System

variable {S N V M : Type*} (A : System S N V M) (F : Finset (Finset V)) (k : ℕ)
    (I : Finset N) (s : S)

noncomputable def occupants (U : Finset V) := {i ∈ I | A.pos s i ∈ U}

def Feasible := ∀ U ∈ F, (A.occupants I s U).card ≤ k

noncomputable def blockers (m : M) : Finset N :=
  {i ∈ I | ∃ U ∈ F, A.dst m ∈ U ∧ (A.occupants I s U).card = k ∧ A.pos s i ∈ U}

def Separate (L : Finset M) : Prop :=
  ∀ m ∈ L, ∀ n ∈ L, m ≠ n → ∀ U ∈ F, A.dst m ∈ U → A.dst n ∉ U

variable {A F k I s} {m n : M} {L K : Finset M} {i : N} {t : S}

lemma occupants_sub (A : System S N V M) (I : Finset N) (s : S) (U : Finset V) :
    A.occupants I s U ⊆ I := filter_subset _ _

lemma blockers_sub (A : System S N V M) (F : Finset (Finset V)) (k : ℕ)
    (I : Finset N) (s : S) (m : M) : A.blockers F k I s m ⊆ I := filter_subset _ _

lemma full_subset {U : Finset V} (hu : U ∈ F) (hy : A.dst m ∈ U)
    (he : (A.occupants I s U).card = k) :
    A.occupants I s U ⊆ A.blockers F k I s m := by
  intro i hi
  obtain ⟨hi,hp⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hi,U,hu,hy,he,hp⟩

lemma quota (h : (A.blockers F k I s m).Nonempty) :
    k ≤ (A.blockers F k I s m).card := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨_,U,hu,hy,he,_⟩ := mem_filter.mp hi
  exact he.symm.trans_le (card_le_card (full_subset hu hy he))

lemma Separate.subset (h : A.Separate F L) (hs : K ⊆ L) : A.Separate F K :=
  fun _ hm _ hn ↦ h _ (hs hm) _ (hs hn)

/-- Moving the source to a destination in no saturated test allows us
to assign the source, whether or not it was previously assigned. -/
lemma move_free (hk : 0 < k) (hf : A.Feasible F k I s)
    (hclear : A.blockers F k I s m = ∅)
    (hp : A.pos t (A.src m) = A.dst m)
    (ho : ∀ i, i ≠ A.src m → A.pos t i = A.pos s i) :
    A.Feasible F k (insert (A.src m) I) t := by
  intro U hu
  by_cases hy : A.dst m ∈ U
  · have hl : (A.occupants I s U).card < k := by
      apply lt_of_le_of_ne (hf U hu)
      intro he
      have hh := card_le_card (full_subset hu hy he)
      rw [hclear,card_empty,he] at hh
      exact hk.not_ge hh
    have hs : A.occupants (insert (A.src m) I) t U ⊆ insert (A.src m) (A.occupants I s U) := by
      intro i hi
      obtain ⟨hi,hx⟩ := mem_filter.mp hi
      by_cases he : i = A.src m
      · exact mem_insert.mpr (.inl he)
      rw [ho i he] at hx
      exact mem_insert_of_mem (mem_filter.mpr ⟨(mem_insert.mp hi).resolve_left he,hx⟩)
    exact (card_le_card hs).trans ((card_insert_le _ _).trans hl)
  · have hs : A.occupants (insert (A.src m) I) t U ⊆ A.occupants I s U := by
      intro i hi
      obtain ⟨hi,hx⟩ := mem_filter.mp hi
      have hn : i ≠ A.src m := by rintro rfl; exact hy (hp ▸ hx)
      rw [ho i hn] at hx
      exact mem_filter.mpr ⟨(mem_insert.mp hi).resolve_left hn,hx⟩
    exact (card_le_card hs).trans (hf U hu)

/-- No old destination gains a blocker. Every old set of blockers
loses the moving source if it contained it. -/
lemma old_blockers (hf : A.Feasible F k I s)
    (hp : A.pos t (A.src m) = A.dst m)
    (ho : ∀ i, i ≠ A.src m → A.pos t i = A.pos s i)
    (hsep : ∀ U ∈ F, A.dst n ∈ U → A.dst m ∉ U) :
    A.blockers F k I t n ⊆ (A.blockers F k I s n).erase (A.src m) := by
  intro i hi
  obtain ⟨hi,U,hu,hy,he,hx⟩ := mem_filter.mp hi
  have hn (j : N) (hj : A.pos t j ∈ U) : j ≠ A.src m := by
    rintro rfl
    exact hsep U hu hy (hp ▸ hj)
  have hs : A.occupants I t U ⊆ A.occupants I s U := by
    intro j hj
    obtain ⟨hj,hv⟩ := mem_filter.mp hj
    rw [ho j (hn j hv)] at hv
    exact mem_filter.mpr ⟨hj,hv⟩
  have he' := le_antisymm (hf U hu) (he.symm.trans_le (card_le_card hs))
  exact mem_erase.mpr ⟨hn i hx,mem_filter.mpr ⟨hi,U,hu,hy,he',by rwa [← ho i (hn i hx)]⟩⟩

end System
end Chvatal.Rotations
