import Chvatal.Strands.Area

/-!
# Simultaneous changes on disjoint families of strands

For each activation use the changed graph on the union of the original
strands it touched. The degree drops by one exactly at the new positions.
No component contains two of them.
-/

namespace Chvatal.Strands

open SimpleGraph
open scoped Classical

variable {V I : Type*} {G B K H : SimpleGraph V} {U X : Set V} {u v : V}
    {x z : I → V} {T : I → Set V} {F : I → SimpleGraph V} {j : I → ℕ}

structure Original (G : SimpleGraph V) (U : Set V) (B : SimpleGraph V) : Prop where
  sub : B ≤ G
  support : ∀ a b, B.Adj a b → a ∈ U
  acyclic : B.IsAcyclic
  linear : Linear B
  positive : ∀ a ∈ U, (B.neighborSet a).Nonempty

structure Activated (G B : SimpleGraph V) (X : Set V) (H : SimpleGraph V) : Prop where
  sub : H ≤ G
  acyclic : H.IsAcyclic
  degree : ∀ u, (H.neighborSet u).ncard + (if u ∈ X then 1 else 0) = (B.neighborSet u).ncard
  apart : X.Pairwise fun u v ↦ ¬ H.Reachable u v

def names (x z : I → V) := {u | ∃ i, u = x i ∨ u = z i}

structure Independent (G B K : SimpleGraph V) (j : I → ℕ) (x z : I → V)
    (F : I → SimpleGraph V) (T : I → Set V) : Prop where
  trace : ∀ i, Trace G B K (x i) (j i) (z i) (F i) (T i)
  separate : Pairwise fun i k ↦ Disjoint (area B (T i)) (area B (T k))

namespace Independent

variable (h : Independent G B K j x z F T)
include h

lemma marked {i} (hu : u = x i ∨ u = z i) : u ∈ area B (T i) := by
  apply within_area
  rcases hu with rfl | rfl
  · exact (h.trace i).fixed
  · exact (h.trace i).moving

lemma same {i k} (hi : u ∈ area B (T i)) (hk : u ∈ area B (T k)) : i = k :=
  Classical.byContradiction fun hn ↦ Set.disjoint_left.mp (h.separate hn) hi hk

lemma unique : Function.Injective (fun p : I × Bool ↦ if p.2 then z p.1 else x p.1) := by
  rintro ⟨i, a⟩ ⟨k, b⟩ eq
  change (if a then z i else x i) = (if b then z k else x k) at eq
  have end_mem (l : I) (c : Bool) : (if c then z l else x l) ∈ area B (T l) := by
    cases c
    · exact h.marked (i := l) (.inl rfl)
    · exact h.marked (i := l) (.inr rfl)
  have he : i = k := h.same (end_mem i a) (eq.symm ▸ end_mem k b)
  subst k
  have hn := (h.trace i).state.ne
  cases a <;> cases b <;> simp [hn, hn.symm] at eq ⊢

lemma names_iff (i) (hu : u ∈ area B (T i)) : u ∈ names x z ↔ u = x i ∨ u = z i := by
  refine ⟨?_, fun he ↦ ⟨i, he⟩⟩
  rintro ⟨k, hk⟩
  exact h.same (h.marked hk) hu ▸ hk

lemma stays (i) (hu : u ∈ area B (T i)) (hr : (F i).Reachable u v) : v ∈ area B (T i) := by
  rw [reachable_iff_reflTransGen] at hr
  induction hr with
  | refl => exact hu
  | tail _ e ih => exact (h.trace i).closed ih e

theorem combine (old : Original G U B) :
    ∃ H, Activated G B (names x z) H ∧
      (∀ i, ∀ u ∈ area B (T i), H.neighborSet u = (F i).neighborSet u) ∧
      ∀ u, (¬∃ i, u ∈ area B (T i)) → H.neighborSet u = B.neighborSet u := by
  let R (i) := area B (T i)
  have ok : ConstantAlong (localGraph B R F) := agrees h.separate
    (fun _ _ hv _ e ↦ area_step hv e) (fun i _ hv _ e ↦ (h.trace i).closed hv e)
  have inside (i) (a) (ha : a ∈ R i) : localGraph B R F a = F i := equal_at h.separate ha
  have off (a) (ha : ¬∃ i, a ∈ R i) : localGraph B R F a = B := outside ha
  refine ⟨ok.paste, ⟨ok.sub ?_, ok.acyclic ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro a
    by_cases ha : ∃ i, a ∈ R i
    · obtain ⟨i, hi⟩ := ha
      rw [inside i a hi]
      exact (h.trace i).state.sub
    rw [off a ha]
    exact old.sub
  · intro a
    by_cases ha : ∃ i, a ∈ R i
    · obtain ⟨i, hi⟩ := ha
      rw [inside i a hi]
      exact (h.trace i).state.acyclic
    rw [off a ha]
    exact old.acyclic
  · intro a
    rw [ok.neighbors]
    by_cases ha : ∃ i, a ∈ R i
    · obtain ⟨i, hi⟩ := ha
      rw [inside i a hi, ← (h.trace i).state.degree a]
      have hne := (h.trace i).state.ne
      have hh := h.names_iff i hi
      by_cases hx : a = x i
      · rw [ite_eq_left (hh.mpr (.inl hx))]
        simp [hit, hx, hne]
      · simp [hit, hh, hx]
    have hn : a ∉ names x z := by rintro ⟨i, hi⟩; exact ha ⟨i, h.marked hi⟩
    simp [off a ha, hn]
  · rintro a ⟨i, hi⟩ b ⟨k, hk⟩ hn hr
    have hu := h.marked hi
    have hr' := (ok.reach hr).2
    rw [inside i a hu] at hr'
    obtain rfl := h.same (h.stays i hu hr') (h.marked hk)
    rcases hi with rfl | rfl <;> rcases hk with rfl | rfl
    · exact hn rfl
    · exact (h.trace i).state.apart hr'
    · exact (h.trace i).state.apart hr'.symm
    · exact hn rfl
  · intro i a ha
    rw [ok.neighbors, inside i a ha]
  · intro a ha
    rw [ok.neighbors, off a ha]

end Independent

end Chvatal.Strands
