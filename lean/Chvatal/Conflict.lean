import Chvatal.Conflict.Exchange
import Mathlib.Data.Fintype.Option

/-!
# Conflict-free spanning forests in multigraphs

Lemma 2.5 applies to edge labels with arbitrary endpoint maps. Parallel
edges, loops and isolated vertices are allowed. The connected components
are the equivalence classes of vertices joined by finite edge walks.

The graph-specific argument constructs the count used in the exchange
theorem. Adding an edge can identify at most its two endpoint classes.
If a larger edge set has the same number of components, the canonical
surjection between component sets is a bijection. Consequently the two
graphs have the same connectivity even after adding any common set of edges.
-/

namespace Chvatal.Conflict

open Finset
open scoped Classical

variable {E V : Type*}

/-- An undirected multigraph. Each label has two endpoints in an arbitrary order. -/
structure Multigraph (V E : Type*) where
  src : E → V
  dst : E → V

namespace Multigraph

variable (L : Multigraph V E)

/-- Connectivity using only the edges in A. -/
inductive Linked (A : Finset E) : V → V → Prop
  | refl (v : V) : Linked A v v
  | edge {e : E} (he : e ∈ A) : Linked A (L.src e) (L.dst e)
  | symm {u v} : Linked A u v → Linked A v u
  | trans {u v w} : Linked A u v → Linked A v w → Linked A u w

variable {L} {A B : Finset E} {u v : V}

lemma Linked.lift (h : L.Linked A u v)
    (hs : ∀ e ∈ A, L.Linked B (L.src e) (L.dst e)) : L.Linked B u v := by
  induction h with
  | refl => exact .refl _
  | edge he => exact hs _ he
  | symm _ ih => exact ih.symm
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

lemma Linked.mono (h : L.Linked A u v) (hs : A ⊆ B) : L.Linked B u v :=
  h.lift (fun _ he ↦ .edge (hs he))

lemma Linked.map_eq {W : Type*} (h : L.Linked A u v) (f : V → W)
    (hs : ∀ e ∈ A, f (L.src e) = f (L.dst e)) : f u = f v := by
  induction h with
  | refl => rfl
  | edge he => exact hs _ he
  | symm _ ih => exact ih.symm
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

variable (L)

/-- The setoid of connectedness. -/
def connected (A : Finset E) : Setoid V where
  r := L.Linked A
  iseqv := ⟨.refl, .symm, .trans⟩

abbrev Components (A : Finset E) := Quotient (L.connected A)

def comp (A : Finset E) : V → L.Components A := Quotient.mk _

lemma comp_eq : L.comp A u = L.comp A v ↔ L.Linked A u v := Quotient.eq

lemma comp_surjective (A : Finset E) : Function.Surjective (L.comp A) :=
  fun q ↦ Quotient.exists_rep q

/-- Send each component to the larger component containing it. -/
def project (h : ∀ ⦃x y⦄, L.Linked A x y → L.Linked B x y) :
    L.Components A → L.Components B :=
  Quotient.map id (fun _ _ hxy ↦ h hxy)

lemma project_surjective (h : ∀ ⦃x y⦄, L.Linked A x y → L.Linked B x y) :
    Function.Surjective (L.project h) := by
  intro q
  obtain ⟨v, rfl⟩ := L.comp_surjective _ q
  exact ⟨L.comp _ v, rfl⟩

variable [Fintype V]

/-- Number of components, with isolated vertices counted. -/
noncomputable def count (A : Finset E) : ℕ := Fintype.card (L.Components A)

lemma count_le (h : ∀ ⦃x y⦄, L.Linked A x y → L.Linked B x y) :
    L.count B ≤ L.count A :=
  Fintype.card_le_of_surjective _ (L.project_surjective h)

lemma count_mono (h : A ⊆ B) : L.count B ≤ L.count A :=
  L.count_le (fun _ _ hxy ↦ hxy.mono h)

lemma linked_of_count_eq (h : A ⊆ B) (hc : L.count A = L.count B)
    (hxy : L.Linked B u v) : L.Linked A u v := by
  have hl : ∀ ⦃x y⦄, L.Linked A x y → L.Linked B x y := fun _ _ ht ↦ ht.mono h
  have hi := ((Fintype.bijective_iff_surjective_and_card (L.project hl)).mpr
    ⟨L.project_surjective hl, hc⟩).1
  exact L.comp_eq.mp (hi (L.comp_eq.mpr hxy))

lemma count_empty : L.count ∅ = Fintype.card V := by
  have hi : Function.Injective (L.comp ∅) := by
    intro x y h
    exact (L.comp_eq.mp h).map_eq id (by simp)
  exact (Fintype.card_of_bijective ⟨hi, L.comp_surjective _⟩).symm

variable [DecidableEq E]

lemma count_span (h : A ⊆ B) (hc : L.count A = L.count B) (T : Finset E) :
    L.count (A ∪ T) = L.count (B ∪ T) := by
  refine le_antisymm (L.count_le ?_) (L.count_mono (union_subset_union_left h))
  intro x y hxy
  apply hxy.lift
  intro e he
  rcases mem_union.mp he with he | he
  · exact (L.linked_of_count_eq h hc (.edge he)).mono subset_union_left
  · exact .edge (mem_union_right _ he)

/-- Map the old source component to the old target component. The
resulting map on vertices is constant along every new walk. All other
old components therefore inject into the set of new components. -/
lemma count_one (A : Finset E) (e : E) :
    L.count A ≤ L.count (insert e A) + 1 := by
  let a := L.comp A (L.src e)
  let b := L.comp A (L.dst e)
  let merge (x : L.Components A) := if x = a then b else x
  have hm : ∀ u v, L.Linked (insert e A) u v →
      merge (L.comp A u) = merge (L.comp A v) := by
    intro u v h
    apply h.map_eq (fun z ↦ merge (L.comp A z))
    intro f hf
    rcases mem_insert.mp hf with rfl | hf
    · change merge a = merge b
      simp only [merge, ite_true, ite_self]
    · exact congrArg merge (L.comp_eq.mpr (.edge hf))
  let p := L.project (A := A) (B := insert e A)
    (fun _ _ hxy ↦ hxy.mono (subset_insert _ _))
  let g (x : L.Components A) : Option (L.Components (insert e A)) :=
    if x = a then none else some (p x)
  have hg : Function.Injective g := by
    intro x y heq
    by_cases hx : x = a
    · by_cases hy : y = a
      · exact hx.trans hy.symm
      · simp [g, hx, hy] at heq
    by_cases hy : y = a
    · simp [g, hx, hy] at heq
    have hp : p x = p y := by simpa [g, hx, hy] using heq
    obtain ⟨u, rfl⟩ := L.comp_surjective A x
    obtain ⟨v, rfl⟩ := L.comp_surjective A y
    have he := hm u v (L.comp_eq.mp hp)
    simpa [merge, hx, hy] using he
  simpa only [count, Fintype.card_option] using Fintype.card_le_of_injective g hg

noncomputable def componentCount : Count E where
  c := L.count
  mono := L.count_mono
  one := L.count_one
  span := L.count_span

/-- No edge has a walk between its endpoints after its removal. -/
def IsForest (A : Finset E) : Prop :=
  ∀ e ∈ A, ¬ L.Linked (A.erase e) (L.src e) (L.dst e)

/-- An edge whose endpoints were already connected preserves the count. -/
lemma count_insert_of_linked {e : E} (h : L.Linked A (L.src e) (L.dst e)) :
    L.count (insert e A) = L.count A := by
  refine le_antisymm (L.count_mono (subset_insert _ _)) (L.count_le ?_)
  intro x y hxy
  apply hxy.lift
  intro f hf
  rcases mem_insert.mp hf with rfl | hf
  · exact h
  · exact .edge hf

lemma isForest_iff_indep : L.IsForest A ↔ L.componentCount.Indep A := by
  constructor
  · intro ha
    induction A using Finset.induction_on with
    | empty => simp [Count.Indep]
    | @insert e A he ih =>
      have hA : L.IsForest A := by
        intro f hf h
        apply ha f (mem_insert_of_mem hf)
        exact h.mono (erase_subset_erase _ (subset_insert _ _))
      apply (ih hA).insert
      apply lt_of_le_of_ne (L.count_mono (subset_insert e A))
      intro heq
      have hbad := ha e (mem_insert_self _ _)
      rw [erase_insert he] at hbad
      exact hbad (L.linked_of_count_eq (subset_insert _ _) heq.symm
        (.edge (mem_insert_self _ _)))
  · intro hi e he hl
    have hc := L.count_insert_of_linked hl
    rw [insert_erase he] at hc
    have hbound := L.componentCount.cost ∅ (A.erase e)
    rw [empty_union, card_erase_of_mem he] at hbound
    have hpos := card_pos.mpr ⟨e, he⟩
    change L.count A + A.card = L.count ∅ at hi
    change L.count ∅ ≤ L.count (A.erase e) + (A.card - 1) at hbound
    omega

lemma forest_card (ha : L.IsForest A) : L.count A + A.card = Fintype.card V := by
  rw [← L.count_empty]
  exact L.isForest_iff_indep.mp ha

variable [Fintype E]

/-- Every component is spanned and every selected edge is a bridge. -/
structure IsSpanningForest (A : Finset E) : Prop where
  forest : L.IsForest A
  spans : ∀ ⦃u v⦄, L.Linked univ u v → L.Linked A u v

lemma spanning_iff : L.IsSpanningForest A ↔ L.IsForest A ∧ L.count A = L.count univ := by
  exact ⟨fun h ↦ ⟨h.forest, le_antisymm (L.count_le h.spans) (L.count_mono (subset_univ _))⟩,
    fun h ↦ ⟨h.1, fun _ _ hxy ↦ L.linked_of_count_eq (subset_univ _) h.2 hxy⟩⟩

/-- Lemma 2.5. For any h distinct conflicts, delete their edges and
all edges conflicting with those edges. If at most h extra components
result, there is a spanning forest with no conflicting pair of edges. -/
theorem exists_conflict_free_spanning_forest (C : Conflicts E)
    (hdel : ∀ H, C.Valid H → L.count (C.remaining H) ≤ L.count univ + H.card) :
    ∃ B, L.IsSpanningForest B ∧ C.Free B := by
  obtain ⟨B, hi, hf, heq⟩ := exists_basis (M := L.componentCount) (C := C) hdel
  exact ⟨B, L.spanning_iff.mpr ⟨L.isForest_iff_indep.mpr hi, heq⟩, hf⟩

end Multigraph

end Chvatal.Conflict
