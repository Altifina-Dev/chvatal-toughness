import Mathlib.Basic.Finite.Sum
import Chvatal.Factor.Gadget

/-!
# Shape of a smallest obstruction in the factor gadget

At an original vertex we either delete all copies, delete all incidences,
or keep the whole group. The first two cases are disjoint.
-/

namespace Chvatal.Factor

open SimpleGraph TutteCut

variable {V : Type*} [Finite V] {G : SimpleGraph V} {f : ℕ}

instance finiteDart : Finite G.Dart :=
  Finite.of_injective _ Dart.toProd_injective

private lemma at_most_two {S : Set V} {v w : V}
    (h : ∀ x y : Live G S, G.Adj v x.val → G.Adj v y.val →
      x.val ≠ w → y.val ≠ w → (graph G S).Reachable x y) :
    (touching G S v).ncard ≤ 2 := by
  let A : Set (graph G S).ConnectedComponent :=
    {C | ∃ x ∈ C.supp, G.Adj v x.val ∧ x.val ≠ w}
  let B : Set (graph G S).ConnectedComponent := {C | ∃ x ∈ C.supp, x.val = w}
  have ha : A.Subsingleton := by
    rintro C ⟨x, hx, ex, nx⟩ D ⟨y, hy, ey, ny⟩
    exact (C.mem_supp_iff x |>.mp hx).symm.trans
      ((ConnectedComponent.sound (h x y ex ey nx ny)).trans ((D.mem_supp_iff y).mp hy))
  have hb : B.Subsingleton := by
    rintro C ⟨x, hx, ex⟩ D ⟨y, hy, ey⟩
    have e : x = y := Subtype.ext (ex.trans ey.symm)
    exact ConnectedComponent.eq_of_common_vertex hx (e.symm ▸ hy)
  have hsub : touching G S v ⊆ A ∪ B := by
    rintro C ⟨x, hx, ex⟩
    by_cases e : x.val = w
    · exact .inr ⟨x, hx, e⟩
    · exact .inl ⟨x, hx, ex, e⟩
  exact (Set.ncard_le_ncard hsub).trans ((Set.ncard_union_le _ _).trans
    (Nat.add_le_add (Set.ncard_le_one_iff_subsingleton.mpr ha) (Set.ncard_le_one_iff_subsingleton.mpr hb)))

/-- The two types of deleted groups. -/
def A (S : Set (Node G f)) : Set V := {x | ∀ i : Fin f, Sum.inl (x,i) ∈ S}
def B (S : Set (Node G f)) : Set V := {x | ∃ d : G.Dart, d.fst = x ∧ Sum.inr d ∈ S}

variable {S : Set (Node G f)}

abbrev Normal (S : Set (Node G f)) :=
  ∀ z ∈ S, 3 ≤ (touching (gadget G f) S z).ncard

lemma copy_mem (h : Normal S) (x : V) (i : Fin f) :
    Sum.inl (x, i) ∈ S ↔ x ∈ A S := by
  refine ⟨fun hx j ↦ ?_, fun ha ↦ ha i⟩
  by_contra hj
  have hb := h _ hx
  suffices (touching (gadget G f) S (.inl (x,i))).ncard ≤ 2 by omega
  apply at_most_two (w := .inl (x,i))
  intro a b ea eb _ _
  have aux : ∀ c : Live (gadget G f) S, (gadget G f).Adj (.inl (x,i)) c.val →
      (graph (gadget G f) S).Adj (live _ hj) c := by
    rintro ⟨c,hc⟩ ec
    apply adj.mpr
    cases c <;> exact ec
  exact (aux a ea).reachable.symm.trans (aux b eb).reachable

omit [Finite V] in
lemma copy_neighbor {d : G.Dart} {a : Node G f}
    (h : (gadget G f).Adj (.inr d) a) (hn : a ≠ .inr d.symm) :
    ∃ i : Fin f, a = .inl (d.fst,i) := by
  rcases a with ⟨x,i⟩|e
  · have eq : x = d.fst := h
    exact ⟨i, by rw [eq]⟩
  · exact (hn (congrArg Sum.inr (show d.symm = e from h).symm)).elim

lemma dart_mem (h : Normal S) (d : G.Dart) :
    Sum.inr d ∈ S ↔ d.fst ∈ B S := by
  refine ⟨fun hd ↦ ⟨d,rfl,hd⟩, ?_⟩
  rintro ⟨e, he, hs⟩
  by_contra hd
  have hb := h _ hs
  suffices (touching (gadget G f) S (.inr e)).ncard ≤ 2 by omega
  apply at_most_two (w := .inr e.symm)
  intro x y ex ey nx ny
  have aux : ∀ a : Live (gadget G f) S, (gadget G f).Adj (.inr e) a.val →
      a.val ≠ .inr e.symm → (graph (gadget G f) S).Adj (live _ hd) a := by
    intro a ea na
    obtain ⟨i, hi⟩ := copy_neighbor ea na
    apply adj.mpr
    rw [hi]
    exact he
  exact (aux x ex nx).reachable.symm.trans (aux y ey ny).reachable

lemma disjoint_AB (h : Normal S) : Disjoint (A S) (B S) := by
  apply Set.disjoint_left.mpr
  rintro x ha ⟨d, rfl, hd⟩
  have hb := h _ hd
  suffices (touching (gadget G f) S (.inr d)).ncard ≤ 2 by omega
  apply at_most_two (w := .inr d.symm)
  intro x _ ex _ nx _
  obtain ⟨i, hi⟩ := copy_neighbor ex nx
  exact (x.property.2 (hi.symm ▸ ha i)).elim

end Chvatal.Factor
