import Chvatal.Covers.Safe
import Chvatal.Covers.Edit

/-!
# Putting two separated changes together

In a small test set, collect all the vertices reachable from the first
change using original edges of the test set. This collection avoids the
second change and is closed under the combined graph. On each side the
edges are therefore those of a single admissible cover.
-/

namespace Chvatal.Covers

open SimpleGraph
open scoped Classical

variable {V : Type*} {G H K D : SimpleGraph V} {x y : V} {U X Y : Set V} {a : ℕ}

lemma reach_side (h : G.Reachable x y) (hx : x ∈ U)
    (hs : ∀ v ∈ U, ∀ w, G.Adj v w → w ∈ U ∧ H.Adj v w) :
    y ∈ U ∧ H.Reachable x y := by
  rw [reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact ⟨hx,.rfl⟩
  | tail _ e ih =>
    obtain ⟨hw,h'⟩ := hs _ ih.1 _ e
    exact ⟨hw,ih.2.trans h'.reachable⟩

lemma bridge_side (hh : H.IsAcyclic) (hx : x ∈ U) (e : G.Adj x y)
    (hs : ∀ v ∈ U, ∀ w, G.Adj v w → w ∈ U ∧ H.Adj v w) : G.IsBridge s(x,y) := by
  have hb := isAcyclic_iff_forall_adj_isBridge.mp hh (hs _ hx _ e).2
  rw [isBridge_iff] at hb ⊢
  intro hr
  apply hb
  refine (reach_side hr hx (H := H.deleteEdges {s(x,y)}) ?_).2
  intro v hv w he
  obtain ⟨he,hn⟩ := deleteEdges_adj.mp he
  obtain ⟨hw,he'⟩ := hs _ hv _ he
  exact ⟨hw,deleteEdges_adj.mpr ⟨he',hn⟩⟩

lemma separated_union (h₁ : H.IsAcyclic) (h₂ : K.IsAcyclic)
    (h : ∀ v ∈ U, ∀ w, G.Adj v w → w ∈ U ∧ H.Adj v w)
    (h' : ∀ v ∉ U, ∀ w, G.Adj v w → K.Adj v w) : G.IsAcyclic := by
  apply isAcyclic_iff_forall_adj_isBridge.mpr
  intro v w e
  by_cases hv : v ∈ U
  · exact bridge_side h₁ hv e h
  · apply bridge_side h₂ (U := Uᶜ) hv e
    intro x hx y exy
    exact ⟨fun hy ↦ hx (h y hy x exy.symm).1,h' _ hx _ exy⟩

variable [Finite V]

theorem Safe.merge (h₁ : Safe H a) (h₂ : Safe K a) (hap : Apart G a X Y)
    (hx : Edit G H X) (he : Edit H D Y) (he' : Edit K D X) : Safe D a := by
  intro U hu
  let T := {v | ∃ x ∈ X, (inside G U).Reachable x v}
  have ht : X ⊆ T := fun x hx ↦ ⟨x,hx,.rfl⟩
  have hn : Disjoint T Y := by
    refine Set.disjoint_left.mpr ?_
    rintro y ⟨x,hx,hr⟩ hy
    exact hap _ hx _ hy (near_inside hr hu)
  apply separated_union (U := T) (h₁ U hu) (h₂ U hu)
  · intro v hv w e
    have hh := (he.adj (Set.disjoint_left.mp hn hv)).mpr (show D.Adj v w from e.1)
    refine ⟨?_,hh,e.2⟩
    by_cases hw : w ∈ X
    · exact ht hw
    obtain ⟨x,hx',hr⟩ := hv
    have h' : (inside G U).Adj v w := ⟨((hx.adj hw).mpr hh.symm).symm,e.2⟩
    exact ⟨x,hx',hr.trans h'.reachable⟩
  · intro v hv w e
    exact ⟨(he'.adj (fun hh ↦ hv (ht hh))).mpr e.1,e.2⟩

end Chvatal.Covers
