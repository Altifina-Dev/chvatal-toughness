import Chvatal.Covers.Radius

/-!
# Excluding short cycles

The graph inside a set keeps the ambient vertex type. This lets us
compare it with another cover after deleting or adding a single edge.
-/

namespace Chvatal.Covers

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} {G H : SimpleGraph V} {x y : V} {U : Set V} {a : ℕ}

def inside (G : SimpleGraph V) (U : Set V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ x ∈ U ∧ y ∈ U
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1.ne rfl⟩

lemma inside_le (G : SimpleGraph V) (U : Set V) : inside G U ≤ G := fun _ _ h ↦ h.1

def Safe (G : SimpleGraph V) (a : ℕ) :=
  ∀ U : Set V, U.ncard ≤ a → (inside G U).IsAcyclic

lemma safe_of_acyclic (h : G.IsAcyclic) (a : ℕ) : Safe G a :=
  fun U _ ↦ h.anti (inside_le G U)

lemma Safe.anti (h : Safe G a) (hh : H ≤ G) : Safe H a :=
  fun U hu ↦ (h U hu).anti (show inside H U ≤ inside G U from fun _ _ he ↦ ⟨hh he.1,he.2⟩)

lemma inside_support (p : (inside G U).Walk x y) (hx : x ∈ U) :
    ∀ v ∈ p.support, v ∈ U := by
  induction p with
  | nil => simpa
  | cons e p ih =>
    intro v hv
    rcases List.mem_cons.mp hv with rfl|hv
    · exact hx
    · exact ih e.2.2 _ hv

variable [Finite V]

lemma near_inside (h : (inside G U).Reachable x y) (hu : U.ncard ≤ a) : Near G a x y := by
  classical
  by_cases hn : x = y
  · subst y
    exact .refl _ _ _
  obtain ⟨p,hp⟩ := h.exists_isPath
  have hx : x ∈ U := by
    cases p with
    | nil => exact (hn rfl).elim
    | cons e p => exact e.2.1
  have hh : p.support.toFinset ⊆ U.toFinite.toFinset :=
    fun v hv ↦ (U.toFinite.mem_toFinset).mpr (inside_support p hx v (List.mem_toFinset.mp hv))
  have hc := card_le_card hh
  rw [List.toFinset_card_of_nodup hp.support_nodup,Walk.length_support,
    ← Set.ncard_coe_finset,Set.Finite.coe_toFinset] at hc
  refine ⟨h.mono (inside_le _ _),?_⟩
  have hd := dist_le (p.mapLe (inside_le G U))
  rw [Walk.length_mapLe] at hd
  omega

lemma Safe.join (h : Safe G a) (hn : ¬ Near G a x y) :
    Safe (G ⊔ edge x y) a := by
  intro U hu
  have hh : ¬(inside G U).Reachable x y := fun hr ↦ hn (near_inside hr hu)
  apply ((h U hu).sup_edge_of_not_reachable hh).anti
  intro v w he
  rcases he.1 with h₁|h₂
  · exact Or.inl ⟨h₁,he.2⟩
  · exact Or.inr h₂

end Chvatal.Covers
