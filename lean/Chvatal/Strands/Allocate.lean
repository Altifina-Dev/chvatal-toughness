import Chvatal.Strands.Extended
import Chvatal.Strands.Branching

/-!
# Allocating the private neighbors

Reserve slot zero at a singleton for its extension. Children in slots
one through p lie outside the enlarged strand vertex set. A tree starting
at the new end of an extension uses one additional step of the available
radius.
-/

namespace Chvatal.Strands

open SimpleGraph

variable {V : Type*} {G H K : SimpleGraph V} {A W D : Set V} {p n w : ℕ}

namespace Private

def restrict (P : Private K D W n) (le : p ≤ n) : Private K D W p where
  child := ⟨fun z ↦ P.child (z.1, Fin.castLE le z.2), by
    intro a b he
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj (P.child.injective he)
    exact Prod.ext h₁ (Fin.ext (congrArg (fun z : Fin n ↦ z.val) h₂))⟩
  target := fun z ↦ P.target (z.1, Fin.castLE le z.2)
  adj := fun z ↦ P.adj (z.1, Fin.castLE le z.2)

end Private

structure Allocation (G H K : SimpleGraph V) (A W D : Set V) (p w : ℕ) where
  slots : Private K D W (p+1)
  apart : Disjoint A W
  host : K ≤ G
  parents : ∀ r ∈ tips H A, MakeSwitch.ball K r (w+1) ⊆ D

namespace Allocation

variable (M : Allocation G H K A W D p w)

def start (s : singles H A) : D :=
  ⟨s, M.parents _ (singles_sub s.property) (MakeSwitch.center_mem ..)⟩

def extensions : Extensions G H A W where
  mate := ⟨fun s ↦ M.slots.child (M.start s, 0), by
    intro a b he
    exact Subtype.ext (congrArg (fun z : D × Fin (p+1) ↦ z.1.val) (M.slots.child.injective he))⟩
  targets := fun s ↦ M.slots.target (M.start s, 0)
  adj := fun s ↦ M.host (M.slots.adj (M.start s, 0))
  disjoint := M.apart

def children : Private K D (W \ M.extensions.used) p where
  child := ⟨fun z ↦ M.slots.child (z.1, z.2.succ), by
    intro a b he
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj (M.slots.child.injective he)
    exact Prod.ext h₁ (Fin.succ_injective _ h₂)⟩
  target := by
    intro a
    have hw := M.slots.target (a.1, a.2.succ)
    refine ⟨hw, ?_⟩
    rintro (ha | ⟨s, hs⟩)
    · exact Set.disjoint_left.mp M.apart ha hw
    · have eq : (0 : Fin (p+1)) = a.2.succ :=
        congrArg Prod.snd (M.slots.child.injective hs)
      exact Fin.succ_ne_zero _ eq.symm
  adj := fun a ↦ M.slots.adj (a.1, a.2.succ)

variable {tests : Set (Set V)} {l q : ℕ} (h : ShortCover G A tests l q H)

def branching : Branching K D (W \ M.extensions.used)
    (tips (M.extensions.graph h.support) M.extensions.used) p w where
  assignment := M.children
  separate := Set.disjoint_sdiff_right.mono_left (fun _ hx ↦ hx.1)
  parents := by
    intro r hr z hz
    rw [M.extensions.tips_eq h] at hr
    rcases hr with ht | ⟨s, rfl⟩
    · obtain ⟨a, ha⟩ := hz
      exact M.parents r ht ⟨a, by omega⟩
    · obtain ⟨a, ha⟩ := hz
      have he : K.Adj s.val (M.extensions.mate s) := M.slots.adj (M.start s, 0)
      exact M.parents _ (singles_sub s.property) ⟨Walk.cons he a, by rw [Walk.length_cons]; omega⟩

theorem trees [Finite V] : Nonempty (Trees G K
    (tips (M.extensions.graph h.support) M.extensions.used) (W \ M.extensions.used) (p^w)) :=
  (M.branching h).trees M.host

end Allocation

end Chvatal.Strands
