import Chvatal.V49.Longest.Boundary
import Chvatal.V49.Path.Consequences
import Chvatal.V49.Statement

/-!
# An unconditional range for the numerical threshold

A longest path with given endpoints either spans the graph or yields
an independent set of at least twice the toughness. Deleting the
complement of this set bounds its size in terms of the order.
-/

namespace Chvatal.V49

open SimpleGraph

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {t : ℕ}

theorem obstruction (ht : 0 < t) (h : Tough G t) (hn : ¬ HamiltonConnected G) :
    ∃ I : Set V, G.IsIndepSet I ∧ 2 * t ≤ I.ncard := by
  by_contra neg
  apply hn
  intro x y he
  let : Nonempty V := ⟨x⟩
  obtain ⟨p,hp⟩ := Longest.maximal ((h.connected ht).preconnected x y)
  refine ⟨p,hp.path.isHamiltonian_of_mem ?_⟩
  intro z
  by_contra hz
  exact neg (hp.independent he h ⟨z,hz⟩)

theorem of_independent_sets (ht : 0 < t) (h : Tough G t)
    (hi : ∀ I : Set V, G.IsIndepSet I → I.ncard < 2 * t) : HamiltonConnected G := by
  by_contra hn
  obtain ⟨I,hI,hsize⟩ := obstruction ht h hn
  exact (hi I hI).not_ge hsize

theorem of_order (ht : 0 < t) (h : Tough G t) (hn : 3 ≤ Fintype.card V)
    (ho : Nat.card V < 2 * t * (t + 1)) : HamiltonConnected G := by
  by_cases hc : G = ⊤
  · subst G
    exact hamiltonConnected_top hn
  apply of_independent_sets ht h
  intro I hI
  have hsub : neighbors G I ⊆ Iᶜ := by
    rintro v ⟨w,hw,he⟩ hv
    exact hI hw hv he.ne he
  have hb := (host_of_tough ht h hc).expansion I hI
  have hs : t * I.ncard ≤ Iᶜ.ncard := hb.trans (Set.ncard_le_ncard hsub)
  by_contra! hi
  refine ho.not_ge ((Nat.mul_le_mul_right (t+1) hi).trans ?_)
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm I.ncard t]
  exact (Nat.add_le_add_right hs _).trans_eq (Set.ncard_compl_add_ncard I)

/-- The first range of orders at the exact threshold of v49. -/
theorem numerical_of_order (hn : 3 ≤ Fintype.card V) (ht : Tough G (10^52))
    (ho : Nat.card V < 2 * 10^52 * (10^52 + 1)) : HamiltonConnected G :=
  of_order (by positivity) ht hn ho

/-- It is enough to treat noncomplete hosts containing a large independent set.
The numerical threshold is unchanged in both directions. -/
theorem numerical_iff :
    Theorem_1_2.{u} ↔
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
        Host G (10^52) → 2 * 10^52 * (10^52 + 1) ≤ Nat.card V →
        (∃ I : Set V, G.IsIndepSet I ∧ 2 * 10^52 ≤ I.ncard) → HamiltonConnected G := by
  constructor
  · intro h V _ _ G ht ho _
    refine h G ?_ ht.tough
    rw [← Nat.card_eq_fintype_card]
    exact le_trans (by norm_num) ho
  · intro h V _ _ G hn ht
    by_cases hc : G = ⊤
    · subst G
      exact hamiltonConnected_top hn
    by_cases ho : Nat.card V < 2 * 10^52 * (10^52 + 1)
    · exact numerical_of_order hn ht ho
    by_contra neg
    exact neg (h G (host_of_tough (by positivity) ht hc) (le_of_not_gt ho)
      (obstruction (by positivity) ht neg))

end Chvatal.V49
