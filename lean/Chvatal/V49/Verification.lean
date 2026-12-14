import Chvatal.V49.Main
import Chvatal.V49.Range
import Chvatal.Examples

open SimpleGraph Chvatal.V49
universe u

/-! An independent check using walk reachability on the survivor subtype.
The statements spell out both endpoints, the vertex list and its length. -/

namespace Chvatal.V49.Test

def cuts {V : Type u} (G : SimpleGraph V) (t : ℕ) :=
  ∀ S : Set V, let C := Quot (fun a b : {x : V // x ∉ S} =>
    Nonempty ((G.induce {x | x ∉ S}).Walk a b))
    Nat.card C ≥ 2 → Nat.card S ≥ t * Nat.card C

def paths {V : Type u} (G : SimpleGraph V) :=
  ∀ a b : V, a ≠ b → ∃ w : G.Walk a b, w.support.Nodup ∧ (∀ v, v ∈ w.support) ∧
    w.length + 1 = Nat.card V

theorem verify {V : Type u} [Finite V] [DecidableEq V] (G : SimpleGraph V)
    (h : HamiltonConnected G) : paths G := by
  let := Fintype.ofFinite V
  intro a b hab
  obtain ⟨p,hp⟩ := h a b hab
  refine ⟨p, hp.isPath.support_nodup, hp.mem_support, ?_⟩
  rw [Nat.card_eq_fintype_card]
  rw [← Walk.length_support, hp.length_support]

theorem qualitative : 0 < threshold ∧ ∀ (V : Type u) [Finite V] (G : SimpleGraph V),
    Nat.card V ≥ 3 → cuts G threshold → paths G := by
  classical
  refine ⟨threshold_pos, ?_⟩
  intro V _ G hn ht
  let := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card] at hn
  exact verify G (connected G hn ht)

theorem quantitative : ∀ (V : Type u) [Finite V] (G : SimpleGraph V),
    3 ≤ Nat.card V → Nat.card V < 2 * 10^52 * (10^52+1) →
    cuts G (10^52) → paths G := by
  classical
  intro V _ G hn ho ht
  let := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card] at hn
  exact verify G (numerical_of_order hn ht ho)

theorem nonempty (m : ℕ) : ∃ n : ℕ, m ≤ n ∧ 3 ≤ n ∧ ∃ G : SimpleGraph (Fin n),
    G ≠ ⊤ ∧ cuts G threshold ∧ paths G := by
  obtain ⟨n,hm,hn,G,hg,ht⟩ := Chvatal.exists_noncomplete_tough threshold m
  exact ⟨n,hm,hn,G,hg,ht,qualitative.2 _ G (by simpa) ht⟩

end Chvatal.V49.Test
