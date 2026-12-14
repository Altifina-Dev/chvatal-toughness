import Chvatal.Main
import Chvatal.Examples

/-!
# Two checks of the statement

First count the equivalence classes of remaining vertices under
reachability by walks. For the conclusion require a closed nonempty
walk with distinct edges. Omitting its first vertex, its list of
vertices must contain every vertex exactly once.

Next test the very threshold used in that statement on noncomplete
graphs of arbitrarily large order.
-/

namespace Chvatal

universe u

theorem explicit_cycle :
    ∃ t : Nat, t > 0 ∧
      ∀ (V : Type u) [Finite V] (G : SimpleGraph V), Nat.card V ≥ 3 →
        (∀ S : Set V,
          let γ := Quot (fun x y : {x : V // x ∉ S} =>
            Nonempty ((G.induce {x | x ∉ S}).Walk x y))
          Nat.card γ ≥ 2 → Nat.card S ≥ t * Nat.card γ) →
        ∃ v, ∃ p : G.Walk v v, p ≠ SimpleGraph.Walk.nil ∧
          p.edges.Nodup ∧ p.support.tail.Nodup ∧ p.length = Nat.card V ∧
          ∀ x : V, x ∈ p.support.tail := by
  classical
  refine ⟨threshold, threshold_pos, ?_⟩
  intro V hV G hn hc
  let := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card] at hn ⊢
  obtain ⟨v,p,hp⟩ := isHamiltonian G hn hc (by omega)
  refine ⟨v,p,hp.ne_nil,hp.edges_nodup,hp.support_nodup,hp.length_eq,?_⟩
  rw [← SimpleGraph.Walk.support_tail_of_not_nil _ hp.not_nil]
  exact hp.isHamiltonian_tail.mem_support

theorem nonvacuous (m : Nat) :
    ∃ n : Nat, m ≤ n ∧ 3 ≤ n ∧ ∃ G : SimpleGraph (Fin n),
      G ≠ ⊤ ∧ Tough G threshold ∧ G.IsHamiltonian := by
  obtain ⟨n,hm,hn,G,hg,ht⟩ := exists_noncomplete_tough threshold m
  exact ⟨n,hm,hn,G,hg,ht,isHamiltonian G (by simpa) ht⟩

end Chvatal
