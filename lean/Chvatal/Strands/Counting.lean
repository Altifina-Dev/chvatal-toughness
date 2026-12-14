import Chvatal.Strands.Side
import Chvatal.Access.OneLevel

/-!
# Growth of the moving positions

We count the distinct pivots for the current layer. Each acceptable
pivot gives an original strand neighbor. At most two pivots can give the
same new position. Previously visited positions are discarded.
-/

namespace Chvatal.Strands

open SimpleGraph

variable {V : Type*} [Finite V] {B : SimpleGraph V} {R L Y Z : Set V} {d : ℕ}

theorem count_next (h : Linear B) (hd : 16 ≤ d) (prev : R.ncard ≤ L.ncard)
    (pos : L.Nonempty) (many : Y.ncard = d * L.ncard) (bad : Z.ncard ≤ 1 + 3 * L.ncard)
    (W : V → Prop) (next : ∀ a ∈ Y \ Z, ∃ b, B.Adj a b ∧ W b) :
    ∃ U : Set V, U.Nonempty ∧ Disjoint (R ∪ L) U ∧ (R ∪ L).ncard ≤ U.ncard ∧
      d * L.ncard ≤ 4 * U.ncard ∧ ∀ u ∈ U, W u := by
  let A := {b | W b}
  let U := A \ (R ∪ L)
  have hs : Y \ Z ⊆ {a | ∃ b ∈ A, a ∈ B.neighborSet b} := by
    intro a ha
    obtain ⟨b, hb, hw⟩ := next a ha
    exact ⟨b, hw, hb.symm⟩
  have hc := (Set.ncard_le_ncard hs).trans
    (Access.cover A B.neighborSet le_rfl (fun b _ ↦ h b))
  have hy := Set.ncard_le_ncard_sdiff_add_ncard Y Z
  have hu : A.ncard ≤ U.ncard + (R ∪ L).ncard :=
    Set.ncard_le_ncard_sdiff_add_ncard A (R ∪ L)
  have hr := Set.ncard_union_le R L
  have hL : 0 < L.ncard := (Set.ncard_pos (Set.toFinite _)).mpr pos
  have hbig := Nat.mul_le_mul_right L.ncard hd
  refine ⟨U, (Set.ncard_pos (Set.toFinite _)).mp (by omega),
    Set.disjoint_sdiff_right, by omega, by omega, fun _ hx ↦ hx.1⟩

lemma forbid_count (H : L → SimpleGraph V) (x : V)
    (prev : R.ncard ≤ L.ncard) (one : ∀ a, (forbidden (H a) x).ncard ≤ 1) :
    (insert x (R ∪ L) ∪ {v | ∃ a : L, v ∈ forbidden (H a) x}).ncard ≤ 1 + 3 * L.ncard := by
  have hs : {v | ∃ a : L, v ∈ forbidden (H a) x}.ncard ≤ L.ncard := by
    have hc := Access.cover (Set.univ : Set L) (fun a ↦ forbidden (H a) x)
      (n := L.ncard) (by simp) (fun a _ ↦ one a)
    simpa using hc
  have := Set.ncard_insert_le x (R ∪ L)
  have := Set.ncard_union_le R L
  exact (Set.ncard_union_le _ _).trans (by omega)

end Chvatal.Strands
