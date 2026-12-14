import Chvatal.LocalHall.Branches
import Chvatal.LocalHall.Separate
import Mathlib.Data.List.OfFn

/-!
# Leaf positions in the trees of pivot choices

The index sequences are independent of the choices between two sides.
A position at positive depth belongs to the target set. It determines
the name and both sequences.
-/

noncomputable section

namespace Chvatal.LocalHall.Branches

open Cells Finset SimpleGraph
open scoped Classical

variable {V N : Type*} {F : SimpleGraph V} {B C Y : Set V} {β : ℝ} {f p R : ℕ}
    {T : Triples F B C β f} {K : Access V} {x : N → V} (A : Branches T K Y x p R)

abbrev Seq (p R : ℕ) := Fin R → Fin p

def word (j : Seq p R) (b : Seq 2 R) : Word p := List.ofFn (fun i => (j i,b i))

theorem word_length (j : Seq p R) (b : Seq 2 R) : (word j b).length = R := List.length_ofFn

theorem word_not_nil (hR : 0 < R) (j : Seq p R) (b : Seq 2 R) : word j b ≠ [] :=
  List.ne_nil_of_length_pos (by rwa [word_length])

theorem last_in (hR : 0 < R) (n : N) (j : Seq p R) (b : Seq 2 R) :
    A.place n (word j b) ∈ C := by
  have hh := word_length j b
  cases he : word j b with
  | nil => exact (word_not_nil hR j b he).elim
  | cons i l =>
    rw [he, List.length_cons] at hh
    rw [A.child n l (by omega)]
    exact (T.side _).property

def site (hR : 0 < R) : (N × Seq p R) × Seq 2 R ↪ C where
  toFun z := ⟨A.place z.1.1 (word z.1.2 z.2), A.last_in hR _ _ _⟩
  inj' := by
    rintro ⟨⟨n,j⟩,b⟩ ⟨⟨m,k⟩,c⟩ he
    have hh : A.place n (word j b) = A.place m (word k c) := congrArg Subtype.val he
    have hr : role A.tag n (word j b) = role A.tag m (word k c) := by
      simp only [role, ite_eq_right (word_not_nil hR _ _)]
    obtain ⟨hm, heq⟩ := A.unique_node (word_length j b).le (word_length k c).le hh hr
    have h := List.ofFn_injective heq
    have hj : j = k := funext (fun i => (Prod.mk.inj (congrFun h i)).1)
    have hb : b = c := funext (fun i => (Prod.mk.inj (congrFun h i)).2)
    exact Prod.ext (Prod.ext hm hj) hb

theorem choose [Fintype N] [Finite V] {d : ℕ} (hp : 0 < p) (hR : 0 < R)
    (rel : C → C → Prop) (hs : ∀ u v, rel u v → rel v u)
    (hc : ∀ v, {w | rel v w}.ncard ≤ d) (hd : 32 * (2 ^ R * d) ≤ p ^ R) :
    ∃ j : N → Seq p R, ∀ n m, n ≠ m → ∀ b c,
      ¬ rel (A.site hR ((n,j n),b)) (A.site hR ((m,j m),c)) := by
  let _ : Nonempty (Fin p) := ⟨⟨0,hp⟩⟩
  apply separate_sequences _ rel hs hc
  simpa only [Seq, Fintype.card_fun, Fintype.card_fin] using hd

end Chvatal.LocalHall.Branches
