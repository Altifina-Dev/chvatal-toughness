import Chvatal.Modules
import Chvatal.LocalHall.Complete
import Chvatal.Strands.Together

/-!
# Sequential completion of the path cover

The vertex set of a block consists of the remaining vertices in all
cores of one module. Its embedding identifies it with a subset of the
host. Demanding the local graph only after the prescription has been
specified lets the algorithm use paths left by earlier blocks.
-/

namespace Chvatal.Assembly

open SimpleGraph

universe u

def BlockCover {V W : Type u} (G : SimpleGraph V) (e : W ↪ V)
    (A B C : Set W) (rel : C → C → Prop) : Prop :=
  ∀ (P : SimpleGraph W) (d : W → ℕ), LocalHall.Prescription P d A B C →
    ∃ H, LocalHall.Spaced (G.comap e ⊔ P) P d C rel H

def Sequential : Prop :=
  ∀ {V I : Type u} [Fintype V] [Fintype I] {G : SimpleGraph V}
    {R : Set V} {Q : Set (SwitchPath G)} {W : I → Type u} [∀ i, Fintype (W i)]
    (e : ∀ i, W i ↪ V) (A B C : ∀ i, Set (W i)) (rel : ∀ i, C i → C i → Prop),
    Pairwise (fun i j ↦ Disjoint (Set.range (e i)) (Set.range (e j))) →
    (∀ i, Set.range (e i) ⊆ R) →
    Modules.Cover G (R \ (⋃ i, Set.range (e i))) (Access.pairedEnds Q) Q →
    Access.pairedEnds Q ⊆ ⋃ i, Set.range (e i) →
    (∀ i, Disjoint (Access.pairedEnds Q) (e i '' (A i ∪ B i ∪ C i))) →
    (∀ i, Even ((Access.pairedEnds Q ∩ Set.range (e i)).ncard)) →
    (∀ i, BlockCover G (e i) (A i) (B i) (C i) (rel i)) →
      ∃ (H : SimpleGraph V) (T : ∀ i, Set (C i)), Strands.Original G R H ∧
        Strands.tips H R = ⋃ i, e i '' (Subtype.val '' T i) ∧
        ∀ i, Even (T i).ncard ∧ (T i).Pairwise fun x y ↦ ¬ rel i x y

end Chvatal.Assembly
