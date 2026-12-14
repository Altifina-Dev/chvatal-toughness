import Chvatal.Factor.Shape

/-!
# Counting odd components of the matching gadget

The incidences lost on the edges from B to A occur in both counts and
cancel. This leaves only copies and the sum of degrees in G − A.
-/

namespace Chvatal.Factor

open SimpleGraph TutteCut

variable {V : Type*} {G : SimpleGraph V} {f : ℕ} {S : Set (Node G f)}

def lost (S : Set (Node G f)) : Set G.Dart :=
  {d | d.fst ∈ B S ∧ d.snd ∈ A S}

def cost (G : SimpleGraph V) (X Y : Set V) : Set G.Dart :=
  {d | d.fst ∈ Y ∧ d.snd ∉ X}

def copies (G : SimpleGraph V) (f : ℕ) (X : Set V) : Set (Node G f) :=
  Sum.inl '' (X ×ˢ (Set.univ : Set (Fin f)))

def singles (S : Set (Node G f)) : Set (Node G f) :=
  copies G f (B S) ∪ (fun d : G.Dart ↦ Sum.inr d.symm) '' lost S

lemma card_copies (G : SimpleGraph V) (f : ℕ) (X : Set V) :
    (copies G f X).ncard = f * X.ncard := by
  rw [copies, Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_prod, Set.ncard_univ, Nat.card_fin, Nat.mul_comm]

variable [Finite V]

lemma count_singles (S : Set (Node G f)) :
    (singles S).ncard ≤ f * (B S).ncard + (lost S).ncard := by
  refine (Set.ncard_union_le _ _).trans (Nat.add_le_add ?_ Set.ncard_image_le)
  exact (card_copies G f (B S)).le

lemma count_removed (h : Normal S) :
    S.ncard = f * (A S).ncard + ((lost S).ncard + (cost G (A S) (B S)).ncard) := by
  have he : S = copies G f (A S) ∪ Sum.inr '' (lost S ∪ cost G (A S) (B S)) := by
    ext z
    rcases z with ⟨x, i⟩|d
    · simp [copies, copy_mem h]
    · simp [copies, dart_mem h, lost, cost]
      tauto
  have hd : Disjoint (lost S) (cost G (A S) (B S)) :=
    Set.disjoint_left.mpr fun _ hl hc ↦ hc.2 hl.2
  calc
    _ = (copies G f (A S) ∪ Sum.inr '' (lost S ∪ cost G (A S) (B S))).ncard :=
      congrArg Set.ncard he
    _ = _ := by
      rw [Set.ncard_union_eq (by exact Set.disjoint_image_inl_image_inr),
        card_copies, Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_union_eq hd]

end Chvatal.Factor
