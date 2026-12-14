import Chvatal.Access.Conflicts
import Chvatal.Access.Rooted

/-!
# Disjoint switches and attachments from rooted trees

This form of the supply lemma uses integer degree ratios and a finite
inequality at each level. It applies to any number of reserved trees.
The switches and accesses are concrete walks in the host, as are
the paths through the chosen leaves.
-/

namespace Chvatal.Access

open SimpleGraph Levels MakeSwitch
open scoped Classical

variable {V I J K : Type*} [Fintype V] [Fintype I] [Fintype J]
    {G F : SimpleGraph V} {rank : V → ℕ} {S T E : Set V}
    {d k l f : ℕ} {H : ℕ → ℕ} {lev : I → ℕ} {r : ℕ → ℝ}

theorem supply (W : I → Rooted G) (D : Reserved G E J)
    (P : Patches G S rank K d f H) (L : Lists G rank l S T P.starts d f)
    (hd : 0 < d) (ht : threshold (4*d) ≤ f)
    (st : Disjoint S T) (se : Disjoint S E)
    (sub : F ≤ G) (degree : ∀ v, (F.neighborSet v).ncard ≤ f)
    (many : ∀ j, ∀ x ∈ S, f ≤ ((F.neighborSet x ∩ D.targets j).ncard - 2) * k)
    (avoid : ∀ b, Disjoint (W b).tree.verts (S ∪ T))
    (disj : Pairwise fun i j ↦ Disjoint (W i).tree.verts (W j).tree.verts)
    (level : ∀ b, ∀ x ∈ (W b).leaves, rank x = lev b)
    (levels : ∀ b, lev b < l) (size : ∀ b, options r (lev b) ≤ (W b).leaves.ncard)
    (mono : Monotone H) (large : ∀ i < l, 2 ≤ r i)
    (growth : ∀ i, i+1 < l → (r i)^1000 ≤ r (i+1))
    (limit : ∀ i < l, conflictBound d k (Fintype.card J) H i ≤ conflicts r i) :
    Nonempty (Supply W S T D F) := by
  have hf := (threshold_pos (show 0 < 4*d by positivity)).trans_le ht
  obtain ⟨M⟩ := P.prepare hd ht
  obtain ⟨p⟩ := L.parents hf
  obtain ⟨B⟩ := ExitLists.prepare F S D.targets hf degree many
  let A := {x | x ∉ S ∧ rank x < l}
  let Y (b : I) := {x : A | x.val ∈ (W b).leaves}
  have ha (b) : (W b).leaves ⊆ A := by
    intro x hx
    exact ⟨fun h ↦ Set.disjoint_left.mp (avoid b) hx.1 (.inl h),
      (level b x hx).trans_lt (levels b)⟩
  have hy (b) : options r (lev b) ≤ (Y b).ncard := by
    have hu : Subtype.val '' Y b = (W b).leaves := by
      ext z
      exact ⟨by rintro ⟨x, h, rfl⟩; exact h, fun h ↦ ⟨⟨z, ha b h⟩, h, rfl⟩⟩
    rw [← Set.ncard_image_of_injective (Y b) Subtype.val_injective, hu]
    exact size b
  have hs : Pairwise fun b c ↦ Disjoint (Y b) (Y c) :=
    fun b c h ↦ Set.disjoint_left.mpr fun _ hb hc ↦ Set.disjoint_left.mp (disj h) hb.1 hc.1
  let R (x : A) := Classical.choice (Route.exists_route M p mono st x x.property.1 x.property.2)
  obtain ⟨q, hq, hdis, hmatch⟩ := choose_routes (D := Y) R B mono Subtype.val_injective
    (fun b x h ↦ level b _ h) hs levels large growth hy limit
  have leaf (b) : (q b).val ∈ (W b).leaves := hq b
  choose branch simple using fun b ↦ (W b).isTree.connected.exists_isPath (W b).root
    ⟨(q b).val, (leaf b).1⟩
  let C (b) : RootedChoice (W b) S T :=
    ⟨(q b).val, leaf b, (R (q b)).item, (R (q b)).inside, (R (q b)).rest,
      branch b, simple b, avoid b⟩
  have he : exits C ⊆ S := by
    rintro z ⟨b, hb⟩
    exact (C b).inside_first ((C b).item.switch.exits_subset hb)
  choose t inj edge using hmatch
  let A' (j) : Attachment (D.tree j) (exits C) (D.targets j) :=
    ⟨t j, inj j, fun x ↦ sub (edge j x).1, fun x ↦ (edge j x).2,
      D.allowed j, se.symm.mono (D.contained j) he⟩
  refine ⟨⟨C, fun b c h ↦ ?_, A', fun j x ↦ (edge j x).1⟩⟩
  exact (C b).separate (C c) (disj h) (hdis h)

end Chvatal.Access
