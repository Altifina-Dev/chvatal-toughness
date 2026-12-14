import Chvatal.MakeSwitch.Rim

/-!
# An access to the even cycle and the order of the resulting switch

The joins can initially be walks. Removing repeated vertices only decreases
their lengths and preserves all required disjointness. For a cycle of length
2m + 4, every join of length at most B adds at most B + 1 vertices to
the four final terminals. The access adds at most its length.
-/

namespace Chvatal.MakeSwitch

open SimpleGraph

variable {V : Type*} [Finite V] {G : SimpleGraph V} {a v : V}
  {m B : ℕ} {C : G.Walk a a} {A : G.Walk v a}

/-- Attach a path meeting the chosen switch just at its terminal. -/
theorem attach (W : CycleSwitch G) (ha : W.a = a) (hp : A.IsPath)
    (meet : ∀ x, x ∈ A.support → x ∈ W.vertices → x = a) :
    ∃ S : AccessedSwitch G v, S.switch = W ∧ S.access.support = A.support ∧
      S.vertices.ncard ≤ W.vertices.ncard + A.length := by
  let S : AccessedSwitch G v := {
    switch := W
    access := A.copy rfl ha.symm
    simple := by simpa using hp
    meets := by
      intro x hx he
      rw [Walk.support_copy] at hx
      exact (meet x hx he).trans ha.symm
  }
  refine ⟨S, rfl, A.support_copy rfl ha.symm, ?_⟩
  have haW : a ∈ W.vertices := ha ▸ (W.spans false _).mpr (.inl (W.left false).start_mem_support)
  let Y := {x | x ∈ A.support}
  have hn : (W.vertices ∩ Y).Nonempty := ⟨a, haW, A.end_mem_support⟩
  have hpos := (Set.ncard_pos (Set.toFinite _)).mpr hn
  have hcard := Set.ncard_union_add_ncard_inter W.vertices Y
  have hY : Y.ncard ≤ A.length + 1 := ncard_support_le _
  have hs : S.vertices = W.vertices ∪ Y := by simp [S, AccessedSwitch.vertices, Y]
  rw [hs]
  omega

/-- Construct the switch with its specified access and actual order bound. -/
theorem Joins.make_accessed (P : Joins C m) (R : Rim C m) (hp : A.IsPath)
    (hC : ∀ x, x ∈ A.support → x ∈ C.support → x = a)
    (hP : ∀ i x, x ∈ (P.walk i).support → x ∉ A.support)
    (hl : ∀ i, (P.walk i).length ≤ B) :
    ∃ S : AccessedSwitch G v, S.switch.a = a ∧ S.access.support = A.support ∧
      S.vertices.ncard ≤ A.length + 4 + m * (B + 1) := by
  obtain ⟨W, ha, he⟩ := P.make R
  have hm (x) (hx : x ∈ A.support) (hw : x ∈ W.vertices) : x = a := by
    rw [he] at hw
    rcases hw with rfl | rfl | rfl | ha' | ⟨i, _, hi⟩
    · exact hC _ hx R.opposite_mem
    · exact hC _ hx (R.point_mem le_rfl _)
    · exact hC _ hx (R.point_mem le_rfl _)
    · exact ha'
    · exact (hP i _ hi hx).elim
  obtain ⟨S, hs, hs', hcard⟩ := attach W ha hp hm
  refine ⟨S, hs ▸ ha, hs', ?_⟩
  have hW : W.vertices.ncard ≤ 4 + m * (B + 1) := by
    rw [he]
    refine (Set.ncard_insert_le _ _).trans ?_
    have h := Set.ncard_insert_le (point C m false) (insert (point C m true) (P.past m))
    have h' := Set.ncard_insert_le (point C m true) (P.past m)
    have h'' := P.past_bound hl le_rfl
    omega
  omega

/-- Extended walks joining distinct pairs can be simplified independently. -/
theorem of_joining_walks (R : Rim C m) (hp : A.IsPath)
    (hC : ∀ x, x ∈ A.support → x ∈ C.support → x = a)
    (P : ∀ i : Fin m, G.Walk (point C i.val false) (point C i.val true))
    (hd : ∀ i j x, x ∈ (P i).support → x ∈ (P j).support → i = j)
    (hoff : ∀ i x, x ∈ (P i).support → x ∈ C.support → ∃ t, x = point C i.val t)
    (hP : ∀ i x, x ∈ (P i).support → x ∉ A.support)
    (hl : ∀ i, (P i).length ≤ B) :
    ∃ S : AccessedSwitch G v, S.switch.a = a ∧ S.access.support = A.support ∧
      S.vertices.ncard ≤ A.length + 4 + m * (B + 1) := by
  classical
  let Q : Joins C m := {
    walk := fun i ↦ (P i).bypass
    simple := fun i ↦ (P i).bypass_isPath
    disjoint := fun i j x hx hy ↦ hd i j x
      ((P i).support_bypass_subset_support hx) ((P j).support_bypass_subset_support hy)
    off := fun i x hx ↦ hoff i x ((P i).support_bypass_subset_support hx)
  }
  exact Q.make_accessed R hp hC
    (fun i x hx ↦ hP i x ((P i).support_bypass_subset_support hx))
    (fun i ↦ (P i).length_bypass_le_length.trans (hl i))

/-- The shortest possible even cycle needs no additional paths. -/
theorem of_four_cycle (hc : C.IsCycle) (hl : C.length = 4) (hp : A.IsPath)
    (hC : ∀ x, x ∈ A.support → x ∈ C.support → x = a) :
    ∃ S : AccessedSwitch G v, S.switch.a = a ∧ S.access.support = A.support ∧
      S.vertices.ncard ≤ A.length + 4 := by
  have R : Rim C 0 := ⟨hc, hl⟩
  simpa using of_joining_walks (B := 0) R hp hC (fun i ↦ i.elim0)
    (fun i ↦ i.elim0) (fun i ↦ i.elim0) (fun i ↦ i.elim0) (fun i ↦ i.elim0)

end Chvatal.MakeSwitch
