import Chvatal.MakeSwitch.Growth
import Mathlib.Data.Nat.Log

/-!
# Counting edges near a vertex

Volumes count both orientations of each edge. A ball that grows by at
most a factor of two has large volume. A coloring maximizing the volume
of the crossing edges retains at least half the degree of each vertex.
-/

namespace Chvatal.MakeSwitch

open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G H : SimpleGraph V} {U W X Y Z : Set V} {v : V} {d t r : ℕ}

/-- Keep the edges with different endpoint colors. -/
def crossing (G : SimpleGraph V) (c : V → Bool) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ c x ≠ c y
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1.ne rfl⟩

/-- Keep the vertices outside Z in the ambient type, as isolated vertices. -/
def withinSet (G : SimpleGraph V) (Z : Set V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ x ∈ Z ∧ y ∈ Z
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1.ne rfl⟩

lemma withinSet_neighbors (G : SimpleGraph V) (hx : v ∈ Z) :
    (withinSet G Z).neighborSet v ∩ Z = G.neighborSet v ∩ Z := by
  ext y
  simp [withinSet, hx]

variable [Fintype V]

noncomputable def arcs (G : SimpleGraph V) (X Y : Set V) : ℕ :=
  ∑ x ∈ X.toFinset, (G.neighborSet x ∩ Y).ncard

noncomputable def volume (G : SimpleGraph V) (X : Set V) : ℕ := arcs G X X

lemma arcs_sum (G : SimpleGraph V) (X Y : Set V) :
    arcs G X Y = ∑ x ∈ X.toFinset, ∑ y ∈ Y.toFinset, if G.Adj x y then 1 else 0 := by
  refine sum_congr rfl fun x _ ↦ ?_
  have he : Y.toFinset.filter (G.Adj x) = (G.neighborSet x ∩ Y).toFinset := by
    ext; simp [and_comm]
  rw [← sum_filter, he, sum_const, smul_eq_mul, mul_one, Set.ncard_eq_toFinset_card']

lemma arcs_symm (G : SimpleGraph V) (X Y : Set V) : arcs G X Y = arcs G Y X := by
  rw [arcs_sum, arcs_sum, sum_comm]
  exact sum_congr rfl fun y _ ↦ sum_congr rfl fun x _ ↦ by simp only [adj_comm (v := x)]

lemma arcs_union (G : SimpleGraph V) (hd : Disjoint X Y) (Z : Set V) :
    arcs G (X ∪ Y) Z = arcs G X Z + arcs G Y Z := by
  unfold arcs
  rw [Set.toFinset_union, sum_union (Set.disjoint_toFinset.mpr hd)]

lemma volume_split (G : SimpleGraph V) (hu : U ⊆ Z) :
    volume G Z = volume G U + volume G (Z \ U) + 2 * arcs G U (Z \ U) := by
  have hd : Disjoint U (Z \ U) := Set.disjoint_sdiff_right
  have h (W : Set V) : arcs G Z W = arcs G U W + arcs G (Z \ U) W := by
    rw [← arcs_union G hd, Set.union_sdiff_cancel hu]
  unfold volume
  rw [h, arcs_symm G U Z, arcs_symm G (Z \ U) Z, h, h, arcs_symm G (Z \ U) U]
  omega

lemma volume_delete (G : SimpleGraph V) (hv : v ∈ Z) :
    volume G Z = volume G (Z \ {v}) + 2 * (G.neighborSet v ∩ Z).ncard := by
  have he : G.neighborSet v ∩ (Z \ {v}) = G.neighborSet v ∩ Z := by
    ext x
    by_cases h : x = v <;> simp [h]
  have h₀ : G.neighborSet v ∩ {v} = ∅ := by ext x; simp
  rw [volume_split G (Set.singleton_subset_iff.mpr hv)]
  simp [volume, arcs, h₀, he]

lemma volume_congr (ha : ∀ x ∈ Z, ∀ y ∈ Z, G.Adj x y ↔ H.Adj x y) :
    volume G Z = volume H Z := by
  rw [volume, volume, arcs_sum, arcs_sum]
  refine sum_congr rfl fun x hx ↦ sum_congr rfl fun y hy ↦ ?_
  simp only [ha x (Set.mem_toFinset.mp hx) y (Set.mem_toFinset.mp hy)]

/-- Flip one vertex of a maximum cut. Its internal neighbors and its
crossing neighbors exchange roles. -/
theorem maximum_cut (G : SimpleGraph V) (W : Set V) :
    ∃ c : V → Bool, volume G W ≤ 2 * volume (crossing G c) W := by
  obtain ⟨c, _, hmax⟩ := Finset.exists_max_image (univ : Finset (V → Bool))
    (fun c ↦ volume (crossing G c) W) univ_nonempty
  have local_bound (x) (hx : x ∈ W) :
      (G.neighborSet x ∩ W).ncard ≤ 2 * ((crossing G c).neighborSet x ∩ W).ncard := by
    let f := Function.update c x (!(c x))
    have same (y) (hy : y ≠ x) : f y = c y := Function.update_of_ne hy _ _
    have hvol : volume (crossing G f) (W \ {x}) = volume (crossing G c) (W \ {x}) :=
      volume_congr fun y hy z hz ↦ by simp [crossing, same y hy.2, same z hz.2]
    let B := (crossing G c).neighborSet x ∩ W
    let B' := (crossing G f).neighborSet x ∩ W
    have hu : B ∪ B' = G.neighborSet x ∩ W := by
      ext y
      by_cases hy : y = x
      · simp [hy, B, B']
      have hf : f x = !(c x) := Function.update_self ..
      cases hx' : c x <;> cases hy' : c y <;> simp [B, B', crossing, hf, same y hy, hx', hy']
    have hd : Disjoint B B' := by
      refine Set.disjoint_left.mpr fun y hy hz ↦ ?_
      have he := hz.1.2
      have hf : f x = !(c x) := Function.update_self ..
      rw [hf, same y hy.1.1.ne.symm] at he
      have h := hy.1.2
      cases hx' : c x <;> cases hy' : c y <;> simp [hx', hy'] at he h
    have h := hmax f (mem_univ f)
    rw [volume_delete _ hx, volume_delete (crossing G c) hx, hvol] at h
    rw [← hu, Set.ncard_union_eq hd]
    change B.ncard + B'.ncard ≤ 2 * B.ncard
    change volume _ _ + 2 * B'.ncard ≤ volume _ _ + 2 * B.ncard at h
    omega
  refine ⟨c, ?_⟩
  unfold volume arcs
  rw [mul_sum]
  exact sum_le_sum fun x hx ↦ local_bound x (Set.mem_toFinset.mp hx)

def ball (G : SimpleGraph V) (v : V) (i : ℕ) : Set V := {z | ∃ p : G.Walk v z, p.length ≤ i}

omit [Fintype V] in
lemma center_mem (G : SimpleGraph V) (v : V) (i : ℕ) : v ∈ ball G v i := ⟨Walk.nil, Nat.zero_le _⟩

lemma slow_ball (G : SimpleGraph V) (v : V) (hr : Fintype.card V < 2 ^ r) :
    ∃ i < r, (ball G v (i + 1)).ncard ≤ 2 * (ball G v i).ncard := by
  by_contra! h
  have hpow (i) (hi : i ≤ r) : 2 ^ i ≤ (ball G v i).ncard := by
    induction i with
    | zero =>
      rw [pow_zero]
      exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨_, center_mem ..⟩
    | succ i ih =>
      rw [pow_succ']
      exact (Nat.mul_le_mul_left _ (ih (by omega))).trans (h i hi).le
  have := (hpow r le_rfl).trans (Set.ncard_le_card _)
  rw [Nat.card_eq_fintype_card] at this
  omega

theorem dense_ball (v : V) (hr : Fintype.card V < 2 ^ r)
    (lo : ∀ x, t ≤ d * (G.neighborSet x).ncard) :
    ∃ (W : Set V) (c : V → Bool), W.Nonempty ∧ W ⊆ ball G v r ∧
      t * W.ncard ≤ 4 * d * volume (crossing G c) W := by
  obtain ⟨i, hi, hslow⟩ := slow_ball G v hr
  let X := ball G v i
  let W := ball G v (i + 1)
  have hs : X ⊆ W := by rintro x ⟨p, hp⟩; exact ⟨p, by omega⟩
  have hd : t * X.ncard ≤ d * arcs G X W := by
    unfold arcs
    rw [mul_sum, Set.ncard_eq_toFinset_card', mul_comm t, ← smul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro x hx
    have hn : G.neighborSet x ⊆ W := by
      obtain ⟨p, hp⟩ := show x ∈ X from Set.mem_toFinset.mp hx
      intro y hy
      change G.Adj x y at hy
      exact ⟨p.concat hy, by rw [Walk.length_concat]; omega⟩
    rw [Set.inter_eq_left.mpr hn]
    exact lo x
  have ha : arcs G X W ≤ volume G W := by
    unfold volume arcs
    exact sum_le_sum_of_subset_of_nonneg (Set.toFinset_subset_toFinset.mpr hs)
      (fun _ _ _ ↦ Nat.zero_le _)
  obtain ⟨c, hc⟩ := maximum_cut G W
  refine ⟨W, c, ⟨_, center_mem ..⟩, ?_, ?_⟩
  · rintro x ⟨p, hp⟩
    exact ⟨p, hp.trans hi⟩
  · have h₁ := Nat.mul_le_mul_left t (show W.ncard ≤ 2 * X.ncard from hslow)
    have h₂ := Nat.mul_le_mul_left d (ha.trans hc)
    nlinarith

end Chvatal.MakeSwitch
