import Chvatal.LocalHall.Opening
import Chvatal.Covers.Bands

/-!
# Breaking the cover near sampled vertices

Select vertices that meet every large Covers.ball of a fixed radius. At
each selected vertex discard every incident edge outside the
matching. Each vertex of a large component is now near a tip in its
own remaining component. There are at most two such tips, so the
remaining component is too small to contain a cycle.
-/

noncomputable section

namespace Chvatal.LocalHall

open SimpleGraph Finset Covers Strands
open scoped Classical

variable {V : Type*} {G H P : SimpleGraph V} {x y : V} {r a : ℕ}

def broken (G P : SimpleGraph V) (S : Finset V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ (P.Adj x y ∨ (x ∉ S ∧ y ∉ S))
  symm := ⟨by
    rintro x y ⟨h,h' | h'⟩
    · exact ⟨h.symm,.inl h'.symm⟩
    · exact ⟨h.symm,.inr h'.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem broken_sub (G P : SimpleGraph V) (S : Finset V) : broken G P S ≤ G := fun _ _ h => h.1

theorem broken_prescribed (h : P ≤ G) (S : Finset V) : P ≤ broken G P S :=
  fun _ _ e => ⟨h e, .inl e⟩

theorem safe_small (h : Safe G a) (hc : ∀ x, {y | G.Reachable x y}.ncard ≤ a) :
    G.IsAcyclic := by
  apply isAcyclic_iff_forall_adj_isBridge.mpr
  intro x y he
  let U := {z | G.Reachable x z}
  have e : (inside G U).Adj x y := ⟨he,.rfl,he.reachable⟩
  apply isBridge_iff.mpr
  intro hr
  apply cut_separates (h _ (hc x)) e
  change (cut G x y).Reachable x y at hr
  suffices hh : ∀ z, (cut G x y).Reachable x z → (cut (inside G U) x y).Reachable x z from
    hh _ hr
  intro z hz
  rw [reachable_iff_reflTransGen] at hz
  induction hz with
  | refl => exact .rfl
  | tail h ha ih =>
    have hu := ((reachable_iff_reflTransGen _ _).mpr h).mono (deleteEdges_le _)
    obtain ⟨hg,hne⟩ := deleteEdges_adj.mp ha
    exact ih.trans (Adj.reachable (deleteEdges_adj.mpr ⟨⟨hg,hu,hu.trans hg.reachable⟩,hne⟩))

variable [Fintype V]

theorem broken_linear (hg : Linear G) (P : SimpleGraph V) (S : Finset V) :
    Linear (broken G P S) :=
  fun x => (Set.ncard_le_ncard (fun _ h => broken_sub G P S h)).trans (hg x)

theorem broken_tip (hp : ∀ v, (P.neighborSet v).ncard ≤ 1) (S : Finset V)
    (hx : x ∈ S) : Tip (broken G P S) x := by
  refine (Set.ncard_le_ncard ?_).trans (hp x)
  intro y hy
  exact hy.2.resolve_right (fun h => h.1 hx)

theorem tip_of_missing (hg : Linear G) (h : H ≤ G) (e : G.Adj x y)
    (he : ¬ H.Adj x y) : Tip H x := by
  have hh : H.neighborSet x ⊂ G.neighborSet x :=
    ⟨fun _ ha => h ha,fun hs => he (hs e)⟩
  exact Nat.le_of_lt_succ ((Set.ncard_lt_ncard hh).trans_le (hg x))

theorem tip_near (hg : Linear G) (h : H ≤ G) (hy : Tip H y) (hn : Near G r x y) :
    ∃ z, Tip H z ∧ Near H r x z := by
  induction r generalizing x with
  | zero =>
    have he := hn.1.dist_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hn.2)
    exact ⟨x,he.symm ▸ hy,.refl _ _ _⟩
  | succ r ih =>
    by_cases hle : G.dist x y ≤ r
    · obtain ⟨z,hz,hnear⟩ := ih ⟨hn.1,hle⟩
      exact ⟨z,hz,hnear.mono (by omega)⟩
    have he : G.dist y x = r + 1 := by rw [dist_comm]; have := hn.2; omega
    obtain ⟨w,hw,hr,hd⟩ := previous he
    by_cases ha : H.Adj x w
    · obtain ⟨z,hz,hnear⟩ := ih (x := w) (Near.symm ⟨hr,hd.le⟩)
      exact ⟨z,hz,((near_adj ha).trans hnear).mono (by omega)⟩
    · exact ⟨x,tip_of_missing hg h hw ha,.refl _ _ _⟩

variable [DecidableEq V]

theorem tips_card (h : Linear H) (x : V) :
    #{y | H.Reachable x y ∧ Tip H y} ≤ 2 := by
  let U := {y | H.Reachable x y ∧ Tip H y}
  by_cases hn : U.Nonempty
  · obtain ⟨z,hz,ht⟩ := hn
    have hs : U ⊆ insert z {y | H.Reachable z y ∧ y ≠ z ∧ Tip H y} := by
      rintro y ⟨hy,ht'⟩
      by_cases he : y = z
      · exact .inl he
      · exact .inr ⟨hz.symm.trans hy,he,ht'⟩
    have hc := (Set.ncard_le_ncard hs).trans (Set.ncard_insert_le _ _)
    have hh := Set.ncard_le_one_iff_subsingleton.mpr (h.other ht)
    rw [← Set.ncard_coe_finset]
    have he : (↑(univ.filter fun y => H.Reachable x y ∧ Tip H y) : Set V) = U := by
      ext y
      simp [U]
    rw [he]
    omega
  · have hh (y) : ¬ (H.Reachable x y ∧ Tip H y) := fun h => hn ⟨y,h⟩
    simp [hh]

omit [Fintype V] [DecidableEq V] in
theorem reaches_layer (h : G.Reachable x y) (hd : r ≤ G.dist x y) :
    ∃ z, G.Reachable x z ∧ G.dist x z = r := by
  rw [reachable_iff_reflTransGen] at h
  induction h with
  | refl =>
    rw [dist_self] at hd
    exact ⟨x,.rfl,by rw [dist_self]; omega⟩
  | @tail y z h e ih =>
    by_cases hn : r ≤ G.dist x y
    · exact ih hn
    have hh := ((reachable_iff_reflTransGen _ _).mpr h).dist_triangle_left z
    rw [dist_eq_one_iff_adj.mpr e] at hh
    exact ⟨z,((reachable_iff_reflTransGen _ _).mpr h).trans e.reachable,by omega⟩

theorem ball_large (h : r ≤ {y | G.Reachable x y}.ncard) :
    r ≤ (Covers.ball G x r).card := by
  by_cases hn : ∀ y, G.Reachable x y → G.dist x y ≤ r
  · have hh : {y | G.Reachable x y} ⊆ (↑(Covers.ball G x r) : Set V) :=
      fun y hy => Covers.mem_ball.mpr ⟨hy, hn _ hy⟩
    exact h.trans ((Set.ncard_le_ncard hh).trans_eq (Set.ncard_coe_finset _))
  push Not at hn
  obtain ⟨y,hy,hd⟩ := hn
  have hh : range r ⊆ (Covers.ball G x r).image (G.dist x) := by
    intro k hk
    have hk' := mem_range.mp hk
    obtain ⟨z,hz,he⟩ := reaches_layer hy (hk'.trans hd).le
    exact mem_image.mpr ⟨z,Covers.mem_ball.mpr ⟨hz,he.trans_le hk'.le⟩,he⟩
  exact (card_range _).symm.le.trans ((card_le_card hh).trans card_image_le)

theorem broken_size (hg : Linear G) (hp : ∀ v, (P.neighborSet v).ncard ≤ 1)
    (S : Finset V) (hs : ∀ x, r ≤ (Covers.ball G x r).card → (Covers.ball G x r ∩ S).Nonempty)
    (x : V) : {y | (broken G P S).Reachable x y}.ncard ≤ 4 * (r + 1) := by
  let W := broken G P S
  let U := {y | W.Reachable x y}
  change U.ncard ≤ _
  by_cases h : r ≤ U.ncard
  · let T := univ.filter (fun y => W.Reachable x y ∧ Tip W y)
    have hw : Linear W := broken_linear hg P S
    have hh : U ⊆ (↑(T.biUnion (fun y => Covers.ball W y r)) : Set V) := by
      intro y hy
      have hh : U ⊆ {z | G.Reachable y z} :=
        fun z hz => (Reachable.trans (Reachable.symm hy) hz).mono (broken_sub G P S)
      obtain ⟨z,hz⟩ := hs y (ball_large (h.trans (Set.ncard_le_ncard hh)))
      obtain ⟨hz,hs⟩ := mem_inter.mp hz
      obtain ⟨w,ht,hn⟩ := tip_near hg (broken_sub G P S) (broken_tip hp S hs) (Covers.mem_ball.mp hz)
      exact mem_biUnion.mpr ⟨w,mem_filter.mpr ⟨mem_univ _,(show W.Reachable x y from hy).trans
        hn.1,ht⟩,Covers.mem_ball.mpr hn.symm⟩
    refine (Set.ncard_le_ncard hh).trans ?_
    rw [Set.ncard_coe_finset]
    refine card_biUnion_le.trans ((sum_le_sum (fun y _ => ball_bound hw y r)).trans ?_)
    rw [sum_const, smul_eq_mul]
    exact (Nat.mul_le_mul_right _ (tips_card hw x)).trans_eq (by ring)
  · omega

end Chvatal.LocalHall
