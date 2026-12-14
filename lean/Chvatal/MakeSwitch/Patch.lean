import Chvatal.MakeSwitch.Balls

/-!
# A shortest even cycle near the starting point

The subgraph H has the same vertex type as G. Every H-edge lies inside
the chosen set Z, and each vertex of Z can be reached from v in G.
We use H to find the shortest cycle and its branches, and G for the
access and the subsequent weighted searches.
-/

namespace Chvatal.MakeSwitch

open SimpleGraph

variable {V : Type*} {G H : SimpleGraph V} {Z : Set V} {v a : V}
  {m b r h ℓ : ℕ} {C : H.Walk a a} {A : G.Walk v a}

lemma parity {u w : V} (color : V → Bool)
    (hc : ∀ ⦃x y⦄, H.Adj x y → color x ≠ color y) (p : H.Walk u w) :
    p.length % 2 = 0 ↔ color u = color w := by
  induction p with
  | nil => simp
  | @cons u x w e p ih =>
    have hn := hc e
    rw [Walk.length_cons]
    cases hu : color u <;> cases hx : color x <;> cases hw : color w <;>
      simp [hu, hx, hw] at hn ih ⊢ <;> omega

/-- An induced bipartite patch can contain many components. Choosing a
shortest cycle anywhere in it works because every patch vertex is close. -/
theorem patch_cycle [Finite V] (hsub : H ≤ G) (inside : ∀ ⦃x y⦄, H.Adj x y → x ∈ Z)
    (color : V → Bool) (hc : ∀ ⦃x y⦄, H.Adj x y → color x ≠ color y)
    (hz : Z.Nonempty) (hd : MinNeighbors H Z 3) (hr : Z.ncard < 2 ^ r)
    (near : ∀ z ∈ Z, ∃ p : G.Walk v z, p.length ≤ ℓ) :
    ∃ (a : V) (m : ℕ) (C : H.Walk a a) (A : G.Walk v a),
      Rim C m ∧ NoShortCycle H C.length ∧ C.length ≤ 2 * r ∧
      (∀ x ∈ C.support, x ∈ Z) ∧ A.length ≤ ℓ ∧ A.length = G.dist v a ∧
      (∀ x, x ∈ A.support → x ∈ C.support → x = a) := by
  classical
  obtain ⟨z, hz⟩ := hz
  obtain ⟨u, p, hp, hl⟩ := exists_short_cycle (b := 2) hd hz hr
  let good (n : ℕ) := ∃ x, ∃ q : H.Walk x x, q.IsCycle ∧ q.length = n
  have hn : ∃ n, good n := ⟨_, u, p, hp, rfl⟩
  obtain ⟨x, q, hq, hlen⟩ := Nat.find_spec hn
  have hmin : NoShortCycle H q.length := fun {y} c h ↦
    hlen.trans_le (Nat.find_min' hn ⟨y, c, h, rfl⟩)
  have he := (parity color hc q).mpr rfl
  have h3 := hq.three_le_length
  let k := q.length / 2 - 2
  have hk : q.length = 2 * k + 4 := by unfold k; omega
  have hQ (w) (hw : w ∈ q.support) : w ∈ Z := by
    obtain ⟨y, _, e⟩ := adj_of_mem_walk_support q hq.not_nil hw
    exact inside e
  have hR : Rim (q.mapLe hsub) k := ⟨hq.mapLe hsub, by rw [Walk.length_mapLe, hk]⟩
  obtain ⟨a, D, _, hm, A, ha, hag, hac⟩ := closest_access hR
    ⟨x, (q.mapLe hsub).start_mem_support, near x (hQ _ q.start_mem_support)⟩
  have hv (w) : w ∈ D.support ↔ w ∈ q.support := by rw [hm, Walk.support_mapLe_eq_support]
  have hw := (hv a).mp D.start_mem_support
  refine ⟨a, k, q.rotate a hw, A, ⟨hq.rotate _, by rw [Walk.length_rotate, hk]⟩,
    by rw [Walk.length_rotate]; exact hmin,
    by rw [Walk.length_rotate]; exact (hmin p hp).trans hl,
    ?_, ha, hag, ?_⟩
  · intro w hw'
    exact hQ w ((q.mem_support_rotate_iff _ _).mp hw')
  · intro w hw' hw''
    exact hac w hw' ((hv w).mpr ((q.mem_support_rotate_iff _ _).mp hw''))

/-- The extension bound, local expansion and numerical budgets together
supply an accessed switch. No paths between leaf sets are input data. -/
theorem of_ample [Fintype V] (hsub : H ≤ G) (R : Rim C m) (hg : NoShortCycle H C.length)
    (hZ : ∀ x ∈ C.support, x ∈ Z) (hd : MinNeighbors H Z (b + 6))
    (hA : A.length = G.dist v a) (hm : ∀ x, x ∈ A.support → x ∈ C.support → x = a)
    (hh : 1 ≤ h) (hshort : 4 * h < C.length)
    (B : Growth) (init : B.size 0 + B.discard 0 ≤ b ^ h)
    (big : Z.ncard < 2 * B.size B.steps) (ample : B.Ample G Z C.length h)
    {η δ : ℝ} (hη : 0 < η) (hδ : 0 ≤ δ)
    (hc : (2 * B.cost B.steps) ^ 2 ≤ η)
    (he : η * (2 * ((h : ℝ) + 1)) ≤ δ ^ 2)
    (hs : (m : ℝ) ^ 2 * (9 * η + 6 * δ) < 1) :
    ∃ S : AccessedSwitch G v, S.vertices.ncard ≤ A.length + 4 + m * (2 * h + 2 * B.steps + 1) := by
  obtain ⟨T, ht⟩ := branches_of_shortest hsub R hg hZ hd hA hm hh hshort
  let D := C.mapLe hsub
  have hR : Rim D m := ⟨R.cycle.mapLe hsub, by simp [D, R.length]⟩
  have ha : ∀ x, x ∈ A.support → x ∈ D.support → x = a := by
    simpa [D] using hm
  let Ω := Z \ forbidden D A
  have hΩ : Disjoint Ω (forbidden D A) := Set.disjoint_left.mpr fun _ hz ↦ hz.2
  have hbig : Ω.ncard < 2 * B.size B.steps :=
    lt_of_le_of_lt (Set.ncard_le_ncard (show Ω ⊆ Z from Set.sdiff_subset)) big
  have hE (i t) : B.Expands G Ω (T.leaves i t) := by
    have ha' : B.Ample G Z D.length h := by simpa [D]
    apply Growth.Ample.expands hA ha' (point D i.val t) _ (ht i t).1 (init.trans (ht i t).2)
    exact fun x hx ↦ ⟨T.branch i t ⟨x, hx⟩, T.length i t _⟩
  have light (i) : LightPaths G (T.leaves i false) (T.leaves i true) (forbidden D A)
      (2 * B.steps) η := by
    intro w hw
    obtain ⟨x, y, p, hl, hf, hw'⟩ :=
      B.light_paths (hE i false) (hE i true) hΩ hbig w hw
    exact ⟨x, y, p, hl, hf, hw'.trans (mul_le_mul_of_nonneg_right hc (dot_self_nonneg _))⟩
  obtain ⟨S, _, _, hS⟩ := of_light_paths hR (A.isPath_of_length_eq_dist hA) ha T light hη hδ he hs
  exact ⟨S, hS⟩

end Chvatal.MakeSwitch
