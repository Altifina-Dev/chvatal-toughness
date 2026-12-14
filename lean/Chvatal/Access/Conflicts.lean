import Chvatal.Access.Scale
import Chvatal.Access.Exits
import Chvatal.Access.Routes

/-!
# Counting conflicts between leaf offers

There are two reasons to reject a pair. Their supports may meet, or their
exit lists may share a target for some reserved tree. In the first count
only vertices at or below the level being counted need to be considered.
-/

namespace Chvatal.Access

open SimpleGraph Levels

variable {V I J A : Type*} {G F : SimpleGraph V} {rank : V → ℕ} {S T E : Set V}
    {d k l : ℕ} {H : ℕ → ℕ} {U : J → Set V} {lev : I → ℕ}
    {D : I → Set A} {r : ℕ → ℝ}

def useBound (d : ℕ) (H : ℕ → ℕ) (i : ℕ) :=
  (loadBound d (H i) + 1) * (d+1)^i

def conflictBound (d k m : ℕ) (H : ℕ → ℕ) (i : ℕ) :=
  (i + 1 + sizeBound d (H i)) * useBound d H i +
    m * (9 * (3 * k * useBound d H i))

variable {M : Starts G S rank E d H} {P : Parents G rank l S T E d} {a : A → V}
    (R : ∀ x, Route M P (a x)) (B : ExitLists F S U k)

def conflict (x y : A) : Prop :=
  (∃ z ∈ (R x).support, z ∈ (R y).support) ∨ ∃ j, ∃ z ∈ B.touched (R x).item.switch j,
    z ∈ B.touched (R y).item.switch j

lemma conflict_symm : ∀ x y, conflict R B x y → conflict R B y x := by
  rintro x y (⟨z, hx, hy⟩ | ⟨j, z, hx, hy⟩)
  · exact .inl ⟨z, hy, hx⟩
  · exact .inr ⟨j, z, hy, hx⟩

variable [Finite V] [Finite A] {i : ℕ}

omit [Finite A] in
lemma route_count (mono : Monotone H) (inj : Function.Injective a)
    (level : ∀ b, ∀ x ∈ D b, rank (a x) = lev b) (i : ℕ) (z : V) :
    {x | x ∈ pool D lev i ∧ z ∈ (R x).item.vertices}.ncard ≤ useBound d H i := by
  let L := {x | x ∈ pool D lev i ∧ z ∈ (R x).item.vertices}
  change L.ncard ≤ useBound d H i
  have trace (x) (hx : x ∈ L) :
      a x ∈ P.back i (M.targets z) ∧ rank z ≤ i := by
    obtain ⟨b, hb, h⟩ := hx.1
    have he := (level b x h).trans hb
    exact ⟨P.mono he.le ((R x).trace z hx.2), le_trans ((R x).below hx.2) he.le⟩
  rcases L.eq_empty_or_nonempty with h | ⟨x, hx⟩
  · rw [h, Set.ncard_empty]; exact Nat.zero_le _
  have hn := (M.targets_bound z).trans (Nat.succ_le_succ (load_mono d (mono (trace x hx).2)))
  exact (Set.ncard_le_ncard_of_injOn a (fun x hx ↦ (trace x hx).1) inj.injOn).trans
    ((P.bound i (M.targets z)).trans (Nat.mul_le_mul_right _ hn))

lemma touching_count (mono : Monotone H) (inj : Function.Injective a)
    (level : ∀ b, ∀ x ∈ D b, rank (a x) = lev b) (i : ℕ) (j : J) (z : V) :
    {x | x ∈ pool D lev i ∧ z ∈ B.touched (R x).item.switch j}.ncard ≤
      3 * k * useBound d H i := by
  have hc := cover {v | z ∈ B.entries j v}
    (fun v ↦ {x | x ∈ pool D lev i ∧ v ∈ (R x).item.vertices})
    (B.count j z) (fun v _ ↦ route_count R mono inj level i v)
  refine le_trans (Set.ncard_le_ncard ?_) hc
  rintro x ⟨hx, v, hv, hz⟩
  exact ⟨v, hz, hx, .inl ((R x).item.switch.exits_subset hv)⟩

lemma conflict_count [Fintype J] (mono : Monotone H) (inj : Function.Injective a)
    (level : ∀ b, ∀ x ∈ D b, rank (a x) = lev b) (i : ℕ) (x : A) :
    (related D lev (conflict R B) i x).ncard ≤ conflictBound d k (Fintype.card J) H i := by
  let W := (R x).item.switch
  let L (j : J) := {y | ∃ z ∈ B.touched W j, y ∈ pool D lev i ∧
    z ∈ B.touched (R y).item.switch j}
  have hL (j) : (L j).ncard ≤ 9 * (3 * k * useBound d H i) :=
    cover _ (fun z ↦ {y | y ∈ pool D lev i ∧ z ∈ B.touched (R y).item.switch j})
      (B.touched_size W (R x).inside j) (fun z _ ↦ touching_count R B mono inj level i j z)
  have he := cover Set.univ L (n := Fintype.card J) (by simp) (fun j _ ↦ hL j)
  have hv := cover ((R x).support ∩ low rank i)
    (fun z ↦ {y | y ∈ pool D lev i ∧ z ∈ (R y).item.vertices})
    ((R x).support_low i) (fun z _ ↦ route_count R mono inj level i z)
  refine le_trans (Set.ncard_le_ncard ?_) ((Set.ncard_union_le _ _).trans (Nat.add_le_add hv he))
  rintro y ⟨hy, ⟨z, hx, hz⟩ | ⟨j, z, hx, hz⟩⟩
  · obtain ⟨b, hb, hm⟩ := hy
    have hl : rank z ≤ i := le_trans ((R y).below hz.1) ((level b y hm).trans hb).le
    exact .inl ⟨z, ⟨hx, hl⟩, ⟨b, hb, hm⟩, hz.1⟩
  · exact .inr ⟨j, Set.mem_univ _, z, hx, hy, hz⟩

omit [Finite A] in
theorem choose_routes [Fintype I] [Fintype A] [Fintype J]
    (B : ExitLists F S U k)
    (mono : Monotone H) (inj : Function.Injective a)
    (level : ∀ b, ∀ x ∈ D b, rank (a x) = lev b)
    (disj : Pairwise fun i j ↦ Disjoint (D i) (D j))
    (levels : ∀ b, lev b < l) (large : ∀ i < l, 2 ≤ r i)
    (growth : ∀ i, i+1 < l → (r i)^1000 ≤ r (i+1))
    (size : ∀ b, options r (lev b) ≤ (D b).ncard)
    (limit : ∀ i < l, conflictBound d k (Fintype.card J) H i ≤ conflicts r i) :
    ∃ q : I → A, (∀ b, q b ∈ D b) ∧
      (Pairwise fun b c ↦ Disjoint (R (q b)).support (R (q c)).support) ∧
      ∀ j, ∃ p : ExitLists.allExits (fun b ↦ (R (q b)).item.switch) → V,
        Function.Injective p ∧ ∀ x, F.Adj x.val (p x) ∧ p x ∈ U j := by
  obtain ⟨q, hq, hc⟩ := choose_scaled (conflict_symm R B) disj levels large growth size
    (fun i hi x ↦ (conflict_count R B mono inj level i x).trans (limit i hi))
  refine ⟨q, hq, fun b c h ↦ Set.disjoint_left.mpr fun z hb hc' ↦
    hc h (.inl ⟨z, hb, hc'⟩), fun j ↦ ?_⟩
  exact B.match_exits _ (fun b ↦ (R (q b)).inside) j fun b c h ↦
    Set.disjoint_left.mpr fun z hb hc' ↦ hc h (.inr ⟨j, z, hb, hc'⟩)

end Chvatal.Access
