import Chvatal.LocalHall
import Chvatal.Cells.Branching
import Chvatal.Cells.PrivateScale

/-!
# Disjoint private trees in Section 8.2

Expand the possible roots to the vertices within the desired depth.
Local Hall assigns private children at every such vertex, so the trees
can grow from the entire set of roots simultaneously.
-/

noncomputable section

namespace Chvatal.Cells

open Finset SimpleGraph Private
open scoped Classical

variable {V E : Type*} {G : SimpleGraph V} {Q P : Set V} {g s a : ℕ}

def PrivateTrees (G : SimpleGraph V) (Q P : Set V) (n : ℝ) : Prop :=
  ∃ T : Q → Chvatal.Access.Rooted G,
    (∀ q, (T q).root.val = q.val) ∧
    (Pairwise fun q r => Disjoint (T q).tree.verts (T r).tree.verts) ∧
    (∀ q, (T q).tree.verts ⊆ insert q.val P) ∧ ∀ q, n ≤ ((T q).leaves.ncard : ℝ)

namespace Access

variable (M : Access V)

theorem ball_mono (x : V) : Monotone (M.ball x) := by
  refine monotone_nat_of_le_succ ?_
  intro n v hv
  exact M.step_ball.mpr ⟨v, hv, M.refl v⟩

theorem arc_step [Fintype E] (tail head : E → V) (e : E) :
    head e ∈ (ofArcs tail head).step (tail e) := by
  apply mem_insert.mpr
  right
  exact mem_image.mpr ⟨e, mem_filter.mpr ⟨mem_univ _, Or.inl rfl⟩, by simp⟩

def near (Q : Set V) (a : ℕ) := {y | ∃ q ∈ Q, y ∈ M.ball q a}

variable [Fintype V]

theorem near_bound (hg : 4 ≤ g) (hs : 1 ≤ s) (h : 2000 ≤ ell g s)
    (hdeg : ∀ x, ((M.step x).card : ℝ) ≤ (g : ℝ) ^ (1.000001 : ℝ))
    (hroot : ∀ x, ((Q ∩ ↑(M.ball x (full g s))).ncard : ℝ) ≤ 2 * (s : ℝ) ^ (19.98 : ℝ))
    (x : V) :
    ((M.near Q (depth g s) ∩ ↑(M.ball x (radius g s))).ncard : ℝ) <
      base g ^ (radius g s - 1) / 2 := by
  let W := (Q ∩ ↑(M.ball x (full g s))).toFinite.toFinset
  let A (q : V) := M.ball q (depth g s)
  have he : (W.card : ℝ) ≤ 2 * (s : ℝ) ^ (19.98 : ℝ) := by
    unfold W
    rw [← Set.ncard_eq_toFinset_card]
    exact hroot x
  have hh : M.near Q (depth g s) ∩ ↑(M.ball x (radius g s)) ⊆ (↑(W.biUnion A) : Set V) := by
    rintro y ⟨⟨q, hq, hy⟩, hx⟩
    refine mem_biUnion.mpr ⟨q, (Set.Finite.mem_toFinset _).mpr ⟨hq, ?_⟩, hy⟩
    exact M.ball_mono x (fit h) (M.triangle hx (M.symmetric hy))
  refine lt_of_le_of_lt ?_ (close_count hg hs h)
  refine (Nat.cast_le.mpr (Set.ncard_le_ncard hh)).trans ?_
  rw [Set.ncard_coe_finset]
  refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
  rw [Nat.cast_sum]
  refine (sum_le_card_nsmul _ _ _ (fun q _ => M.volume (by positivity) hdeg q (depth g s))).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right he (by positivity)

theorem private_of_lists [Fintype E] (tail head : E → V)
    (hg : 4 ≤ g) (hg' : 6 ≤ (g : ℝ) ^ (0.00001 : ℝ))
    (hs : 1 ≤ s) (h : 2000 ≤ ell g s)
    (hdeg : ∀ x, ((M.step x).card : ℝ) ≤ (g : ℝ) ^ (1.000001 : ℝ))
    (harc : ∀ e, head e ∈ M.step (tail e)) (hadj : ∀ e, G.Adj (tail e) (head e))
    (htarget : ∀ e, head e ∈ P)
    (hlist : ∀ y, (g : ℝ) ≤ ({e | tail e = y}.ncard : ℝ))
    (hsmall : ∀ X : Finset V, X.card ≤ s ^ 100 →
      ({e | tail e ∈ X ∧ head e ∈ X}.ncard : ℝ) ≤ (g : ℝ) ^ (0.00001 : ℝ) * X.card)
    (hdis : Disjoint Q P)
    (hroot : ∀ x, ((Q ∩ ↑(M.ball x (full g s))).ncard : ℝ) ≤ 2 * (s : ℝ) ^ (19.98 : ℝ)) :
    PrivateTrees G Q P ((s : ℝ) ^ (0.00000001 : ℝ)) := by
  have hg₁ : 1 < g := by omega
  obtain ⟨_, hvol, _⟩ := M.radii hg₁ hs (by linarith) hdeg
  have hr : radius g s ≤ full g s := le_trans (Nat.le_add_right _ _) (fit h)
  have hsp : LocalHall.Sparse tail head M.ball (radius g s) ((g : ℝ) ^ (0.00001 : ℝ)) := by
    intro x X hx
    apply hsmall
    have hh := hvol x
    rw [show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hh
    have hb : (M.ball x (full g s)).card ≤ s ^ 20 := by exact_mod_cast hh
    exact (card_le_card (hx.trans (M.ball_mono x hr))).trans
      (hb.trans (pow_le_pow_right₀ hs (by decide)))
  let Y := M.near Q (depth g s)
  obtain ⟨hb, hD⟩ := growth hg₁ hg'
  obtain ⟨child, hc⟩ := LocalHall.assign tail head Y M.ball (fun x => M.center x 0)
    M.ball_mono (fun _ _ e he => M.step_ball.mpr ⟨_, he, harc e⟩)
    (fun _ _ e he => M.step_ball.mpr ⟨_, he, M.symm _ _ (harc e)⟩)
    (fun y _ => hlist y) hsp (by positivity) hb hD (M.near_bound hg hs h hdeg hroot)
  let T : Branching G Q Y P (arity g) := {
    child := child
    target := by
      intro i
      obtain ⟨e, _, he⟩ := hc i
      exact he ▸ htarget e
    adj := by
      intro i
      obtain ⟨e, he, he'⟩ := hc i
      rw [← he, ← he']
      exact hadj e
    disjoint := hdis }
  have hball (q : Q) (n : ℕ) (x : V) (hx : T.Reach q n x) : x ∈ M.ball q.val n := by
    induction n generalizing x with
    | zero =>
      rw [show x = q.val from hx]
      exact M.center _ _
    | succ n ih =>
      obtain ⟨y, hy, i, rfl, rfl⟩ := hx
      obtain ⟨e, he, he'⟩ := hc i
      refine M.step_ball.mpr ⟨_, ih _ hy, ?_⟩
      change child i ∈ M.step i.1.val
      rw [← he, ← he']
      exact harc e
  refine ⟨fun q => T.tree q (depth g s), fun _ => rfl, T.apart _, fun q => T.contained q _, ?_⟩
  intro q
  exact (leaf_goal hg₁ hs h).trans (Nat.cast_le.mpr (T.leaves q (fun n hn x hx =>
    ⟨q.val, q.property, M.ball_mono _ hn.le (hball q n x hx)⟩)))

end Access

end Chvatal.Cells
