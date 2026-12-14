import Chvatal.LocalHall.Perform

/-!
# Final positions of the ordinary names

Record a personal leaf by reducing the degree demand of its vertex from
two to one. The prescription graph records the other required edges.
All deficient vertices after the rotations lie in C and their positions
are pairwise unrelated. No vertex is isolated.
-/

noncomputable section

namespace Chvatal.LocalHall

open Cells Finset SimpleGraph Strands
open scoped Classical

variable {V N : Type*} [Fintype V] [Fintype N] {F H J P : SimpleGraph V}
    {B C : Set V} {β : ℝ} {f t u M : ℕ} {d : V → ℕ} {x : N → V}

structure Spaced (J P : SimpleGraph V) (d : V → ℕ) (C : Set V)
    (rel : C → C → Prop) (H : SimpleGraph V) : Prop where
  sub : H ≤ J
  prescribed : P ≤ H
  acyclic : H.IsAcyclic
  degree : ∀ v, 1 ≤ (H.neighborSet v).ncard ∧ (H.neighborSet v).ncard ≤ d v
  ends : ∀ v, (H.neighborSet v).ncard < d v → v ∈ C
  apart : ∀ v w : C, v ≠ w → (H.neighborSet v.val).ncard < d v.val →
    (H.neighborSet w.val).ncard < d w.val → ¬ rel v w

omit [Fintype V] in
theorem Cover.count (h : Cover J P d x H) (v : V) :
    (H.neighborSet v).ncard + {n | x n = v}.ncard = d v := by
  have hh := h.degree v
  simp only [hit, ← sum_filter, sum_const, smul_eq_mul, mul_one] at hh
  have he : {n | x n = v} = (↑(univ.filter fun n => v = x n) : Set N) := by
    ext n
    simp [eq_comm]
  rwa [he, Set.ncard_coe_finset]

omit [Fintype V] in
theorem Cover.few (h : Cover J P d x H) (hd : ∀ v, d v ≤ 2) (v : V) :
    {n | x n = v}.ncard ≤ 2 := by
  have := h.count v
  have := hd v
  omega

omit [Fintype V] in
theorem Cover.spaced {y : N → C} (h : Cover J P d (fun n => (y n).val) H)
    (hd : ∀ v, 1 ≤ d v) (hd' : ∀ v ∈ C, d v = 2)
    {rel : C → C → Prop} (hr : ∀ v, rel v v)
    (ha : ∀ n m, n ≠ m → ¬ rel (y n) (y m)) : Spaced J P d C rel H := by
  have hx (v : V) (hv : (H.neighborSet v).ncard < d v) : ∃ n, (y n).val = v := by
    have := h.count v
    exact (Set.ncard_pos (s := {n | (y n).val = v})).mp (by omega)
  refine ⟨h.sub, h.prescribed, h.acyclic, fun v => ?_, fun v hv => ?_, ?_⟩
  · have hh := h.count v
    have := hd v
    by_cases hlt : (H.neighborSet v).ncard < d v
    · obtain ⟨n, rfl⟩ := hx v hlt
      have hs : {m | (y m).val = (y n).val}.ncard ≤ 1 := by
        refine (Set.ncard_le_ncard (t := {n}) ?_).trans_eq (Set.ncard_singleton _)
        intro m hm
        by_contra hn
        exact ha m n hn (by rw [show y m = y n from Subtype.ext hm]; exact hr _)
      have := hd' _ (y n).property
      omega
    · omega
  · obtain ⟨n,rfl⟩ := hx v hv
    exact (y n).property
  · intro v w hne hv hw
    obtain ⟨n, hn⟩ := hx _ hv
    obtain ⟨m, hm⟩ := hx _ hw
    rw [← show y n = v from Subtype.ext hn, ← show y m = w from Subtype.ext hm] at hne ⊢
    exact ha _ _ (fun h => hne (congrArg y h))

omit [Fintype V] in
theorem Cover.outside (h : Cover J P d x H) (T : Triples F B C β f) (hr : ∀ c, T.Fresh H c)
    (hd : ∀ v, d v ≤ 2) (n : N) : x n ∉ T.centers := by
  intro hn
  let c : T.centers := ⟨x n,hn⟩
  have hcard : (H.neighborSet (x n)).ncard = 2 := by
    have hi : Function.Injective (fun i => (T.side (c,i)).val) :=
      fun _ _ he => (Prod.mk.inj (T.side.injective (Subtype.ext he))).2
    exact (congrArg Set.ncard (hr c)).trans
      ((Set.ncard_range_of_injective hi).trans (Nat.card_fin 2))
  have := h.count (x n)
  have := hd (x n)
  have hh := (Set.ncard_pos (s := {m | x m = x n})).mpr ⟨n,rfl⟩
  omega

namespace Triples.Network

variable {T : Triples F B C β f} (W : T.Network t M)

theorem finish (ht : PivotScale t) (ht₁ : 32 ≤ t) (ht₂ : 2 ≤ (t : ℝ) ^ (0.01 : ℝ))
    (hu : 2 ≤ u) (hell : 1000 ≤ ell t u) (hM : u ≤ M)
    (hle : F ≤ J) (hpre : ∀ c : T.centers, P.neighborSet c.val = ∅)
    (hd : ∀ v, 1 ≤ d v) (hd' : ∀ v ∈ C, d v = 2) (hd₂ : ∀ v, d v ≤ 2)
    (hc : Cover J P d x H) (hr : ∀ c, T.Fresh H c)
    (hn : ∀ v, ({n | x n ∈ W.tests u v}.ncard : ℝ) ≤ (u : ℝ) ^ (0.55 : ℝ))
    (rel : C → C → Prop) (hrefl : ∀ v, rel v v) (hs : ∀ v w, rel v w → rel w v)
    (hrel : ∀ v, ({w | rel v w}.ncard : ℝ) ≤ (u : ℝ) ^ (0.001 : ℝ)) :
    ∃ H' : SimpleGraph V, Spaced J P d C rel H' := by
  obtain ⟨A, hR, j, hj⟩ := W.plan ht ht₁ ht₂ hu hell hM x (hc.outside T hr hd₂)
    (hc.few hd₂) hn rel hs hrel
  obtain ⟨G, b, hg⟩ := A.run hle hpre hc hr j
  let y (n) := A.site hR ((n,j n),b n)
  exact ⟨G, Cover.spaced (y := y) hg hd hd' hrefl (fun n m h => hj n m h _ _)⟩

end Triples.Network

end Chvatal.LocalHall
