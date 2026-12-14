import Chvatal.Covers.Patch
import Chvatal.Covers.Persist
import Chvatal.Covers.Orient

/-!
# Maximizing the total degree

The one-unit demand at a personal leaf's neighbor allows the leaf to be
kept implicit throughout the rotations. A legal graph need not meet
every demand. A best graph fills as many units as possible.
-/

namespace Chvatal.Covers

open Finset SimpleGraph Strands
open scoped Classical

variable {V : Type*} [Fintype V] {T : Setup V} {G H : SimpleGraph V} {x y : V}

noncomputable def score (G : SimpleGraph V) := ∑ v, deg G v

structure Best (T : Setup V) (G : SimpleGraph V) : Prop extends Legal T G where
  fits : ∀ v, deg G v ≤ T.demand v
  max : ∀ H, Legal T H → (∀ v, deg H v ≤ T.demand v) → score H ≤ score G

def Shift (G H : SimpleGraph V) (x y : V) :=
  ∀ v, deg H v + hit v y = deg G v + hit v x

lemma Shift.total (h : Shift G H x y) : score H = score G := by
  have hh := sum_congr (show (univ : Finset V) = univ from rfl) (fun v _ ↦ h v)
  simp [sum_add_distrib,hit] at hh
  simpa [score,deg] using hh

lemma Best.linear (h : Best T G) : Linear G := fun v ↦ (h.fits v).trans (T.bound v)

lemma Best.shift (h : Best T G) (hh : Legal T H) (hs : Shift G H x y)
    (hx : deg G x < T.demand x) : Best T H := by
  refine ⟨hh,?_,fun K hk hf ↦ (h.max K hk hf).trans_eq hs.total.symm⟩
  intro v
  have he := hs v
  by_cases hn : v = x
  · subst v
    rw [hit_self] at he
    omega
  · rw [hit_zero hn] at he
    have := h.fits v
    omega

omit [Fintype V] in
lemma Shift.destination (h : Shift G H x y) (T : Setup V)
    (hf : ∀ v, deg G v ≤ T.demand v) (hx : deg G x < T.demand x) :
    deg H y < T.demand y := by
  have he := h y
  rw [hit_self] at he
  by_cases hn : y = x
  · subst y
    rw [hit_self] at he
    omega
  · rw [hit_zero hn] at he
    have := hf y
    omega

lemma Best.impossible (h : Best T G) (hh : Legal T H)
    (hx : deg G x < T.demand x) (hy : deg G y < T.demand y) (hn : x ≠ y)
    (he : ∀ v, deg H v = deg G v + (hit v x + hit v y)) : False := by
  have hf (v : V) : deg H v ≤ T.demand v := by
    rw [he]
    by_cases h₁ : v = x
    · subst v
      rw [hit_self,hit_zero hn]
      omega
    by_cases h₂ : v = y
    · subst v
      rw [hit_self,hit_zero hn.symm]
      omega
    rw [hit_zero h₁,hit_zero h₂]
    simpa using h.fits v
  have hm := h.max H hh hf
  unfold score at hm
  simp only [he,sum_add_distrib] at hm
  simp [hit] at hm

lemma Legal.join (h : Legal T G) (e : T.graph.Adj x y)
    (hn : ¬ Near G T.radius x y) : Legal T (G ⊔ edge x y) :=
  ⟨sup_le h.sub ((edge_le_iff _).mpr (.inr e)),h.keep.trans le_sup_left,h.safe.join hn⟩

lemma Best.blocked (h : Best T G) (hr : 1 ≤ T.radius)
    (hx : deg G x < T.demand x) (hy : deg G y < T.demand y)
    (e : T.graph.Adj x y) : Near G T.radius x y := by
  by_contra hn
  exact h.impossible (h.toLegal.join e hn) hx hy e.ne
    (add_degree e.ne (fun he ↦ hn ((near_adj he).mono hr)))

end Chvatal.Covers
