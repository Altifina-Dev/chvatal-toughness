import Chvatal.Covers.Radius
import Mathlib.Order.Interval.Finset.Nat

/-!
# Grouping consecutive distance layers

In each component choose an origin. This treats paths and cycles at
once, and avoids choosing ends or subdividing a cycle at a special edge.
-/

namespace Chvatal.Covers

open Finset SimpleGraph Strands
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {x y : V} {r : ℕ}

noncomputable def rep {P : Type*} (f : V → P) (x : V) :=
  (show ∃ y, f y = f x from ⟨x,rfl⟩).choose

lemma rep_spec {P : Type*} (f : V → P) (x : V) : f (rep f x) = f x :=
  (show ∃ y, f y = f x from ⟨x,rfl⟩).choose_spec

lemma rep_eq {P : Type*} {f : V → P} (he : f x = f y) : rep f x = rep f y := by
  let k (p : Set.range f) := p.property.choose
  have hh : (⟨f x,x,rfl⟩ : Set.range f) = ⟨f y,y,rfl⟩ := Subtype.ext he
  exact congrArg k hh

noncomputable def base (G : SimpleGraph V) := rep G.connectedComponentMk

noncomputable def index (G : SimpleGraph V) (r : ℕ) (x : V) := G.dist (base G x) x / r

noncomputable def key (G : SimpleGraph V) (r : ℕ) (x : V) := (base G x,index G r x)

lemma base_reach (G : SimpleGraph V) (x : V) : G.Reachable (base G x) x :=
  ConnectedComponent.exact (rep_spec _ _)

lemma Near.key (h : Near G r x y) (hr : 0 < r) :
    base G x = base G y ∧ index G r y ≤ index G r x + 1 := by
  have hb : base G x = base G y := rep_eq (ConnectedComponent.sound h.1)
  have he := h.1.dist_triangle_right (base G x)
  refine ⟨hb,?_⟩
  unfold index
  rw [← hb,← Nat.add_div_right _ hr]
  exact Nat.div_le_div_right (he.trans (Nat.add_le_add_left h.2 _))

variable [DecidableEq V] [Fintype V]

lemma range_bound (h : Linear G) (x : V) (n b : ℕ)
    (U : Set V) (hu : ∀ y ∈ U, G.Reachable x y ∧ n ≤ G.dist x y ∧ G.dist x y < n+b) :
    U.ncard ≤ b*2 := by
  let J := Finset.Ico n (n+b)
  have hs : U.toFinset ⊆ J.biUnion (layer G x) := by
    intro y hy
    obtain ⟨hr,hl,hh⟩ := hu y (Set.mem_toFinset.mp hy)
    exact mem_biUnion.mpr ⟨_,mem_Ico.mpr ⟨hl,hh⟩,mem_layer.mpr ⟨hr,rfl⟩⟩
  rw [← Set.coe_toFinset U,Set.ncard_coe_finset]
  apply (card_le_card hs).trans
  apply card_biUnion_le.trans
  simpa [J,smul_eq_mul] using sum_le_sum (s := J) (fun i _ ↦ layer_bound h x i)

lemma ball_bound (h : Linear G) (x : V) (n : ℕ) :
    (ball G x n).card ≤ (n+1)*2 := by
  rw [← Set.ncard_coe_finset]
  apply range_bound h x 0
  intro y hy
  have hh := mem_ball.mp hy
  exact ⟨hh.1,Nat.zero_le _,by simpa using Nat.lt_succ_of_le hh.2⟩

lemma band_bound (h : Linear G) (hr : 0 < r) (v : V) :
    ((rep (key G r)) ⁻¹' {v}).ncard ≤ r*2 := by
  apply range_bound h (base G v) (index G r v * r)
  intro x hx
  have he : key G r x = key G r v :=
    (rep_spec _ x).symm.trans (congrArg (key G r) (show rep (key G r) x = v from hx))
  obtain ⟨hb,hi⟩ := Prod.mk.inj he
  rw [← hb,← hi]
  refine ⟨base_reach _ _,Nat.div_mul_le_self _ _,?_⟩
  rw [← Nat.succ_mul]
  exact (Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_self _)

end Chvatal.Covers
