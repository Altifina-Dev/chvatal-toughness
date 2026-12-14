import Chvatal.Strands.Activation
import Chvatal.Cells.Offers

/-!
# Input to the collector

The indices of the strands are connected components. Intersecting with
the covered set assigns empty sets to the isolated components outside it.
The lists of positions are restricted to the covered set without any loss.
-/

noncomputable section

namespace Chvatal.Strands.Plan

open SimpleGraph Cells
open scoped Classical

variable {V E : Type*} {G F : SimpleGraph V} {A W : Set V} {l t s j n : ℕ}
    (P : Plan G F A W l t s j n)

def atContact (v : V) : A := ⟨P.contact v, (P.adj v).1⟩

def part (i : P.strands.ConnectedComponent) :=
  {v | v ∈ P.U ∧ P.strands.connectedComponentMk v = i}

def indices (x : A) (z : P.U) :=
  if h : z.val ∈ P.options x then
    P.strands.connectedComponentMk '' P.touched x ⟨z.val, h⟩
  else ∅

lemma indices_eq (x : A) (z : P.U) (h : z.val ∈ P.options x) :
    P.indices x z = P.strands.connectedComponentMk '' P.touched x ⟨z.val, h⟩ :=
  dite_eq_left h

lemma indices_used (x : A) (z : P.U) (h : z.val ∈ P.options x) (v) :
    P.strands.connectedComponentMk v ∈ P.indices x z ↔ v ∈ P.used x ⟨z.val, h⟩ := by
  rw [P.indices_eq x z h]
  exact ⟨fun ⟨a, ha, he⟩ ↦ ⟨a, ha, ConnectedComponent.exact he⟩,
    fun ⟨a, ha, hr⟩ ↦ ⟨a, ha, ConnectedComponent.sound hr⟩⟩

def nearby (v : V) := {x : A | v ∈ MakeSwitch.ball P.aux x.val (2*j+2)}

variable [Finite V]

lemma part_size (i : P.strands.ConnectedComponent) : (P.part i).ncard ≤ l+1 := by
  rcases (P.part i).eq_empty_or_nonempty with h | ⟨v, hv, he⟩
  · simp [h]
  refine le_trans (Set.ncard_le_ncard ?_) (P.short v hv)
  exact fun _ hx ↦ ConnectedComponent.exact (he.trans hx.2.symm)

lemma nearby_size (v) : (P.nearby v).ncard ≤ s^120 := by
  refine le_trans (Set.ncard_le_ncard_of_injOn Subtype.val ?_ Subtype.val_injective.injOn)
    (P.volume v)
  rintro x ⟨w, hw⟩
  exact ⟨w.reverse, by rw [Walk.length_reverse]; exact hw⟩

lemma options_size (x : A) : s^8 ≤ {z : P.U | z.val ∈ P.options x}.ncard := by
  have sub : P.options x ⊆ Subtype.val '' {z : P.U | z.val ∈ P.options x} :=
    fun z hz ↦ ⟨⟨z, (P.available x hz).1⟩, hz, rfl⟩
  exact (P.large x).trans ((Set.ncard_le_ncard sub).trans Set.ncard_image_le)

def positions : Positions P.U A P.strands.ConnectedComponent s (4*j+2) (l+1) where
  x := Subtype.val
  possible x := {z : P.U | z.val ∈ P.options x}
  many := P.options_size
  different x z hz := (P.trace x ⟨z.val, hz⟩).state.ne
  strands := P.part
  apart := fun _ _ hn ↦ Set.disjoint_left.mpr fun _ h h' ↦ hn (h.2.symm.trans h'.2)
  size := P.part_size
  touch := P.indices
  hasX x z h := ⟨_, (P.indices_used x z h _).mpr (P.contains_end x ⟨z.val, h⟩).1,
    P.contains x.property, rfl⟩
  hasZ x z h := ⟨_, (P.indices_used x z h _).mpr (P.contains_end x ⟨z.val, h⟩).2,
    z.property, rfl⟩
  count x z h := by rw [P.indices_eq x z h]; exact P.touched_strands x _
  near := P.nearby
  incidence := P.nearby_size
  reaches x z h := P.close x ⟨z.val, h⟩
  meets := by
    intro x z h i hi
    rw [P.indices_eq x z h] at hi
    obtain ⟨v, hv, rfl⟩ := hi
    exact ⟨v, ⟨(P.trace x _).inside P.valid.support hv, rfl⟩, P.near x _ hv⟩

lemma positions_away {R : Set V} (h : Disjoint (A ∪ W) R) (i) :
    Disjoint (P.positions.strands i) R :=
  h.mono_left fun _ hv ↦ P.inside hv.1

lemma positions_load [Finite E] (e : E ↪ V) (x : A) :
    ({v | P.atContact (e v) = x}.ncard : ℝ) ≤ (t : ℝ) ^ (1.001 : ℝ) :=
  le_trans (Nat.cast_le.mpr (Set.ncard_le_ncard_of_injOn e
    (fun _ h ↦ congrArg Subtype.val h) e.injective.injOn)) (P.load x.val)

theorem matched {Q : Set V} (pos : E → A) {T : Set E}
    (h : P.positions.Matched G Q pos T) :
    ∃ (z : T → V) (N : G.Subgraph) (H : SimpleGraph V) (L : Set (SwitchPath G)),
      (∀ i : T, z i ∈ P.options (pos i)) ∧
      Function.Injective (fun b : T × Bool ↦ if b.2 then z b.1 else (pos b.1).val) ∧
      N.IsMatching ∧ N.verts = Q ∪ Set.range z ∧ (∀ i, ∃ y ∈ Q, N.Adj (z i) y) ∧
      Activated G P.strands (names (fun i : T ↦ (pos i).val) z) H ∧
      Result H L P.U (tips P.strands P.U) (names (fun i : T ↦ (pos i).val) z) := by
  obtain ⟨z, N, hz, dis, _, hn, hv, hy⟩ := h
  let x (i : T) := pos i
  let a (i : T) : P.options (x i) := ⟨(z i).val, hz i⟩
  have sep : Pairwise fun i k ↦ Disjoint (P.used (x i) (a i)) (P.used (x k) (a k)) := by
    intro i k ne
    exact Set.disjoint_left.mpr fun v hi hk ↦ Set.disjoint_left.mp (dis ne)
      ((P.indices_used _ _ (hz i) v).mpr hi) ((P.indices_used _ _ (hz k) v).mpr hk)
  obtain ⟨inj, H, L, hs, hL, _⟩ := P.simultaneous x a sep
  exact ⟨fun i ↦ (z i).val, N, H, L, hz, inj, hn, hv, hy, hs, hL⟩

end Chvatal.Strands.Plan
