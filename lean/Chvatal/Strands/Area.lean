import Chvatal.Strands.Trace
import Chvatal.Strands.Paste

/-!
# Where independent activations may change the graph

An activation may use all components of the original strands that
meet its touched vertices. No other component can be entered or left.
-/

namespace Chvatal.Strands

open SimpleGraph
open scoped Classical

variable {V I : Type*} {G B K H : SimpleGraph V} {T : Set V} {x z a b : V} {i : ℕ}

def area (B : SimpleGraph V) (T : Set V) := {u | ∃ t ∈ T, B.Reachable t u}

lemma within_area (B : SimpleGraph V) : T ⊆ area B T :=
  fun _ h ↦ ⟨_, h, Reachable.rfl⟩

lemma area_step (h : a ∈ area B T) (e : B.Adj a b) : b ∈ area B T := by
  obtain ⟨t, ht, hr⟩ := h
  exact ⟨t, ht, hr.trans e.reachable⟩

lemma Trace.closed (p : Trace G B K x i z H T) (h : a ∈ area B T) (e : H.Adj a b) :
    b ∈ area B T := by
  by_contra hn
  have hb : b ∉ T := fun ht ↦ hn (within_area B ht)
  have he : a ∈ B.neighborSet b := by rw [← p.original hb]; exact e.symm
  exact hn (area_step h (Adj.symm he))

lemma area_size [Finite V] {U : Set V} (hs : T ⊆ U) {n : ℕ}
    (small : ∀ t ∈ U, {w | B.Reachable t w}.ncard ≤ n) :
    (area B T).ncard ≤ T.ncard * n := by
  let := Fintype.ofFinite T
  have sub : area B T ⊆ ⋃ t : T, {w | B.Reachable t.val w} := by
    rintro u ⟨t, ht, hr⟩
    exact Set.mem_iUnion.mpr ⟨⟨t, ht⟩, hr⟩
  refine (Set.ncard_le_ncard sub).trans ((Set.ncard_iUnion_le_of_fintype _).trans ?_)
  exact (Finset.sum_le_sum (s := Finset.univ)
    (fun t : T ↦ fun _ ↦ small _ (hs t.property))).trans (by simp)

variable {R : I → Set V} {F : I → SimpleGraph V}

noncomputable def localGraph (B : SimpleGraph V) (R : I → Set V) (F : I → SimpleGraph V)
    (u : V) := if h : ∃ k, u ∈ R k then F h.choose else B

lemma equal_at (h : Pairwise fun i j ↦ Disjoint (R i) (R j)) {k} (hu : a ∈ R k) :
    localGraph B R F a = F k := by
  have he : ∃ j, a ∈ R j := ⟨k, hu⟩
  have eq : he.choose = k := Classical.byContradiction fun hn ↦
    Set.disjoint_left.mp (h hn) he.choose_spec hu
  rw [localGraph, dite_eq_left he, eq]

lemma outside (h : ¬∃ k, a ∈ R k) : localGraph B R F a = B := by simp [localGraph, h]

lemma agrees (dis : Pairwise fun i j ↦ Disjoint (R i) (R j))
    (old : ∀ i, ∀ u ∈ R i, ∀ v, B.Adj u v → v ∈ R i)
    (new : ∀ i, ∀ u ∈ R i, ∀ v, (F i).Adj u v → v ∈ R i) :
    ConstantAlong (localGraph B R F) := by
  intro u v e
  by_cases hu : ∃ k, u ∈ R k
  · obtain ⟨k, hk⟩ := hu
    rw [equal_at dis hk] at e ⊢
    exact (equal_at dis (new _ _ hk _ e)).symm
  rw [outside hu] at e ⊢
  exact (outside (fun ⟨k, hv⟩ ↦ hu ⟨k, old _ _ hv _ e.symm⟩)).symm

end Chvatal.Strands
