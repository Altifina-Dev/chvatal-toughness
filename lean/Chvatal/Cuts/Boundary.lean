import Chvatal.Cuts.Coloring
import Chvatal.Cuts.Power
import Chvatal.Groups.Packing

/-!
# Boundary edges and the pieces of a deleted graph

Edges crossing a set are oriented from its inside. This gives a
parameter which is additive on disjoint, mutually anticomplete sets.
-/

namespace Chvatal.Cuts

open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {T : SimpleGraph V} {U W : Set V}

def boundary (T : SimpleGraph V) (U : Set V) : Set (V × V) :=
  {p | p.1 ∈ U ∧ p.2 ∉ U ∧ T.Adj p.1 p.2}

noncomputable def cost (T : SimpleGraph V) (U : Set V) := (boundary T U).ncard

lemma outside_eq : neighbors T U \ U = Prod.snd '' boundary T U := by
  ext y
  constructor
  · rintro ⟨⟨x,hx,e⟩,hy⟩
    exact ⟨(x,y),⟨hx,hy,e⟩,rfl⟩
  · rintro ⟨⟨x,z⟩,⟨hx,hy,e⟩,rfl⟩
    exact ⟨⟨x,hx,e⟩,hy⟩

lemma boundary_nonempty (h : T.Connected) (hu : U.Nonempty) (hproper : U ≠ Set.univ) :
    (boundary T U).Nonempty := by
  by_contra hn
  obtain ⟨x,hx⟩ := hu
  apply hproper
  refine Set.eq_univ_of_forall (fun y ↦ mem_of_closed ?_ hx (h x y))
  intro u hu v e
  by_contra hv
  exact hn ⟨(u,v),hu,hv,e⟩

def Apart (T : SimpleGraph V) (U W : Set V) :=
  Disjoint U W ∧ ∀ x ∈ U, ∀ y ∈ W, ¬ T.Adj x y

lemma Apart.symm (h : Apart T U W) : Apart T W U :=
  ⟨h.1.symm,fun _ hy _ hx e ↦ h.2 _ hx _ hy e.symm⟩

lemma Apart.union {D : Set V} (h : Apart T U D) (hw : Apart T W D) :
    Apart T (U ∪ W) D := by
  refine ⟨Set.disjoint_union_left.mpr ⟨h.1,hw.1⟩,?_⟩
  rintro x (hx|hx)
  · exact h.2 _ hx
  · exact hw.2 _ hx

def Blocks (T : SimpleGraph V) (S : Finset (Set V)) :=
  ∀ U ∈ S, ∀ W ∈ S, U ≠ W → Apart T U W

def bag (S : Finset (Set V)) := ⋃ U ∈ S, U

variable {S : Finset (Set V)} [Finite V]

omit [Finite V] in
lemma Blocks.mono {L : Finset (Set V)} (h : Blocks T S) (hl : L ⊆ S) : Blocks T L :=
  fun U hu W hw ↦ h U (hl hu) W (hl hw)

omit [Finite V] in
lemma apart_bag (h : ∀ W ∈ S, Apart T U W) : Apart T U (bag S) := by
  constructor
  · apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨W,hw⟩ := Set.mem_iUnion.mp hy
    obtain ⟨hw,hx'⟩ := Set.mem_iUnion.mp hw
    exact Set.disjoint_left.mp (h W hw).1 hx hx'
  · intro x hx y hy
    obtain ⟨W,hw⟩ := Set.mem_iUnion.mp hy
    obtain ⟨hw,hy'⟩ := Set.mem_iUnion.mp hw
    exact (h W hw).2 x hx y hy'

lemma Apart.add (h : Apart T U W) : cost T (U ∪ W) = cost T U + cost T W := by
  have he : boundary T (U ∪ W) = boundary T U ∪ boundary T W := by
    ext p
    constructor
    · rintro ⟨(hx|hx),hy,e⟩
      · exact .inl ⟨hx,fun he ↦ hy (.inl he),e⟩
      · exact .inr ⟨hx,fun he ↦ hy (.inr he),e⟩
    · rintro (⟨hx,hy,e⟩|⟨hx,hy,e⟩)
      · exact ⟨.inl hx,fun he ↦ he.elim hy (fun hw ↦ h.2 _ hx _ hw e),e⟩
      · exact ⟨.inr hx,fun he ↦ he.elim (fun hu ↦ h.symm.2 _ hx _ hu e) hy,e⟩
  have hd : Disjoint (boundary T U) (boundary T W) :=
    Set.disjoint_left.mpr fun _ hu hw ↦ Set.disjoint_left.mp h.1 hu.1 hw.1
  unfold cost
  rw [he,Set.ncard_union_eq hd]

lemma Blocks.cost_bag (h : Blocks T S) : cost T (bag S) = ∑ U ∈ S, cost T U := by
  induction S using Finset.induction_on with
  | empty => simp [bag,cost,boundary]
  | @insert U S hu ih =>
    have hh : Apart T U (bag S) := apart_bag fun W hw ↦
      h _ (mem_insert_self _ _) W (mem_insert_of_mem hw) (fun e ↦ hu (e.symm ▸ hw))
    have he : bag (insert U S) = U ∪ bag S := by rw [bag,Finset.set_biUnion_insert]; rfl
    rw [he,hh.add,ih (h.mono (subset_insert _ _)),sum_insert hu]

lemma Blocks.size_bag (h : Blocks T S) : (bag S).ncard = ∑ U ∈ S, U.ncard :=
  Groups.union_size S fun _ hu _ hw hn ↦ (h _ hu _ hw hn).1

lemma cost_upper {Δ : ℕ} (ht : ∀ x, (T.neighborSet x).ncard ≤ Δ)
    {Z : Set V} (hz : ∀ x ∈ U, ∀ y ∉ U, T.Adj x y → y ∈ Z) :
    cost T U ≤ Δ * Z.ncard := by
  let F (z : V) := (fun x ↦ (x,z)) '' T.neighborSet z
  have hs : boundary T U ⊆ ⋃ z ∈ Z.toFinite.toFinset, F z := by
    rintro ⟨x,y⟩ ⟨hx,hy,e⟩
    refine Set.mem_iUnion.mpr ⟨y,Set.mem_iUnion.mpr ⟨?_,x,e.symm,rfl⟩⟩
    simpa using hz x hx y hy e
  apply (Set.ncard_le_ncard hs).trans
  apply (set_ncard_biUnion_le _ _).trans
  have hh (z : V) (_ : z ∈ Z.toFinite.toFinset) : (F z).ncard ≤ Δ :=
    (Set.ncard_image_le).trans (ht z)
  have := sum_le_card_nsmul _ _ _ hh
  rwa [smul_eq_mul, ← Set.ncard_eq_toFinset_card, mul_comm Z.ncard] at this

end Chvatal.Cuts
