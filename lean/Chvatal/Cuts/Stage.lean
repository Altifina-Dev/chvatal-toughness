import Chvatal.Cuts.Demand
import Chvatal.Cuts.Transfer
import Chvatal.Groups.Stages

/-! # Preparing all matching tests at a fixed boundary size -/

namespace Chvatal.Cuts

open SimpleGraph Finset Join.Sample
open scoped Classical

variable {V : Type*} [Finite V] [DecidableEq V] {G T : SimpleGraph V}
    {r a k M : ℕ} {t θ : ℝ}

abbrev Tests (V : Type*) := Finset (Finset (V × V))

structure Defence (G T : SimpleGraph V) (r j L : ℕ) (θ : ℝ)
    (U R : Set V) (B : Tests V) : Prop where
  number : B.card ≤ L
  good : ∀ M ∈ B, LeafTest G R j M
  effect : 0 < j → ∀ (A : Finset V) (H : SimpleGraph V), T ≤ H → Preserves G H A →
    (∀ M ∈ B, θ * M.card ≤ ((retain M A).card : ℝ)) →
      ∀ Z Y, Slice H r Z Y → U ⊆ Y → θ * j ≤ (((R \ U) ∩ (Z ∪ Y)).ncard : ℝ)

lemma defend_internal {U : Set V} {j : ℕ} (ht : T.Connected)
    (hu : Eligible T r a U) (hn : ¬ Weak G id r j U)
    (hθ : 0 < θ) (hr : θ ≤ 1) (hk : (2/θ)^a * (2 + a * Real.log a) ≤ k) :
    ∃ B, Defence G T r j (1+k*a) θ U U B := by
  by_cases hj : 0 < j
  · have ha : 0 < a := hu.2.2 ▸ hu.2.1
    obtain ⟨B,hb,hg,he⟩ := internal_tests ht (hu.1.proper ht) hu.2.2 ha hn hj hθ hr hk
    exact ⟨B,hb.trans (Nat.le_add_left _ _),hg,
      fun _ A H hle hp hh Z Y hs hy ↦ (he A H hle hp hh Z Y hs hy).elim⟩
  · exact ⟨∅,by simp,by simp,fun h ↦ (hj h).elim⟩

lemma defend_external {I : Type*} {D : I → Set V} {l : I → ℕ}
    (S : Outside.Selection G D l 1 M) (i : I) (r a k : ℕ) (θ : ℝ) :
    Defence G T r (l i) (1+k*a) θ (D i) (D i ∪ External.extra S i)
      {External.bundle S i} := by
  refine ⟨by simp,?_,?_⟩
  · intro N hn
    rw [mem_singleton.mp hn]
    exact External.good S i
  · intro _ A H _ hp hh Z Y hs hy
    have hh' := hh _ (mem_singleton_self _)
    rw [(External.good S i).size] at hh'
    exact hh'.trans (Nat.cast_le.mpr (External.reached S i hp hs hy))

theorem prepare (ht : T.Connected) (hs : Supply G r t)
    (hθ : 0 < θ) (hr : θ ≤ 1) (hk : (2/θ)^a * (2 + a * Real.log a) ≤ k)
    (F : Finset (Set V)) (hf : ∀ U ∈ F, Eligible T r a U)
    (hm : ∀ v, #{U ∈ F | v ∈ U} ≤ M) :
    ∃ (R : Set V → Set V) (B : Set V → Tests V),
      (∀ U ∈ F, U ⊆ R U ∧ (R U).ncard ≤ 4*r*a ∧
        Defence G T r (demand t U) (1+k*a) θ U (R U) (B U)) ∧
      ∀ v, #{U ∈ F | v ∈ R U} ≤ 2*M := by
  let W := {U ∈ F | Weak G id r (demand t U) U}
  have hw : ∀ v, {i : W | v ∈ i.val}.ncard ≤ M := by
    intro v
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
    have hi : Subtype.val '' {i : W | v ∈ i.val} ⊆ (↑{U ∈ F | v ∈ U} : Set (Set V)) := by
      rintro _ ⟨i,hi,rfl⟩
      exact mem_filter.mpr ⟨(mem_filter.mp i.property).1,hi⟩
    exact (Set.ncard_le_ncard hi).trans (by rw [Set.ncard_coe_finset]; exact hm v)
  obtain ⟨S⟩ := allocation (U := fun i : W ↦ i.val) hs
    (fun i ↦ (mem_filter.mp i.property).2) hw
  let E (U : Set V) := if h : U ∈ W then External.extra S ⟨U,h⟩ else ∅
  let R (U : Set V) := U ∪ E U
  have hd : ∀ U, ∃ B, U ∈ F → Defence G T r (demand t U) (1+k*a) θ U (R U) B := by
    intro U
    by_cases h : U ∈ W
    · simp only [R,E,dite_eq_left h]
      exact ⟨_,fun _ ↦ defend_external S ⟨U,h⟩ r a k θ⟩
    by_cases hu : U ∈ F
    · have hnot : ¬ Weak G id r (demand t U) U := fun e ↦ h (mem_filter.mpr ⟨hu,e⟩)
      obtain ⟨B,hb⟩ := defend_internal ht (hf U hu) hnot hθ hr hk
      exact ⟨B,fun _ ↦ by simpa only [R,E,dite_eq_right h,Set.union_empty] using hb⟩
    exact ⟨∅,fun e ↦ (hu e).elim⟩
  choose B hb using hd
  refine ⟨R,B,fun U hu ↦ ⟨Set.subset_union_left,?_,hb U hu⟩,?_⟩
  · have he : (E U).ncard ≤ U.ncard := by
      by_cases h : U ∈ W
      · simp only [E,dite_eq_left h,External.extra,Set.ncard_range_of_injective
          (S.distinct ⟨U,h⟩), Nat.card_fin]
        exact demand_le hs.1 hs.2.1 U
      · simp [E,h]
    have hu' := hf U hu
    have hsize := size_le_cost ht (hu'.1.proper ht) (fun C ↦ (hu'.1 C).1)
    rw [hu'.2.2] at hsize
    apply (Set.ncard_union_le _ _).trans
    nlinarith
  · intro v
    let L := {i | S.outside i = v}
    have hi : (↑{U ∈ F | v ∈ E U} : Set (Set V)) ⊆ (fun i ↦ i.fst.val) '' L := by
      intro U hu
      have hv := (mem_filter.mp hu).2
      by_cases h : U ∈ W
      · simp only [E,dite_eq_left h,External.extra] at hv
        obtain ⟨j,hj⟩ := hv
        exact ⟨⟨⟨U,h⟩,j⟩,hj,rfl⟩
      · simp [E,h] at hv
    have hcard := (Set.ncard_le_ncard hi).trans ((Set.ncard_image_le).trans (S.total v))
    rw [Set.ncard_coe_finset] at hcard
    have hj : {U ∈ F | v ∈ R U} ⊆ {U ∈ F | v ∈ U} ∪ {U ∈ F | v ∈ E U} := by
      intro U hu
      obtain ⟨hu,hh⟩ := mem_filter.mp hu
      rcases hh with hh | hh
      · exact mem_union.mpr (.inl (mem_filter.mpr ⟨hu,hh⟩))
      · exact mem_union.mpr (.inr (mem_filter.mpr ⟨hu,hh⟩))
    rw [two_mul]
    refine le_trans (le_of_eq ?_) ((card_le_card hj).trans
      ((card_union_le _ _).trans (Nat.add_le_add (hm v) hcard)))
    congr 1
    ext D
    simp only [mem_filter]

end Chvatal.Cuts
