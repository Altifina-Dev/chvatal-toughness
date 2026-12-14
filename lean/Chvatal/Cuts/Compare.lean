import Chvatal.Cuts.Power

/-!
# Comparing component sums

A componentwise injection cannot increase the sum of small component
weights when we pass from the larger graph to the smaller one. The
largest component omitted in the two sums may be different.
-/

namespace Chvatal

open SimpleGraph Finset
open scoped Classical

variable {V W : Type*} [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    {d c : ℝ}

namespace Cuts

lemma omit_one (hd : 0 ≤ d) {B : Set G.ConnectedComponent}
    (hb : Bᶜ.ncard ≤ 1) :
    ∃ D : Set G.ConnectedComponent, ExceptLargest D ∧
      ∑ C ∈ D.toFinite.toFinset, (C.supp.ncard : ℝ)^d ≤
      ∑ C ∈ B.toFinite.toFinset, (C.supp.ncard : ℝ)^d := by
  by_cases hn : Bᶜ.Nonempty
  swap
  · exact ⟨B,⟨hb,fun C hc ↦ (hn ⟨C,hc⟩).elim⟩,le_rfl⟩
  let _ := Fintype.ofFinite G.ConnectedComponent
  obtain ⟨a,ha⟩ := hn
  obtain ⟨m,_,hm⟩ := exists_max_image (univ : Finset G.ConnectedComponent)
    (fun C ↦ C.supp.ncard) ⟨a,mem_univ _⟩
  have he : Bᶜ = {a} := Set.eq_singleton_iff_unique_mem.mpr
    ⟨ha,fun _ h ↦ (Set.ncard_le_one_iff_subsingleton.mp hb) h ha⟩
  have hb' : B = {a}ᶜ := by rw [← he,compl_compl]
  refine ⟨{m}ᶜ, ⟨by simp,?_⟩,?_⟩
  · intro C hC D
    simp only [Set.mem_compl_iff,Set.mem_singleton_iff,not_not] at hC
    exact hC.symm ▸ hm D (mem_univ D)
  · let f (C : G.ConnectedComponent) := (C.supp.ncard : ℝ)^d
    have hu (x : G.ConnectedComponent) :
        ∑ C ∈ ({x}ᶜ : Set G.ConnectedComponent).toFinite.toFinset, f C + f x =
          ∑ C, f C := by
      have hh : ({x}ᶜ : Set G.ConnectedComponent).toFinite.toFinset = univ.erase x := by
        ext C
        simp
      rw [hh, sum_erase_add _ _ (mem_univ _)]
    have hl : f a ≤ f m :=
      Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr (hm a (mem_univ _))) hd
    rw [hb']
    linarith only [hu a,hu m,hl]

lemma compare (hd : 0 ≤ d)
    (f : G.ConnectedComponent → H.ConnectedComponent) (hi : Function.Injective f)
    (hs : ∀ C, C.supp.ncard ≤ (f C).supp.ncard)
    {B : Set H.ConnectedComponent} (hb : ExceptLargest B) :
    ∃ D : Set G.ConnectedComponent, ExceptLargest D ∧
      ∑ C ∈ D.toFinite.toFinset, (C.supp.ncard : ℝ)^d ≤
      ∑ C ∈ B.toFinite.toFinset, (C.supp.ncard : ℝ)^d := by
  let Z := f ⁻¹' B
  have hz : Zᶜ.ncard ≤ 1 := Set.ncard_le_one_iff_subsingleton.mpr
    fun _ h _ h' ↦ hi ((Set.ncard_le_one_iff_subsingleton.mp hb.1) h h')
  obtain ⟨D,hD,he⟩ := omit_one hd hz
  refine ⟨D,hD,he.trans ?_⟩
  have hsub : Z.toFinite.toFinset.image f ⊆ B.toFinite.toFinset := by
    intro x hx
    obtain ⟨C,hC,rfl⟩ := mem_image.mp hx
    simpa [Z] using hC
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub
    (fun _ _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _))
  rw [sum_image hi.injOn]
  exact sum_le_sum fun C _ ↦ Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr (hs C)) hd

theorem compare_hom (hd : 0 ≤ d) (f : G →g H) (hi : Function.Injective f)
    (hr : ∀ x y, H.Reachable (f x) (f y) → G.Reachable x y)
    {B : Set H.ConnectedComponent} (hb : ExceptLargest B) :
    ∃ D : Set G.ConnectedComponent, ExceptLargest D ∧
      ∑ C ∈ D.toFinite.toFinset, (C.supp.ncard : ℝ)^d ≤
      ∑ C ∈ B.toFinite.toFinset, (C.supp.ncard : ℝ)^d := by
  apply compare hd (ConnectedComponent.map f) _ _ hb
  · intro C D
    induction C, D using ConnectedComponent.ind₂ with
    | _ x y =>
      intro e
      exact ConnectedComponent.sound (hr x y (ConnectedComponent.exact e))
  · intro C
    refine Set.ncard_le_ncard_of_injOn f ?_ hi.injOn
    intro x hx
    rw [ConnectedComponent.mem_supp_iff] at hx ⊢
    rw [← hx,ConnectedComponent.map_mk]

end Cuts

end Chvatal
