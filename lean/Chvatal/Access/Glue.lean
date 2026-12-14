import Chvatal.Access.Side

/-!
# Gluing across a tight cut

The selected edges at the contracted terminal of the first solution
are prescribed in the second solution. On deleting the original
prescribed terminal, all selected ends on the far side still have
a common color. We may therefore use this color at the contracted
terminal when applying connectivity on the near side.
-/

namespace Chvatal.Access.Network

open scoped Classical

variable {V E : Type*} {N : Network V E} {A : Set V} {y z : V} {B S T : Set E}

lemma selected_inc (hz : z ∉ A)
    (ht : T ⊆ N.touches Aᶜ) (eq : S ∩ N.cut A = T ∩ N.cut A)
    (x : V) (hx : x ∈ A) :
    (S ∪ T) ∩ N.inc x = S ∩ (N.side A z).inc x := by
  rw [N.side_inc hz hx]
  ext e
  constructor
  · rintro ⟨he | he, hi⟩
    · exact ⟨he, hi⟩
    have hc : e ∈ T ∩ N.cut A := ⟨he, ⟨hi.1, x, hi.2, hx⟩, ht he⟩
    rw [← eq] at hc
    exact ⟨hc.1, hi⟩
  · exact fun h ↦ ⟨.inl h.1, h.2⟩

lemma trace_cut (hz : z ∉ A) (hs : S ⊆ N.touches A)
    {e : E} (he : e ∈ S) {x : V} (hx : x ∈ N.ends e) (ha : x ∉ A) :
    e ∈ S ∩ (N.side A z).inc z := by
  rw [N.side_cut hz]
  exact ⟨he, hs he, (hs he).1, x, hx, ha⟩

lemma glued_colors (hy : y ∈ A) (hz : z ∉ A) (hzt : z ∈ N.term)
    (h : (N.side A z).Solution y B S)
    (g : (N.side Aᶜ y).Solution y (S ∩ (N.side A z).inc z) T)
    (c : V → Bool) (hc : N.Respects (S ∪ T) y c) :
    Same c (N.targets y B) := by
  let L := N.side A z
  let R := N.side Aᶜ y
  let D := S ∩ L.inc z
  have hy' : y ∉ Aᶜ := fun e ↦ e hy
  have hne : z ≠ y := fun eq ↦ hz (eq.symm ▸ hy)
  have hcR : R.Respects T y c := by
    intro e he hn u hu v hv
    have old (x) (hx : x ∈ R.ends e) : x ∈ N.ends e := by
      obtain ⟨w, hw, rfl⟩ := hx
      by_cases hw' : w ∈ Aᶜ
      · simpa [collapse, hw'] using hw
      · exact (hn ⟨w, hw, by simp [collapse, hw']⟩).elim
    have no : y ∉ N.ends e := fun a ↦ hn ⟨y, a, by simp [collapse, hy']⟩
    exact hc e (.inr he) no _ (old _ hu) _ (old _ hv)
  have hR (x) (hx : x ∈ R.targets y D) : c x = c z :=
    g.connected c hcR _ hx _ ⟨hne, .inl (.inr ⟨hzt, hz⟩)⟩
  let d (u) := if u ∈ A then c u else c z
  have agree (e) (he : e ∈ S) (x) (hx : x ∈ N.ends e) :
      d (collapse A z x) = c x := by
    by_cases ha : x ∈ A
    · simp [collapse, ha, d]
    have hn : x ≠ y := fun eq ↦ ha (eq.symm ▸ hy)
    have ht : x ∈ R.targets y D :=
      ⟨hn, .inr ⟨e, trace_cut hz h.sub he hx ha, (side_mem hy' (show x ∈ Aᶜ from ha)).mpr hx⟩⟩
    simpa [collapse, d, ha, hz] using (hR x ht).symm
  have hcL : L.Respects S y d := by
    rintro e he hn u ⟨a, ha, rfl⟩ v ⟨b, hb, rfl⟩
    rw [agree e he a ha, agree e he b hb]
    exact hc e (.inl he) (fun h ↦ hn ((side_mem hz hy).mpr h)) a ha b hb
  have same (x) (hx : x ∈ N.targets y B) : c x = c z := by
    by_cases ha : x ∈ A
    · have ht : x ∈ L.targets y B := by
        refine ⟨hx.1, hx.2.imp (fun h ↦ .inr ⟨h, ha⟩) ?_⟩
        rintro ⟨e, he, hu⟩
        exact ⟨e, he, (side_mem hz ha).mpr hu⟩
      have h' := h.connected d hcL _ ht z ⟨hne, .inl (.inl rfl)⟩
      simpa [d, ha, hz] using h'
    have ht : x ∈ R.targets y D := by
      refine ⟨hx.1, hx.2.imp (fun h ↦ .inr ⟨h, ha⟩) ?_⟩
      rintro ⟨e, he, hu⟩
      have he' : e ∈ S ∩ L.inc y := h.prescribed.symm ▸ he
      exact ⟨e, trace_cut hz h.sub he'.1 hu ha, (side_mem hy' (show x ∈ Aᶜ from ha)).mpr hu⟩
    exact hR _ ht
  exact fun a ha b hb ↦ (same a ha).trans (same b hb).symm

theorem glue (hy : y ∈ A) (hz : z ∉ A) (hzt : z ∈ N.term)
    (h : (N.side A z).Solution y B S)
    (g : (N.side Aᶜ y).Solution y (S ∩ (N.side A z).inc z) T) :
    N.Solution y B (S ∪ T) := by
  have hy' : y ∉ Aᶜ := fun e ↦ e hy
  have he := g.prescribed
  rw [N.side_cut hy', N.cut_compl, N.side_cut hz] at he
  have hl := selected_inc hz g.sub he.symm
  have hs : S ⊆ N.touches Aᶜᶜ := by rw [compl_compl]; exact h.sub
  have he' : T ∩ N.cut Aᶜ = S ∩ N.cut Aᶜ := by rw [N.cut_compl]; exact he
  have hr (x) (hx : x ∈ Aᶜ) : (S ∪ T) ∩ N.inc x = T ∩ (N.side Aᶜ y).inc x := by
    rw [Set.union_comm]
    exact selected_inc hy' hs he' x hx
  refine ⟨?_, (hl y hy).trans h.prescribed, ?_, ?_, glued_colors hy hz hzt h g⟩
  · exact Set.union_subset (fun _ hm ↦ (h.sub hm).1) (fun _ hm ↦ (g.sub hm).1)
  · intro x hx
    by_cases ha : x ∈ A
    · rw [hl _ ha]; exact h.cap x (.inr ⟨hx, ha⟩)
    rw [hr x ha]; exact g.cap x (.inr ⟨hx, ha⟩)
  · intro x hx
    by_cases ha : x ∈ A
    · rw [hl _ ha]; exact h.even x (mt (N.side_term hz ha).mp hx)
    rw [hr x ha]; exact g.even x (mt (N.side_term hy' ha).mp hx)

end Chvatal.Access.Network
