import Chvatal.Toughness
import Chvatal.TutteCut
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Power bounds on the components after deletion

The set B indexes the counted components. All components outside it
must be largest, and at most one can be outside. This convention covers
the empty deletion graph and ties without making an arbitrary choice.
-/

namespace Chvatal

open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Finite V] {G : SimpleGraph V} {d c : ℝ}

def ExceptLargest (B : Set G.ConnectedComponent) : Prop :=
  Bᶜ.ncard ≤ 1 ∧ ∀ C ∉ B, ∀ D : G.ConnectedComponent, D.supp.ncard ≤ C.supp.ncard

def Power (G : SimpleGraph V) (d c : ℝ) : Prop :=
  ∀ S : Set V, ∃ B : Set (G.induce Sᶜ).ConnectedComponent,
    ExceptLargest B ∧ ∑ C ∈ B.toFinite.toFinset, (C.supp.ncard : ℝ)^d ≤ c * S.ncard

theorem Power.tough (h : Power G 0 (1/4)) : Tough G 2 := by
  apply tough_two_of_component_bound
  intro S
  obtain ⟨B,hb,hc⟩ := h S
  have he : (B.toFinite.toFinset.card : ℝ) ≤ 1/4 * S.ncard := by simpa using hc
  rw [← Set.ncard_eq_toFinset_card] at he
  have hn : (4 : ℝ) * B.ncard ≤ S.ncard := by linarith
  have hn' : 4 * B.ncard ≤ S.ncard := by exact_mod_cast hn
  have := B.ncard_add_ncard_compl
  have := hb.1
  omega

namespace Cuts

noncomputable def together (B : Set G.ConnectedComponent) := ⋃ C ∈ B, C.supp

omit [Finite V] in
lemma mem_together {B : Set G.ConnectedComponent} {x : V} :
    x ∈ together B ↔ G.connectedComponentMk x ∈ B := by
  simp [together, ConnectedComponent.mem_supp_iff]

lemma card_together (B : Set G.ConnectedComponent) :
    (together B).ncard = ∑ C ∈ B.toFinite.toFinset, C.supp.ncard := by
  have hd : B.PairwiseDisjoint (fun C ↦ C.supp) := by
    intro C _ D _ hne
    exact Set.disjoint_left.mpr fun _ hc hd ↦ hne (ConnectedComponent.eq_of_common_vertex hc hd)
  rw [together, B.toFinite.ncard_biUnion (fun _ _ ↦ Set.toFinite _) hd,
    finsum_mem_eq_finite_toFinset_sum _ B.toFinite]

/-- The order of the union of any counted components of order at most M. -/
theorem mass {B D : Set G.ConnectedComponent} {M t : ℝ} (hd : d ≤ 1) (hm : 0 ≤ M)
    (hs : D ⊆ B) (hsize : ∀ C ∈ D, (C.supp.ncard : ℝ) ≤ M)
    (h : ∑ C ∈ B.toFinite.toFinset, (C.supp.ncard : ℝ)^d ≤ t) :
    ((together D).ncard : ℝ) ≤ t * M^(1-d) := by
  have he (C : G.ConnectedComponent) (hc : C ∈ D.toFinite.toFinset) :
      (C.supp.ncard : ℝ) ≤ (C.supp.ncard : ℝ)^d * M^(1-d) := by
    have hp : (0 : ℝ) < C.supp.ncard := by
      exact_mod_cast (Set.ncard_pos (s := C.supp)).mpr C.nonempty_supp
    have hu := hsize C (by simpa using hc)
    have hw := Real.rpow_le_rpow hp.le hu (sub_nonneg.mpr hd)
    apply le_trans _ (mul_le_mul_of_nonneg_left hw (Real.rpow_nonneg hp.le d))
    rw [← Real.rpow_add hp, add_sub_cancel, Real.rpow_one]
  rw [card_together, Nat.cast_sum]
  apply (sum_le_sum he).trans
  rw [← sum_mul]
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hm _)
  apply le_trans _ h
  apply sum_le_sum_of_subset_of_nonneg
  · intro C hc
    simp only [Set.Finite.mem_toFinset] at hc ⊢
    exact hs hc
  · intro C _ _
    exact Real.rpow_nonneg (Nat.cast_nonneg _) _

/-- Either all vertices of Y lie in the small counted components, or
one component meeting Y is largest. In that case everything outside it
is small and counted. Here N is the order before deleting s vertices. -/
theorem mass_lower {B : Set G.ConnectedComponent} (hb : ExceptLargest B)
    {Y : Set V} {N s : ℕ} (hn : Nat.card V + s = N)
    {δ M : ℝ} (hδ : 0 ≤ δ) (h1 : δ ≤ 1)
    (hy : ∀ C : G.ConnectedComponent, (C.supp ∩ Y).Nonempty →
      (C.supp.ncard : ℝ) ≤ M ∧ (C.supp.ncard : ℝ) ≤ (1-δ)*N) :
    δ * Y.ncard ≤ s + ((together {C ∈ B | (C.supp.ncard : ℝ) ≤ M}).ncard : ℝ) := by
  let D := {C ∈ B | (C.supp.ncard : ℝ) ≤ M}
  by_cases hs : Y ⊆ together D
  · have hh : (Y.ncard : ℝ) ≤ (together D).ncard := by exact_mod_cast Set.ncard_le_ncard hs
    exact (mul_le_of_le_one_left (by positivity) h1).trans
      (hh.trans (le_add_of_nonneg_left (Nat.cast_nonneg _)))
  obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp hs
  let C := G.connectedComponentMk x
  have hc := hy C ⟨x,rfl,hx⟩
  have hcb : C ∉ B := fun h ↦ hx' (mem_together.mpr ⟨h,hc.1⟩)
  have he : Set.univ ⊆ C.supp ∪ together D := by
    intro y _
    let E := G.connectedComponentMk y
    by_cases h : E ∈ B
    · have hsize : (E.supp.ncard : ℝ) ≤ (C.supp.ncard : ℝ) :=
        Nat.cast_le.mpr (hb.2 C hcb E)
      exact .inr (mem_together.mpr ⟨h,hsize.trans hc.1⟩)
    · have heq : E = C := (Set.ncard_le_one_iff_subsingleton.mp hb.1) h hcb
      exact .inl ((C.mem_supp_iff y).mpr heq)
  have he' := (Set.ncard_le_ncard he).trans (Set.ncard_union_le _ _)
  rw [Set.ncard_univ] at he'
  have hn' : (N : ℝ) ≤ C.supp.ncard + (together D).ncard + (s : ℝ) := by
    exact_mod_cast (show N ≤ C.supp.ncard + (together D).ncard + s by omega)
  have hyn : (Y.ncard : ℝ) ≤ N := by
    exact_mod_cast (show Y.ncard ≤ N by have := Set.ncard_le_card Y; omega)
  apply (mul_le_mul_of_nonneg_left hyn hδ).trans
  change _ ≤ (s : ℝ) + (together D).ncard
  linarith only [hn',hc.2]

omit [Finite V] in
/-- Deleting the external neighborhood isolates each component of Y,
without losing any vertex of Y. -/
theorem order_after_delete {S Y : Set V} (hs : S = neighbors G Y \ Y)
    {C : (G.induce Sᶜ).ConnectedComponent}
    (hc : (C.supp ∩ Subtype.val ⁻¹' Y).Nonempty) :
    ∃ D : (G.induce Y).ConnectedComponent, C.supp.ncard = D.supp.ncard := by
  have hy : Y ⊆ Sᶜ := fun x hx (h : x ∈ S) ↦
    (show x ∈ neighbors G Y \ Y by rwa [← hs]).2 hx
  let f : G.induce Y →g G.induce Sᶜ :=
    ⟨fun x ↦ ⟨x.val,hy x.property⟩,fun e ↦ e⟩
  have hi : Function.Injective f := fun _ _ e ↦ Subtype.ext
    (congrArg (fun z : ↥(Sᶜ) ↦ z.val) e)
  obtain ⟨x,hx,hxy⟩ := hc
  let D := (G.induce Y).connectedComponentMk ⟨x.val,hxy⟩
  have he : D.map f = C := (C.mem_supp_iff x).mp hx
  have hd : (D.map f).supp = f '' D.supp := by
    apply supp_map_eq_of_closed
    intro u hu v e
    have hv : v.val ∈ Y := by
      by_contra hn
      apply v.property
      apply (Set.ext_iff.mp hs v.val).mpr
      exact ⟨⟨u.val,u.property,e⟩,hn⟩
    exact ⟨⟨v.val,hv⟩,(D.mem_supp_congr_adj
      (show (G.induce Y).Adj u ⟨v.val,hv⟩ from e)).mp hu,rfl⟩
  exact ⟨D, by rw [← he, hd, hi.injOn.ncard_image]⟩

/-- The expansion estimate before substituting the admissible order
bound 2Bbr. The deficit δ from the full order is 1/(2B). -/
theorem power_expansion (h : Power G d c) (hd : d ≤ 1) {δ M : ℝ} (hm : 0 ≤ M)
    (hδ : 0 ≤ δ) (h1 : δ ≤ 1) (Y : Set V)
    (hy : ∀ D : (G.induce Y).ConnectedComponent,
      (D.supp.ncard : ℝ) ≤ M ∧ (D.supp.ncard : ℝ) ≤ (1-δ)*Nat.card V) :
    δ * Y.ncard ≤ (1 + c * M^(1-d)) * (neighbors G Y \ Y).ncard := by
  let S := neighbors G Y \ Y
  let Z : Set ↥(Sᶜ) := Subtype.val ⁻¹' Y
  have he : Z.ncard = Y.ncard := by
    refine Set.ncard_preimage_of_injective_subset_range Subtype.val_injective ?_
    intro x hx
    exact ⟨⟨x,fun hs ↦ hs.2 hx⟩,rfl⟩
  obtain ⟨B,hb,hc⟩ := h S
  have hn : Nat.card ↥(Sᶜ) + S.ncard = Nat.card V := by
    rw [Nat.card_coe_set_eq, Set.ncard_compl_add_ncard]
  have hl := mass_lower (Y := Z) (M := M) hb hn hδ h1 (by
    intro C hC
    obtain ⟨D,hD⟩ := order_after_delete (G := G) (Y := Y) (S := S) rfl hC
    rw [hD]
    exact hy D)
  rw [he] at hl
  have ht := mass (D := {C ∈ B | (C.supp.ncard : ℝ) ≤ M}) hd hm
    (fun _ hx ↦ hx.1) (fun _ hx ↦ hx.2) hc
  change _ ≤ (1 + c * M^(1-d)) * (S.ncard : ℝ)
  exact hl.trans ((add_le_add le_rfl ht).trans_eq (by ring))

end Cuts

end Chvatal
