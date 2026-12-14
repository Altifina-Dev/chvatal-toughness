import Chvatal.Cells.Transport

/-!
# The hypotheses of the collector on each module

The local mark graph uses the image of the nested mark inclusion.
Carry power and expansion across the induced isomorphism. The color
classes supply the private set and the separate connector lists.
-/

noncomputable section

namespace Chvatal.Modules.Construction

open Finset SimpleGraph Join.Sample
open scoped Classical

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {d k C t f q : ℕ} {γ ξ c : ℝ} (D : Construction G d k C t f q γ ξ c)

def size (i : ↥D.layout.modules) := width f C (D.module_sparse i).choose

theorem universal (i : ↥D.layout.modules) :
    Cells.Universal (G.induce i.val) f (D.size i ^ C) γ :=
  Assembly.universal (D.module_sparse i).choose_spec.2.2.2

theorem inModule_disjoint (i : ↥D.layout.modules) {X Y : Finset V}
    (h : Disjoint X Y) :
    Disjoint (↑(D.layout.inModule i X) : Set (Vertices D.layout.modules i))
      (↑(D.layout.inModule i Y) : Set (Vertices D.layout.modules i)) :=
  Set.disjoint_left.mpr fun _ hx hy =>
    Finset.disjoint_left.mp h (mem_filter.mp hx).2 (mem_filter.mp hy).2

theorem module_quota (i : ↥D.layout.modules) (j : Small d) :
    Cells.Quota (D.layout.moduleGraph i) f k (↑(D.layout.inModule i (D.colors (small j)))) := by
  intro x
  have hh := D.module_degrees i x j
  rw [Join.offers_card,Set.inter_comm] at hh
  exact hh

theorem moduleData (i : ↥D.layout.modules)
    (hs : Cells.moduleScale (D.size i) ^ 100 ≤ D.size i ^ C) :
    Cells.ModuleData (D.layout.moduleGraph i) (G.induce i.val)
      (↑(D.layout.inModule i D.layout.marks)) (↑(D.layout.inModule i (D.colors (named 5))))
      (↑(D.layout.inModule i D.connectors)) d k (Cells.moduleScale (D.size i)) f q γ c := by
  let R : Set (Vertices D.layout.modules i) := ↑(D.layout.inModule i D.layout.marks)
  have he : Set.range (D.layout.markMap i) = R := by
    unfold R
    rw [← D.layout.mark_image]
    ext x
    exact mem_scope.symm
  obtain ⟨e⟩ := Assembly.image_iso (H := G.induce i.val) _ _ he
  refine ⟨(D.module_factor i).1,(D.module_factor i).2,?_,?_,?_,
    D.module_quota i (.inl 5),?_,?_,Assembly.power_iso e (D.mark_power i),?_⟩
  · exact D.inModule_disjoint i (D.connectors_disjoint (i := .marks) (by intro j; nofun))
  · have hm : Disjoint D.layout.marks (D.colors (named 5)) :=
      D.regions (show Region.marks ≠ namedRegion d 5 by nofun)
    have hc : Disjoint (D.colors (named 5)) D.connectors :=
      D.connectors_disjoint (i := namedRegion d 5) (by
        intro j
        simp [namedRegion,connectorRegion,named,connector,small])
    exact Set.disjoint_union_left.mpr ⟨D.inModule_disjoint i hm,D.inModule_disjoint i hc.symm⟩
  · intro x
    have hh := D.mark_degrees i x
    rw [Join.offers_card,Set.inter_comm] at hh
    exact hh
  · refine ⟨fun j => ↑(D.layout.inModule i (D.colors (connector j))),?_,?_,
      fun j => D.module_quota i (.inr j)⟩
    · exact fun _ _ h => D.inModule_disjoint i (D.connector_parts h)
    · ext x
      simp [Layout.inModule,connectors]
  · exact fun H hH hd X hX => D.universal i H hH hd X (hX.trans hs)
  · apply Assembly.expansion_iso e
    intro I hI
    have hh := Assembly.expansion (D.mark_expansion i) I hI
    rw [coe_univ, Set.univ_inter] at hh
    exact hh

end Chvatal.Modules.Construction
