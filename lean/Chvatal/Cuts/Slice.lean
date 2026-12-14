import Chvatal.Cuts.Pieces

/-! # The classes of labels at a fixed scale -/

namespace Chvatal.Cuts

open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Finite V] {T H : SimpleGraph V} {U Y Z : Set V} {r : ℕ}

def Fits (V : Type*) (r k : ℕ) := k ≤ 2*r ∧ 2*k ≤ Nat.card V

omit [Finite V] in
lemma Fits.mono {m n : ℕ} (h : Fits V r n) (hm : m ≤ n) : Fits V r m :=
  ⟨hm.trans h.1,(Nat.mul_le_mul_left _ hm).trans h.2⟩

def Bounded (T : SimpleGraph V) (r : ℕ) (U : Set V) :=
  ∀ C : (T.induce U).ConnectedComponent, Fits V r C.supp.ncard

/-- All other components have size at most half the ambient order. -/
theorem omit_max (G : SimpleGraph V) :
    ∃ B : Set G.ConnectedComponent, ExceptLargest B ∧
      ∀ C ∈ B, 2 * C.supp.ncard ≤ Nat.card V := by
  let _ := Fintype.ofFinite G.ConnectedComponent
  by_cases hn : (univ : Finset G.ConnectedComponent).Nonempty
  · obtain ⟨M,_,hm⟩ := exists_max_image _ (fun C ↦ C.supp.ncard) hn
    refine ⟨{M}ᶜ, ⟨by simp,?_⟩,?_⟩
    · intro C hC D
      simp only [Set.mem_compl_iff,Set.mem_singleton_iff,not_not] at hC
      exact hC.symm ▸ hm D (mem_univ _)
    · intro C hC
      have hd : Disjoint C.supp M.supp :=
        Set.disjoint_left.mpr fun _ h h' ↦ hC (ConnectedComponent.eq_of_common_vertex h h')
      have ht := Set.ncard_le_card (C.supp ∪ M.supp)
      rw [Set.ncard_union_eq hd] at ht
      have := hm C (mem_univ _)
      omega
  · exact ⟨Set.univ,⟨by simp, fun _ h ↦ (h trivial).elim⟩,
      fun C _ ↦ (hn ⟨C,mem_univ _⟩).elim⟩

structure Slice (H : SimpleGraph V) (r : ℕ) (Z Y : Set V) : Prop where
  disjoint : Disjoint Y Z
  closed : ∀ x ∈ Y, ∀ y ∉ Y, H.Adj x y → y ∈ Z
  size : ∀ C : (H.induce Zᶜ).ConnectedComponent, (liftPart C ∩ Y).Nonempty →
    Fits V r C.supp.ncard

theorem slice_band {B : Set (H.induce Zᶜ).ConnectedComponent}
    (hb : ∀ C ∈ B, 2 * C.supp.ncard ≤ Nat.card ↥(Zᶜ)) (n : ℕ) :
    Slice H (2^n) Z (Subtype.val '' together (band B n)) := by
  constructor
  · exact Set.disjoint_left.mpr fun _ ⟨x,_,e⟩ h ↦ x.property (e.symm ▸ h)
  · rintro x ⟨u,hu,rfl⟩ y hy e
    by_contra hn
    let v : ↥(Zᶜ) := ⟨y,hn⟩
    have e' : (H.induce Zᶜ).Adj u v := e
    apply hy
    refine ⟨v, mem_together.mpr ?_,rfl⟩
    rw [← ConnectedComponent.sound e'.reachable]
    exact mem_together.mp hu
  · rintro C ⟨x,⟨u,hu,rfl⟩,⟨v,hv,he⟩⟩
    have eq : v = u := Subtype.ext he
    have hC : C ∈ band B n := by
      rw [← (C.mem_supp_iff u).mp hu, ← eq]
      exact mem_together.mp hv
    have hp := (Set.ncard_pos (s := C.supp)).mpr C.nonempty_supp
    exact ⟨(order_range hC hp.ne').2.le, (hb C hC.1).trans
      ((Nat.card_coe_set_eq _).trans_le (Set.ncard_le_card _))⟩

lemma Slice.bounded (h : Slice H r Z Y) (ht : T ≤ H) (hu : U ⊆ Y) :
    Bounded T r U := by
  have he (x : U) : x.val ∈ Zᶜ := fun e ↦ Set.disjoint_left.mp h.disjoint (hu x.property) e
  let f : T.induce U →g H.induce Zᶜ := ⟨fun x ↦ ⟨x.val,he x⟩,fun e ↦ ht e⟩
  have hf : Function.Injective f :=
    fun _ _ e ↦ Subtype.ext (congrArg (fun x : ↥(Zᶜ) ↦ x.val) e)
  intro C
  have hh (x : U) (hx : x ∈ C.supp) : f x ∈ (C.map f).supp := by
    rw [ConnectedComponent.mem_supp_iff] at hx ⊢
    rw [← hx,ConnectedComponent.map_mk]
  obtain ⟨x,hx⟩ := C.nonempty_supp
  exact (h.size (C.map f) ⟨x.val,⟨f x,hh x hx,rfl⟩,hu x.property⟩).mono
    (Set.ncard_le_ncard_of_injOn _ hh hf.injOn)

lemma Bounded.proper (h : Bounded T r U) (ht : T.Connected) :
    U ≠ Set.univ := by
  intro he
  subst U
  obtain ⟨v⟩ := ht.nonempty
  let f : T →g T.induce Set.univ := ⟨fun x ↦ ⟨x,trivial⟩,fun e ↦ e⟩
  let C := (T.induce Set.univ).connectedComponentMk (f v)
  have hc : C.supp = Set.univ := by
    refine Set.eq_univ_of_forall (fun x ↦ ?_)
    exact (C.mem_supp_iff x).mpr (ConnectedComponent.sound ((ht x.val v).map f))
  have hh := (h C).2
  rw [hc, Set.ncard_univ, Nat.card_coe_set_eq, Set.ncard_univ] at hh
  have hp := Nat.card_pos_iff.mpr (And.intro (show Nonempty V from ⟨v⟩) inferInstance)
  omega

lemma Slice.cost_bound {Δ : ℕ} (h : Slice H r Z Y) (ht : T ≤ H)
    (hdeg : ∀ x, (T.neighborSet x).ncard ≤ Δ) : cost T Y ≤ Δ * Z.ncard :=
  cost_upper hdeg fun x hx y hy e ↦ h.closed x hx y hy (ht e)

end Chvatal.Cuts
