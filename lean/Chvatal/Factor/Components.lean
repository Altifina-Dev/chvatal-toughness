import Chvatal.Factor.Count

/-!
# Components remaining in the gadget

Every odd component either contains a counted singleton or contains
a copy at an untouched vertex. Adjacent untouched vertices have all
their copies in the same component, by a path of length three.
-/

namespace Chvatal.Factor

open SimpleGraph TutteCut

variable {V : Type*} {G : SimpleGraph V} {f : ℕ} {S : Set (Node G f)}

abbrev remnant (S : Set (Node G f)) := graph (gadget G f) S
abbrev Rest (S : Set (Node G f)) := ↥((A S ∪ B S)ᶜ)

private lemma two_points {H : SimpleGraph V} (C : H.ConnectedComponent) {x y : V}
    (hx : x ∈ C.supp) (hxy : H.Adj x y)
    (hu : ∀ a ∈ C.supp, ∀ b c, H.Adj a b → H.Adj a c → b = c) :
    C.supp.ncard = 2 := by
  have hy := (C.mem_supp_congr_adj hxy).mp hx
  have hs : C.supp = {x, y} := by
    refine Set.Subset.antisymm ?_ (Set.insert_subset hx (Set.singleton_subset_iff.mpr hy))
    intro z hz
    refine mem_of_closed ?_ (Set.mem_insert _ _) (C.reachable_of_mem_supp hx hz)
    intro a ha b hb
    rcases (show a = x ∨ a = y from ha) with rfl | rfl
    · exact .inr (hu _ hx _ _ hb hxy)
    · exact .inl (hu _ hy _ _ hb hxy.symm)
  rw [hs, Set.ncard_pair hxy.ne]

def HasCopy (C : (remnant S).ConnectedComponent) : Prop :=
  ∃ x ∈ C.supp, ∃ (v : V) (i : Fin f), x.val = .inl (v, i)

private lemma at_most_one (C : (remnant S).ConnectedComponent) (h : ¬ HasCopy C) :
    ∀ x ∈ C.supp, ∀ y z, (remnant S).Adj x y → (remnant S).Adj x z → y = z := by
  have hd : ∀ x ∈ C.supp, ∃ d : G.Dart, x.val = .inr d := by
    rintro ⟨(⟨v,i⟩|d),hx⟩ hs
    · exact (h ⟨_,hs,v,i,rfl⟩).elim
    · exact ⟨d,rfl⟩
  intro x hx y z hy hz
  obtain ⟨d,hdx⟩ := hd x hx
  obtain ⟨e,hdy⟩ := hd y ((C.mem_supp_congr_adj hy).mp hx)
  obtain ⟨a,hdz⟩ := hd z ((C.mem_supp_congr_adj hz).mp hx)
  have he := adj.mp hy
  have ha := adj.mp hz
  rw [hdx,hdy] at he
  rw [hdx,hdz] at ha
  have eq : e = a := (show d.symm = e from he).symm.trans ha
  exact Subtype.ext (hdy.trans ((congrArg Sum.inr eq).trans hdz.symm))

variable [Finite V]

lemma odd_without_copy (h : Normal S) {C : (remnant S).ConnectedComponent}
    (ho : C ∈ (remnant S).oddComponents) (hc : ¬ HasCopy C) :
    ∃ x ∈ C.supp, x.val ∈ singles S := by
  obtain ⟨x, hx⟩ := C.nonempty_supp
  obtain ⟨d,hd⟩ : ∃ d : G.Dart, x.val = .inr d := by
    cases e : x.val with
    | inl p => exact (hc ⟨x,hx,p.1,p.2,e⟩).elim
    | inr d => exact ⟨d,rfl⟩
  have ha : d.fst ∈ A S := by
    intro i
    by_contra hn
    have e : (remnant S).Adj x (live _ hn) := by
      apply adj.mpr
      rw [hd]
      exact rfl
    exact hc ⟨_,(C.mem_supp_congr_adj e).mp hx,_,_,rfl⟩
  have hb : Sum.inr d.symm ∈ S := by
    by_contra hn
    have e : (remnant S).Adj x (live _ hn) := by
      apply adj.mpr
      rw [hd]
      exact rfl
    have eq := two_points C hx e (at_most_one C hc)
    change Odd C.supp.ncard at ho
    rw [eq, Nat.odd_iff] at ho
    omega
  refine ⟨x, hx, Or.inr ⟨d.symm, ⟨(dart_mem h _).mp hb, ha⟩, ?_⟩⟩
  simp [hd]

def baseCopy (h : Normal S) (i : Fin f) (x : Rest S) : Live (gadget G f) S :=
  live _ (v := .inl (x.val, i)) (fun e ↦ x.property (.inl ((copy_mem h _ _).mp e)))

lemma copy_path (h : Normal S) {x y : Rest S} (e : G.Adj x.val y.val) (i j : Fin f) :
    (remnant S).Reachable (baseCopy h i x) (baseCopy h j y) := by
  let d : G.Dart := ⟨(x.val, y.val),e⟩
  have hx : Sum.inr d ∉ S := fun hn ↦ x.property (.inr ((dart_mem h _).mp hn))
  have hy : Sum.inr d.symm ∉ S := fun hn ↦ y.property (.inr ((dart_mem h _).mp hn))
  have e1 : (remnant S).Adj (baseCopy h i x) (live _ hx) := adj.mpr rfl
  have e2 : (remnant S).Adj (live _ hx) (live _ hy) := adj.mpr rfl
  have e3 : (remnant S).Adj (live _ hy) (baseCopy h j y) := adj.mpr rfl
  exact e1.reachable.trans (e2.reachable.trans e3.reachable)

lemma copy_reachable (h : Normal S) (i : Fin f) {x y : Rest S}
    (hr : (G.induce (A S ∪ B S)ᶜ).Reachable x y) :
    (remnant S).Reachable (baseCopy h i x) (baseCopy h i y) := by
  rw [reachable_iff_reflTransGen] at hr
  induction hr with
  | refl => exact Reachable.rfl
  | tail _ e ih => exact ih.trans (copy_path h e i i)

def toGroup (h : Normal S) (i : Fin f) :
    (G.induce (A S ∪ B S)ᶜ).ConnectedComponent → (remnant S).ConnectedComponent :=
  ConnectedComponent.lift (fun x ↦ (remnant S).connectedComponentMk (baseCopy h i x))
    (fun _ _ p _ ↦ ConnectedComponent.sound (copy_reachable h i p.reachable))

lemma hit_group (h : Normal S) (i : Fin f) (hn : ∀ x : V, (G.neighborSet x).Nonempty)
    {C : (remnant S).ConnectedComponent} (hc : HasCopy C)
    (hs : ¬ ∃ x ∈ C.supp, x.val ∈ singles S) : C ∈ Set.range (toGroup h i) := by
  obtain ⟨x, hx, v, j, hv⟩ := hc
  have ha : v ∉ A S := fun e ↦ x.property.2 (hv.symm ▸ e j)
  have hb : v ∉ B S :=
    fun e ↦ hs ⟨x, hx, Or.inl ⟨(v,j), ⟨e, trivial⟩, hv.symm⟩⟩
  let a : Rest S := ⟨v, fun e ↦ e.elim ha hb⟩
  obtain ⟨w, hw⟩ := hn v
  let d : G.Dart := ⟨(v,w), hw⟩
  have hd : Sum.inr d ∉ S := fun e ↦ hb ((dart_mem h _).mp e)
  have e1 : (remnant S).Adj (baseCopy h i a) (live _ hd) := adj.mpr rfl
  have e2 : (remnant S).Adj x (live _ hd) := by
    apply adj.mpr
    rw [hv]
    exact rfl
  refine ⟨(G.induce (A S ∪ B S)ᶜ).connectedComponentMk a, ?_⟩
  exact (ConnectedComponent.sound (e1.reachable.trans e2.reachable.symm)).trans
    ((C.mem_supp_iff x).mp hx)

lemma count_odd (h : Normal S) (i : Fin f) (hn : ∀ x : V, (G.neighborSet x).Nonempty) :
    (remnant S).oddComponents.ncard ≤ f * (B S).ncard + (lost S).ncard +
      Nat.card (G.induce (A S ∪ B S)ᶜ).ConnectedComponent := by
  let R : Set (Live (gadget G f) S) := {x | x.val ∈ singles S}
  have hr : R.ncard ≤ (singles S).ncard :=
    Set.ncard_le_ncard_of_injOn Subtype.val (fun _ hx ↦ hx) Subtype.val_injective.injOn
  have hs : (remnant S).oddComponents ⊆
      (remnant S).connectedComponentMk '' R ∪ Set.range (toGroup h i) := by
    intro C hc
    by_cases e : ∃ x ∈ C.supp, x.val ∈ singles S
    · obtain ⟨x,hx,he⟩ := e
      exact .inl ⟨x, he, (C.mem_supp_iff x).mp hx⟩
    · have hC : HasCopy C := by
        by_contra hn'
        exact e (odd_without_copy h hc hn')
      exact .inr (hit_group h i hn hC e)
  refine (Set.ncard_le_ncard hs).trans ((Set.ncard_union_le _ _).trans (Nat.add_le_add ?_ ?_))
  · exact (Set.ncard_image_le).trans (hr.trans (count_singles S))
  · rw [← Set.image_univ]
    exact (Set.ncard_image_le).trans (by rw [Set.ncard_univ])

/-- The factor obstruction, obtained using only the ordinary matching theorem. -/
theorem obstruction (hf : 0 < f) (he : Even f)
    (hn : ∀ x : V, (G.neighborSet x).Nonempty)
    (hm : ¬ ∃ M : (gadget G f).Subgraph, M.IsPerfectMatching) :
    ∃ X Y : Set V, Disjoint X Y ∧
      f * X.ncard + (cost G X Y).ncard + 2 ≤
        f * Y.ncard + Nat.card (G.induce (X ∪ Y)ᶜ).ConnectedComponent := by
  obtain ⟨S, hbad, h⟩ := exists_obstruction (even_nodes G he) hm
  refine ⟨A S, B S, disjoint_AB h, ?_⟩
  have hh := hbad.trans (count_odd h ⟨0,hf⟩ hn)
  rw [count_removed h] at hh
  omega

end Chvatal.Factor
