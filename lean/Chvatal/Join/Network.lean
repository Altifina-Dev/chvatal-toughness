import Chvatal.Join.Local
import Chvatal.Conflict
import Mathlib.Data.Fintype.Powerset

/-!
# The multigraph of all candidate paths

The graph index distinguishes disjoint vertex sets. A second index
distinguishes the j partitions of any one graph. The labels of the
parts are vertices of the corresponding multigraph. Its edges are all
short paths, retaining both the partition and the route as edge labels.
Lists may meet multiple graphs.
-/

namespace Chvatal.Join

open Finset ShortTrees Conflict
open scoped Classical

variable {V I : Type*} [DecidableEq V] {r : Parameters}

/-- Belonging to a common list. -/
def Together (lists : Set (Set V)) (x y : V) :=
  ∃ D ∈ lists, x ∈ D ∧ y ∈ D

/-- All the local inputs, embedded in a common ambient graph.
The last condition about starts holds both when the starts are all
equal and when the linking set is disjoint from all of them. -/
structure Family (r : Parameters) (V I : Type*) [DecidableEq V] where
  G : SimpleGraph V
  F : SimpleGraph V
  scope : I → Finset V
  L : I → Finset V
  P : I × Fin r.j → Finset V
  b : I × Fin r.j → V → V
  separate : ∀ i j, i ≠ j → Disjoint (scope i) (scope j)
  supportL : ∀ i, L i ⊆ scope i
  supportP : ∀ k, P k ⊆ scope k.1
  input : ∀ k, Input r G F (P k) (L k.1) (b k)
  outside : ∀ k l, k.1 = l.1 → Disjoint (L k.1 \ P k) (P l)
  lists : Set (Set V)
  frequency : ∀ x, {y | Together lists x y}.ncard ≤ r.D

namespace Family

variable (D : Family r V I)

abbrev Key (_D : Family r V I) := I × Fin r.j

abbrev Node := {z : D.Key × V // z.2 ∈ (D.P z.1).image (D.b z.1)}

abbrev Edge := {z : D.Key × Route V // Short D.G (D.P z.1) (D.L z.1.1) z.2}

/-- A total node map. Only its values on P are used to evaluate a path. -/
noncomputable def node (k : D.Key) (x : V) : D.Node :=
  if hx : x ∈ D.P k then ⟨(k, D.b k x), mem_image_of_mem _ hx⟩
  else ⟨(k, D.b k (D.input k).nonempty.choose),
    mem_image_of_mem _ (D.input k).nonempty.choose_spec⟩

lemma node_key (k : D.Key) (x : V) : (D.node k x).val.1 = k := by
  unfold node
  split <;> rfl

lemma node_val (k : D.Key) {x : V} (hx : x ∈ D.P k) :
    (D.node k x).val = (k, D.b k x) := by
  unfold node
  rw [dite_eq_left hx]

lemma node_eq (k : D.Key) {x y : V} (hx : x ∈ D.P k) (hy : y ∈ D.P k)
    (he : D.b k x = D.b k y) : D.node k x = D.node k y := by
  apply Subtype.ext
  rw [D.node_val k hx, D.node_val k hy, he]

lemma node_rep (z : D.Node) :
    ∃ x ∈ D.P z.val.1, D.node z.val.1 x = z := by
  obtain ⟨x, hx, he⟩ := mem_image.mp z.property
  refine ⟨x, hx, Subtype.ext ?_⟩
  rw [D.node_val _ hx, he]

noncomputable def network : Multigraph D.Node D.Edge where
  src e := D.node e.val.1 e.val.2.start
  dst e := D.node e.val.1 e.val.2.stop

def conflicts : Conflicts D.Edge where
  rel e f := e ≠ f ∧ (¬ Disjoint e.val.2.used f.val.2.used ∨
    ∃ x ∈ e.val.2.inside, ∃ y ∈ f.val.2.inside, Together D.lists x y)
  symm := by
    rintro e f ⟨hne, hn | ⟨x, hx, y, hy, W, hw, hxw, hyw⟩⟩
    · exact ⟨hne.symm, Or.inl (fun hd ↦ hn hd.symm)⟩
    · exact ⟨hne.symm, Or.inr ⟨y, hy, x, hx, W, hw, hyw, hxw⟩⟩
  irrefl := fun _ h ↦ h.1 rfl

lemma apart (k l : D.Key) : Disjoint (D.L k.1 \ D.P k) (D.P l) := by
  by_cases h : k.1 = l.1
  · exact D.outside k l h
  · exact (D.separate _ _ h).mono (Subset.trans sdiff_subset (D.supportL _)) (D.supportP _)

variable [Fintype V] [Fintype I]

noncomputable instance routeFintype : Fintype (Route V) :=
  Fintype.ofInjective (fun p ↦ (p.start, p.stop, p.inside))
    (by rintro ⟨a, b, c⟩ ⟨d, e, f⟩ h; simpa using h)

noncomputable def palette (A : Finset D.Edge) (k : D.Key) :=
  (D.P k).image (fun x ↦ D.network.comp A (D.node k x))

lemma count_le_palettes (A : Finset D.Edge) :
    D.network.count A ≤ ∑ k, (D.palette A k).card := by
  have hsub : univ ⊆ univ.biUnion (D.palette A) := by
    intro z _
    obtain ⟨u, rfl⟩ := D.network.comp_surjective _ z
    obtain ⟨x, hx, he⟩ := D.node_rep u
    exact mem_biUnion.mpr ⟨u.val.1, mem_univ _, mem_image.mpr
      ⟨x, hx, congrArg (D.network.comp A) he⟩⟩
  exact (card_le_card hsub).trans card_biUnion_le

lemma count_ge_keys : Fintype.card D.Key ≤ D.network.count univ := by
  let f (k : D.Key) := D.network.comp univ (D.node k (D.input k).nonempty.choose)
  have hi : Function.Injective f := by
    intro k l he
    have hh := D.network.comp_eq.mp he
    have hh' := hh.map_eq (fun z ↦ z.val.1) (by
      intro e _
      exact (D.node_key _ _).trans (D.node_key _ _).symm)
    simpa only [D.node_key] using hh'
  exact Fintype.card_le_of_injective f hi

/-- Endpoints and enlarged interior sets needed to cover all conflicts. -/
noncomputable def charged (H : Finset (D.Edge × D.Edge)) := H.image Prod.fst ∪ H.image Prod.snd

noncomputable def lostEnds (H : Finset (D.Edge × D.Edge)) : Finset V :=
  (D.charged H).biUnion (fun e ↦ {e.val.2.start, e.val.2.stop})

noncomputable def zone (x : V) := insert x {y | Together D.lists x y}.toFinset

noncomputable def lostInside (H : Finset (D.Edge × D.Edge)) : Finset V :=
  (D.charged H).biUnion (fun e ↦ e.val.2.inside.biUnion D.zone)

omit [Fintype V] [Fintype I] in
lemma charge_size (H : Finset (D.Edge × D.Edge)) : (D.charged H).card ≤ 2 * H.card := by
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

omit [Fintype V] [Fintype I] in
lemma lostEnds_size (H : Finset (D.Edge × D.Edge)) :
    (D.lostEnds H).card ≤ 4 * H.card := by
  have hc : (D.lostEnds H).card ≤ (D.charged H).card * 2 := by
    refine card_biUnion_le.trans ?_
    have he : (∑ _e ∈ D.charged H, (2 : ℕ)) = (D.charged H).card * 2 :=
      sum_const_nat (fun _ _ ↦ rfl)
    rw [← he]
    exact sum_le_sum (fun _ _ ↦ card_le_two)
  have := D.charge_size H
  omega

omit [Fintype I] in
lemma lostInside_size (H : Finset (D.Edge × D.Edge)) :
    (D.lostInside H).card ≤ 4 * H.card * (1 + r.D) := by
  have hzone : ∀ x, (D.zone x).card ≤ 1 + r.D := by
    intro x
    have hh := D.frequency x
    have hx : {y | Together D.lists x y}.toFinset.card ≤ r.D := by
      rwa [← Set.ncard_coe_finset, Set.coe_toFinset]
    exact (card_insert_le _ _).trans (by omega)
  have hp : ∀ e : D.Edge, (e.val.2.inside.biUnion D.zone).card ≤ 2 * (1 + r.D) := by
    intro e
    have hsum : (∑ _x ∈ e.val.2.inside, (1 + r.D)) = e.val.2.inside.card * (1 + r.D) :=
      sum_const_nat (fun _ _ ↦ rfl)
    exact card_biUnion_le.trans ((sum_le_sum (fun x _ ↦ hzone x)).trans
      (hsum.le.trans (Nat.mul_le_mul_right _ (Short.inside e.property).2)))
  have he : (∑ _e ∈ D.charged H, (2 * (1 + r.D))) = (D.charged H).card * (2 * (1 + r.D)) :=
    sum_const_nat (fun _ _ ↦ rfl)
  refine card_biUnion_le.trans ((sum_le_sum (fun e _ ↦ hp e)).trans (he.le.trans ?_))
  rw [← Nat.mul_assoc]
  have := D.charge_size H
  exact Nat.mul_le_mul_right _ (by omega)

omit [Fintype I] in
lemma no_contact {H : Finset (D.Edge × D.Edge)} {e f : D.Edge}
    (hf : f ∈ D.charged H)
    (hx : e.val.2.start ∉ D.lostEnds H) (hy : e.val.2.stop ∉ D.lostEnds H)
    (hz : Disjoint e.val.2.inside (D.lostInside H)) :
    e ≠ f ∧ ¬ D.conflicts.rel e f := by
  let p := e.val.2
  let q := f.val.2
  have hs : q.start ∈ D.lostEnds H :=
    mem_biUnion.mpr ⟨f, hf, mem_insert_self _ _⟩
  have ht : q.stop ∈ D.lostEnds H :=
    mem_biUnion.mpr ⟨f, hf, mem_insert_of_mem (mem_singleton_self _)⟩
  have hd : Disjoint p.used q.used := by
    apply disjoint_left.mpr
    intro v hv hw
    have hx' : v ∈ p.inside → v ∈ D.P f.val.1 → False := fun ha hb ↦
      disjoint_left.mp (D.apart _ _) ((Short.inside e.property).1 ha) hb
    have hy' : v ∈ q.inside → v ∈ D.P e.val.1 → False := fun ha hb ↦
      disjoint_left.mp (D.apart _ _) ((Short.inside f.property).1 ha) hb
    have hbad : v ∈ q.inside → v ∈ D.lostInside H :=
      fun ha ↦ mem_biUnion.mpr ⟨f, hf, mem_biUnion.mpr ⟨v, ha, mem_insert_self _ _⟩⟩
    simp only [Route.used, mem_insert] at hv hw
    rcases hv with rfl | rfl | hv
    · rcases hw with heq | heq | hw
      · exact hx (heq ▸ hs)
      · exact hx (heq ▸ ht)
      · exact hy' hw e.property.1
    · rcases hw with heq | heq | hw
      · exact hy (heq ▸ hs)
      · exact hy (heq ▸ ht)
      · exact hy' hw e.property.2.1
    · rcases hw with heq | heq | hw
      · exact hx' hv (heq ▸ f.property.1)
      · exact hx' hv (heq ▸ f.property.2.1)
      · exact disjoint_left.mp hz hv (hbad hw)
  refine ⟨fun he ↦ hx (he ▸ hs), ?_⟩
  rintro ⟨_, hnd | ⟨u, hu, v, hv, W, hW, huW, hvW⟩⟩
  · exact hnd hd
  · apply disjoint_left.mp hz hu
    exact mem_biUnion.mpr ⟨f, hf, mem_biUnion.mpr ⟨v, hv, mem_insert_of_mem
      (Set.mem_toFinset.mpr ⟨W, hW, hvW, huW⟩)⟩⟩

/-- A path whose ends and interior survive the two marked sets is
available after deletion. The test only uses the current graph's scope. -/
lemma remaining_respects (H : Finset (D.Edge × D.Edge)) (k : D.Key) :
    Respects D.G (D.P k) (D.L k.1) (D.lostEnds H ∩ D.scope k.1)
      (D.lostInside H ∩ D.scope k.1)
      (fun x ↦ D.network.comp (D.conflicts.remaining H) (D.node k x)) := by
  intro p hp hx hy hz
  let e : D.Edge := ⟨(k, p), hp⟩
  have hx' : e.val.2.start ∉ D.lostEnds H :=
    fun h ↦ hx (mem_inter.mpr ⟨h, D.supportP _ hp.1⟩)
  have hy' : e.val.2.stop ∉ D.lostEnds H :=
    fun h ↦ hy (mem_inter.mpr ⟨h, D.supportP _ hp.2.1⟩)
  have hz' : Disjoint e.val.2.inside (D.lostInside H) := by
    apply disjoint_left.mpr
    intro v hv h
    exact disjoint_left.mp hz hv
      (mem_inter.mpr ⟨h, D.supportL _ (mem_sdiff.mp (hp.inside.1 hv)).1⟩)
  have hm : e ∈ D.conflicts.remaining H := by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    intro q hq
    have h₁ := D.no_contact (f := q.1)
      (mem_union_left _ (mem_image_of_mem Prod.fst hq)) hx' hy' hz'
    have h₂ := D.no_contact (f := q.2)
      (mem_union_right _ (mem_image_of_mem Prod.snd hq)) hx' hy' hz'
    exact ⟨h₁.1, h₁.2, h₂.1, h₂.2⟩
  exact D.network.comp_eq.mpr (.edge hm)

lemma palette_bound (H : Finset (D.Edge × D.Edge)) (k : D.Key) :
    ((D.palette (D.conflicts.remaining H) k).card : ℝ) ≤
      1 + r.fee (D.lostEnds H ∩ D.scope k.1).card (D.lostInside H ∩ D.scope k.1).card :=
  (D.input k).bound (D.remaining_respects H k)
    (fun _ hx _ hy hb ↦ congrArg _ (D.node_eq k hx hy hb))

lemma linked_full (k : D.Key) {x y : V} (hx : x ∈ D.P k) (hy : y ∈ D.P k) :
    D.network.Linked univ (D.node k x) (D.node k y) := by
  let c (v : V) := D.network.comp univ (D.node k v)
  have hr : Respects D.G (D.P k) (D.L k.1) ∅ ∅ c := by
    intro p hp _ _ _
    let e : D.Edge := ⟨(k, p), hp⟩
    exact D.network.comp_eq.mpr (.edge (mem_univ e))
  have hb := (D.input k).bound hr
    (fun _ hu _ hv he ↦ congrArg (D.network.comp univ) (D.node_eq k hu hv he))
  have hc : ((D.P k).image c).card ≤ 1 := by
    simpa [Parameters.fee] using hb
  exact D.network.comp_eq.mp (card_le_one.mp hc _ (mem_image_of_mem _ hx)
    _ (mem_image_of_mem _ hy))

end Family

end Chvatal.Join
