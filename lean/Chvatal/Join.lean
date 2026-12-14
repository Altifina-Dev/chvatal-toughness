import Chvatal.Join.Budget

/-!
# Joining the nodes by paths of length at most three (Lemma 4.2)

The spanning forest on the disjoint union restricts to a tree on each
partition. Read back the selected edge labels as paths. A common vertex
or a common list containing two interiors would be a conflict.
-/

namespace Chvatal.Join

open Finset ShortTrees Conflict
open scoped Classical

variable {V I : Type*} [DecidableEq V] {r : Parameters}

namespace Family

variable (D : Family r V I)

noncomputable def routes (T : Finset D.Edge) (k : D.Key) :=
  (T.filter (fun e ↦ e.val.1 = k)).image (fun e ↦ e.val.2)

lemma mem_routes {T : Finset D.Edge} {k : D.Key} {p : Route V} :
    p ∈ D.routes T k ↔ ∃ e ∈ T, e.val = (k, p) := by
  constructor
  · intro h
    obtain ⟨e, he, he'⟩ := mem_image.mp h
    obtain ⟨heT, hek⟩ := mem_filter.mp he
    exact ⟨e, heT, Prod.ext hek he'⟩
  · rintro ⟨e, heT, he⟩
    exact mem_image.mpr ⟨e, mem_filter.mpr ⟨heT, congrArg Prod.fst he⟩, congrArg Prod.snd he⟩

lemma routes_short {T : Finset D.Edge} {k : D.Key} {p : Route V} (hp : p ∈ D.routes T k) :
    Short D.G (D.P k) (D.L k.1) p := by
  obtain ⟨e, _, he⟩ := (D.mem_routes).mp hp
  have hh := e.property
  rw [he] at hh
  exact hh

/-- Two selected routes with distinct indices or distinct endpoints
or interiors are disjoint, including their endpoints, and no list
meets both interiors. -/
lemma routes_apart {T : Finset D.Edge} (h : D.conflicts.Free T)
    {k l : D.Key} {p q : Route V} (hp : p ∈ D.routes T k) (hq : q ∈ D.routes T l)
    (hne : (k, p) ≠ (l, q)) :
    Disjoint p.used q.used ∧ ∀ x ∈ p.inside, ∀ y ∈ q.inside, ¬ Together D.lists x y := by
  obtain ⟨e, heT, he⟩ := (D.mem_routes).mp hp
  obtain ⟨f, hfT, hf⟩ := (D.mem_routes).mp hq
  have hef : e ≠ f := fun hh ↦ hne (he.symm.trans ((congrArg Subtype.val hh).trans hf))
  have hh : ¬ (¬ Disjoint e.val.2.used f.val.2.used ∨
      ∃ x ∈ e.val.2.inside, ∃ y ∈ f.val.2.inside, Together D.lists x y) :=
    fun ht ↦ h e heT f hfT ⟨hef, ht⟩
  rw [he, hf] at hh
  exact ⟨of_not_not (fun hd ↦ hh (Or.inl hd)),
    fun x hx y hy hxy ↦ hh (Or.inr ⟨x, hx, y, hy, hxy⟩)⟩

lemma lift_color (k : D.Key) (c : V → Bool)
    (hc : ∀ x ∈ D.P k, ∀ y ∈ D.P k, D.b k x = D.b k y → c x = c y) :
    ∃ C : D.Node → Bool, ∀ l, ∀ x ∈ D.P l, C (D.node l x) = if l = k then c x else false := by
  choose v hv using D.node_rep
  refine ⟨fun z ↦ if z.val.1 = k then c (v z) else false, ?_⟩
  intro l x hx
  dsimp only
  rw [D.node_key]
  by_cases he : l = k
  · subst l
    rw [ite_eq_left rfl, ite_eq_left rfl]
    obtain ⟨hm, he⟩ := hv (D.node k x)
    rw [D.node_key] at hm he
    have hh := congrArg Subtype.val he
    rw [D.node_val _ hm, D.node_val _ hx] at hh
    exact hc _ hm x hx (Prod.mk.inj hh).2
  · simp [he]

variable [Fintype I] [Fintype V]

lemma routes_links {T : Finset D.Edge} (ht : D.network.IsSpanningForest T)
    (k : D.Key) : Links D.G (D.P k) (D.b k) (D.routes T k) := by
  refine ⟨fun _ hp ↦ (D.routes_short hp).valid, ?_⟩
  intro c hc hp x hx y hy
  obtain ⟨C, hC⟩ := D.lift_color k c hc
  have he : ∀ e ∈ T, C (D.network.src e) = C (D.network.dst e) := by
    intro e he
    change C (D.node e.val.1 e.val.2.start) = C (D.node e.val.1 e.val.2.stop)
    rw [hC _ _ e.property.1, hC _ _ e.property.2.1]
    by_cases h : e.val.1 = k
    · have hmem : e.val.2 ∈ D.routes T k :=
        (D.mem_routes).mpr ⟨e, he, Prod.ext h rfl⟩
      rw [ite_eq_left h, ite_eq_left h]
      exact hp _ hmem
    · simp [h]
  have hh := (ht.spans (D.linked_full k hx hy)).map_eq C he
  rw [hC k _ hx, hC k _ hy, ite_eq_left rfl, ite_eq_left rfl] at hh
  exact hh

omit [Fintype I] [Fintype V] in
lemma routes_separate {T : Finset D.Edge} (h : D.conflicts.Free T)
    (i : I) : Separate (fun j ↦ D.routes T (i, j)) := by
  intro a b p q hp hq v hv hw
  have he : ((i, a), p) = ((i, b), q) := by
    by_contra hn
    exact disjoint_left.mp (D.routes_apart h hp hq hn).1 hv hw
  exact ⟨(Prod.mk.inj (Prod.mk.inj he).1).2, (Prod.mk.inj he).2⟩

/-- Lemma 4.2 for simultaneous inputs. The forest is defined on a
disjoint union, and each summand is connected by the chosen edges.
The label at each selected edge supplies its actual short route. -/
theorem join :
    ∃ T : Finset D.Edge, D.network.IsForest T ∧
      (∀ k, ∀ x ∈ D.P k, ∀ y ∈ D.P k, D.network.Linked T (D.node k x) (D.node k y)) ∧
      (∀ k, Links D.G (D.P k) (D.b k) (D.routes T k)) ∧
      (∀ k, ∀ p ∈ D.routes T k, Short D.G (D.P k) (D.L k.1) p) ∧
      (∀ i, Separate (fun j ↦ D.routes T (i, j))) ∧
      ∀ k l, ∀ p ∈ D.routes T k, ∀ q ∈ D.routes T l, (k, p) ≠ (l, q) →
        Disjoint p.used q.used ∧ ∀ x ∈ p.inside, ∀ y ∈ q.inside, ¬ Together D.lists x y := by
  obtain ⟨T, ht, hf⟩ := D.select
  exact ⟨T, ht.forest, fun k _ hx _ hy ↦ ht.spans (D.linked_full k hx hy),
    D.routes_links ht, fun _ _ hp ↦ D.routes_short hp, D.routes_separate hf,
    fun _ _ _ hp _ hq hn ↦ D.routes_apart hf hp hq hn⟩

end Family

variable [Fintype V] {G F : SimpleGraph V} {P L : Finset V}
    {b : Fin r.j → V → V} {lists : Set (Set V)}

/-- Specialization to one starting set, in the format needed to apply
the toughness guarantee in Section 4.2. -/
theorem join_one (h : ∀ i, Input r G F P L (b i))
    (hfreq : ∀ x, {y | Together lists x y}.ncard ≤ r.D) :
    ∃ K : Fin r.j → Finset (Route V), (∀ i, Links G P (b i) (K i)) ∧ Separate K ∧
      (∀ i, ∀ p ∈ K i, Short G P L p) ∧
      ∀ i j, ∀ p ∈ K i, ∀ q ∈ K j, (i, p) ≠ (j, q) →
        ∀ x ∈ p.inside, ∀ y ∈ q.inside, ¬ Together lists x y := by
  let D : Family r V Unit :=
    { G := G, F := F, scope := fun _ ↦ univ, L := fun _ ↦ L,
      P := fun _ ↦ P, b := fun k ↦ b k.2,
      separate := fun i j hn ↦ (hn (Subsingleton.elim i j)).elim,
      supportL := fun _ ↦ subset_univ _, supportP := fun _ ↦ subset_univ _,
      input := fun k ↦ h k.2, outside := fun _ _ _ ↦ sdiff_disjoint,
      lists := lists, frequency := hfreq }
  obtain ⟨T, _, _, hlink, hshort, hsep, hfree⟩ := D.join
  refine ⟨fun i ↦ D.routes T ((), i), fun i ↦ hlink ((), i), hsep (),
    fun i ↦ hshort ((), i), ?_⟩
  intro i j p hp q hq hn
  have he : ((((), i), p) : D.Key × Route V) ≠ (((), j), q) := by
    intro he
    exact hn (Prod.ext (Prod.mk.inj (Prod.mk.inj he).1).2 (Prod.mk.inj he).2)
  exact (hfree _ _ _ hp _ hq he).2

/-- Application in Section 4.4. Choose partitions, join them simultaneously
and add the interiors. Each list acquires at most two vertices. Every
superset of the enlarged set has the required toughness. -/
theorem tough_enlargement {Q a R : ℕ} (hj : 8 * Q ≤ r.j) (ha : r.j ≤ a)
    (hr : (r.j + 1) * (r.m + a) ≤ R) (hex : Expands G P R)
    (hp : P.Nonempty) (hf : F ≤ G) (hdeg : ∀ v, (F.neighborSet v).ncard ≤ r.f)
    (hplace : P ⊆ L ∨ Disjoint P L)
    (hinc : ∀ x ∈ L, r.μ * r.f ≤ ((offers F P x).card : ℝ))
    (hout : ∀ x ∈ P, r.lam * r.f ≤ ((offers F L x).card : ℝ))
    (ht : ToughOn G L r.t)
    (hfreq : ∀ x, {y | Together lists x y}.ncard ≤ r.D) :
    ∃ E : Finset V, E ⊆ L \ P ∧ (∀ W ∈ lists, ((↑E : Set V) ∩ W).ncard ≤ 2) ∧
      ∀ U : Finset V, P ∪ E ⊆ U → Tough (G.induce (↑U : Set V)) Q := by
  obtain ⟨b, hb, hres⟩ := short_trees hp r.hj r.hm ha hr hex
  have hi : ∀ i, Input r G F P L (b i) :=
    fun i ↦ ⟨hf, hdeg, hb i, hp, hplace, hinc, hout, ht⟩
  obtain ⟨K, hlinks, hsep, hshort, hfree⟩ := join_one hi hfreq
  let E := univ.biUnion (fun i ↦ (K i).biUnion Route.inside)
  have he : ∀ x ∈ E, ∃ i, ∃ p ∈ K i, x ∈ p.inside := by
    intro x hx
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hx
    exact ⟨i, mem_biUnion.mp hi⟩
  refine ⟨E, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, p, hp, hx'⟩ := he x hx
    exact (hshort i p hp).inside.1 hx'
  · intro W hw
    by_cases hn : ((↑E : Set V) ∩ W).Nonempty
    case neg => simp [Set.not_nonempty_iff_eq_empty.mp hn]
    obtain ⟨x, hxe, hxw⟩ := hn
    obtain ⟨i, p, hip, hxp⟩ := he x hxe
    have hsub : (↑E : Set V) ∩ W ⊆ (↑p.inside : Set V) := by
      intro y hy
      obtain ⟨j, q, hjq, hyq⟩ := he y hy.1
      have hh : (i, p) = (j, q) := by
        by_contra hn
        exact hfree _ _ _ hip _ hjq hn x hxp y hyq ⟨W, hw, hxw, hy.2⟩
      exact (Prod.mk.inj hh).2 ▸ hyq
    have hc := Set.ncard_le_ncard hsub
    rw [Set.ncard_coe_finset] at hc
    exact hc.trans (hshort _ _ hip).inside.2
  · intro U hu D hd
    have hpu := (union_subset_iff.mp hu).1
    have heu := (union_subset_iff.mp hu).2
    have hin : ∀ i, ∀ p ∈ K i, p.used ⊆ U := by
      intro i p h
      have h' := (hlinks i).valid p h
      refine insert_subset (hpu h'.1) (insert_subset (hpu h'.2.1) ?_)
      exact fun _ hx ↦ heu (mem_biUnion.mpr ⟨i, mem_univ _, mem_biUnion.mpr ⟨p, h, hx⟩⟩)
    have hc := (Nat.mul_le_mul_right _ hj).trans (hres K hlinks hsep U hpu hin D hd)
    rw [Nat.mul_assoc] at hc
    omega

end Chvatal.Join
