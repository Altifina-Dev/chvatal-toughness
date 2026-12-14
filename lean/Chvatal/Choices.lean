import Chvatal.Basic
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Basic.Finite.Sum
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Matching the two choices

Lemma 1.2 and the matching step of Section 8. The vertices on the left of the
sum are cell labels. Those on the right are the actual contacts. The two
labels offered at each contact are indexed by a Boolean. Injectivity on the
product expresses both distinctness at a contact and disjointness between
contacts.
-/

namespace Chvatal

open Function SimpleGraph

variable {L A V : Type*}

/-- Every deletion leaves at most one more component than the number deleted.
On even order, parity removes this possible excess in Tutte's odd count. -/
theorem perfectMatching_of_component_bound [Finite V] {G : SimpleGraph V}
    (he : Even (Nat.card V))
    (hb : ∀ S : Set V,
      Nat.card ((⊤ : G.Subgraph).deleteVerts S).coe.ConnectedComponent ≤ S.ncard + 1) :
    ∃ M : G.Subgraph, M.IsPerfectMatching := by
  apply tutte.mpr
  intro S
  let R := (⊤ : G.Subgraph).deleteVerts S
  have hc : R.coe.oddComponents.ncard ≤ S.ncard + 1 :=
    R.coe.oddComponents.ncard_le_card.trans (hb S)
  have hp : Odd R.coe.oddComponents.ncard ↔ Odd Sᶜ.ncard := by
    rw [odd_ncard_oddComponents, Nat.card_coe_set_eq]
    simp [R, Set.compl_eq_univ_sdiff]
  have hs := S.ncard_add_ncard_compl
  rw [Nat.even_iff] at he
  rw [Nat.odd_iff, Nat.odd_iff] at hp
  change ¬ S.ncard < R.coe.oddComponents.ncard
  omega

/-- Adjoin a vertex for each contact, adjacent precisely to its two labels. -/
def choiceGraph (H : SimpleGraph L) (label : A × Bool → L) : SimpleGraph (L ⊕ A) where
  Adj
    | .inl x, .inl y => H.Adj x y
    | .inl x, .inr a => ∃ b, label (a, b) = x
    | .inr a, .inl x => ∃ b, label (a, b) = x
    | .inr _, .inr _ => False
  symm := by
    constructor
    rintro (x | a) (y | b) h
    · exact H.adj_symm h
    · exact h
    · exact h
    · exact h
  loopless := by
    constructor
    rintro (x | a)
    · exact H.loopless.irrefl x
    · exact id

variable {H : SimpleGraph L} {label : A × Bool → L}

/-- Map the old components and the surviving contacts that have lost both
labels onto all remaining components. -/
theorem choiceGraph_component_bound [Finite L] [Finite A] (ht : Tough H 2)
    (hi : Injective label) (S : Set (L ⊕ A)) :
    Nat.card ((⊤ : (choiceGraph H label).Subgraph).deleteVerts S).coe.ConnectedComponent ≤
      S.ncard + 1 := by
  let X : Set L := Sum.inl ⁻¹' S
  let Y : Set A := {a | Sum.inr a ∉ S ∧ ∀ b, label (a, b) ∈ X}
  let R := (⊤ : (choiceGraph H label).Subgraph).deleteVerts S
  let incl : H.induce Xᶜ →g R.coe :=
    ⟨fun x => ⟨Sum.inl x.1, Set.mem_univ _, x.2⟩,
      fun {x y} h => ⟨⟨Set.mem_univ _, x.2⟩, ⟨Set.mem_univ _, y.2⟩, h⟩⟩
  let f : (H.induce Xᶜ).ConnectedComponent ⊕ Y → R.coe.ConnectedComponent :=
    Sum.elim (ConnectedComponent.map incl)
      (fun a => R.coe.connectedComponentMk ⟨Sum.inr a.1, Set.mem_univ _, a.2.1⟩)
  have hf : Surjective f := by
    intro c
    induction c using ConnectedComponent.ind with
    | _ v =>
      rcases v with ⟨x | a, _, hv⟩
      · exact ⟨.inl ((H.induce Xᶜ).connectedComponentMk ⟨x, hv⟩), rfl⟩
      · by_cases ha : ∀ b, label (a, b) ∈ X
        · exact ⟨.inr ⟨a, hv, ha⟩, rfl⟩
        · obtain ⟨b, hb⟩ := not_forall.mp ha
          refine ⟨.inl ((H.induce Xᶜ).connectedComponentMk ⟨label (a, b), hb⟩), ?_⟩
          apply ConnectedComponent.connectedComponentMk_eq_of_adj
          exact ⟨⟨Set.mem_univ _, hb⟩, ⟨Set.mem_univ _, hv⟩, b, rfl⟩
  have hc := Nat.card_le_card_of_surjective f hf
  rw [Nat.card_sum, Nat.card_coe_set_eq] at hc
  -- The isolated contacts consume disjoint pairs of deleted labels.
  let pair : Y × Bool → X := fun u => ⟨label (u.1.1, u.2), u.1.2.2 _⟩
  have hinj : Injective pair := by
    intro u v huv
    have h : (u.1.1, u.2) = (v.1.1, v.2) := hi (congrArg Subtype.val huv)
    exact Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Prod.mk.inj h).2
  have hy := Nat.card_le_card_of_injective pair hinj
  have hbool : Nat.card Bool = 2 := by simp
  rw [Nat.card_prod, hbool, Nat.card_coe_set_eq, Nat.card_coe_set_eq] at hy
  have hx : X.ncard ≤ S.ncard :=
    Set.ncard_le_ncard_of_injOn Sum.inl (fun _ hx => hx) (Sum.inl_injective.injOn)
  have ho := ht X
  change Nat.card R.coe.ConnectedComponent ≤ S.ncard + 1
  omega

/-- Lemma 1.2. An even total order suffices for the parity argument. -/
theorem choiceGraph_perfectMatching [Finite L] [Finite A] (ht : Tough H 2)
    (he : Even (Nat.card L + Nat.card A)) (hi : Injective label) :
    ∃ M : (choiceGraph H label).Subgraph, M.IsPerfectMatching :=
  perfectMatching_of_component_bound (by rwa [Nat.card_sum])
    (choiceGraph_component_bound ht hi)

private theorem contactLabels {M : (choiceGraph H label).Subgraph}
    (hM : M.IsPerfectMatching) :
    ∃ pick : A → Bool, ∀ a, M.Adj (.inr a) (.inl (label (a, pick a))) := by
  have hr (a : A) : ∃ b, M.Adj (.inr a) (.inl (label (a, b))) := by
    obtain ⟨x | a', hx, _⟩ := Subgraph.isPerfectMatching_iff.mp hM (.inr a)
    · obtain ⟨b, rfl⟩ := (show ∃ b, label (a, b) = x from M.adj_sub hx)
      exact ⟨b, hx⟩
    · exact False.elim (M.adj_sub hx)
  choose pick hp using hr
  exact ⟨pick, hp⟩

/-- Read off one of the two offers for each actual contact. The remaining
labels have a matching in the original graph covering exactly those labels. -/
theorem matchChoices [Finite L] [Finite A] (ht : Tough H 2) (hl : Even (Nat.card L))
    (ha : Even (Nat.card A)) (hi : Injective label) :
    ∃ (pick : A → Bool) (N : H.Subgraph), N.IsMatching ∧
      N.verts = (Set.range fun a => label (a, pick a))ᶜ := by
  obtain ⟨M, hM⟩ := choiceGraph_perfectMatching ht (hl.add ha) hi
  obtain ⟨pick, hp⟩ := contactLabels hM
  let N : H.Subgraph := {
    verts := {x | ∃ y, M.Adj (.inl x) (.inl y)}
    Adj := fun x y => M.Adj (.inl x) (.inl y)
    adj_sub := fun {_ _} h => M.adj_sub h
    edge_vert := fun {_ y} h => ⟨y, h⟩
    symm := ⟨fun _ _ h => h.symm⟩ }
  refine ⟨pick, N, ?_, ?_⟩
  · rintro x ⟨y, hxy⟩
    exact ⟨y, hxy, fun z hxz => Sum.inl.inj (hM.1.eq_of_adj_left hxz hxy)⟩
  · ext x
    constructor
    · rintro ⟨y, hxy⟩ ⟨a, rfl⟩
      cases hM.1.eq_of_adj_left hxy (hp a).symm
    · intro hx
      obtain ⟨y | a, hy, _⟩ := Subgraph.isPerfectMatching_iff.mp hM (.inl x)
      · exact ⟨y, hy⟩
      · exact (hx ⟨a, Sum.inl.inj (hM.1.eq_of_adj_left (hp a) hy.symm)⟩).elim

/-- In a finite rooted tree the nonroot marks correspond bijectively to the
edges incident to them toward the root. The first step of a shortest walk
suffices. Distances decrease, so the two ends of an edge cannot both assign
themselves to it. -/
theorem rootedTreeEdges [Finite V] {T : SimpleGraph V} (ht : T.IsTree) (r : V) :
    ∃ e : ({r}ᶜ : Set V) ≃ T.edgeSet, ∀ x, x.val ∈ (e x).val := by
  let D : Set V := {r}ᶜ
  have step (x : D) : ∃ y, T.Adj x.val y ∧ T.dist y r < T.dist x.val r := by
    obtain ⟨p, hp⟩ := ht.connected.exists_walk_length_eq_dist x.val r
    have hpos : 0 < T.dist x.val r := ht.connected.pos_dist_of_ne x.2
    have hn : ¬ p.Nil := Walk.not_nil_iff_lt_length.mpr (hp ▸ hpos)
    refine ⟨p.snd, p.adj_snd hn, (dist_le p.tail).trans_lt ?_⟩
    rw [Walk.length_tail, hp]
    omega
  choose parent hadj hdist using step
  let edge : D → T.edgeSet := fun x => ⟨s(x.val, parent x), hadj x⟩
  have hi : Injective edge := by
    intro x y he
    have h : s(x.val, parent x) = s(y.val, parent y) := congrArg Subtype.val he
    rcases Sym2.eq_iff.mp h with ⟨hxy, _⟩ | ⟨hx, hy⟩
    · exact Subtype.ext hxy
    · have h₁ := hdist x
      rw [hx, hy] at h₁
      exact (lt_asymm h₁ (hdist y)).elim
  have hc : Nat.card D = Nat.card T.edgeSet := by
    have h₁ := (isTree_iff_connected_and_card.mp ht).2
    have h₂ := Set.ncard_add_ncard_compl ({r} : Set V)
    rw [Set.ncard_singleton] at h₂
    change ({r}ᶜ : Set V).ncard = Nat.card T.edgeSet
    omega
  exact ⟨Equiv.ofBijective edge ((Nat.bijective_iff_injective_and_card edge).mpr ⟨hi, hc⟩),
    fun x => Sym2.mem_mk_left ..⟩

/-- Section 8.1. A distinct connector subdivides each edge of a tree on the
marks of one cell. Match all those vertices except a prescribed mark. -/
theorem matchSubdividedTree [Finite V] {G : SimpleGraph V} {C : Set V}
    {T : SimpleGraph C} (ht : T.IsTree) (conn : T.edgeSet ↪ V)
    (hd : Disjoint C (Set.range conn))
    (ha : ∀ (e : T.edgeSet) (x : C), x ∈ e.val → G.Adj x.val (conn e)) (r : C) :
    ∃ M : G.Subgraph, M.IsMatching ∧ M.verts = (C ∪ Set.range conn) \ {r.val} := by
  obtain ⟨edge, hmem⟩ := rootedTreeEdges ht r
  let D := C \ {r.val}
  let castMark : D ≃ ({r}ᶜ : Set C) := {
    toFun := fun x => ⟨⟨x.1, x.2.1⟩, fun h => x.2.2 (congrArg Subtype.val h)⟩
    invFun := fun x => ⟨x.1.1, x.1.2, fun h => x.2 (Subtype.ext h)⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  let f : D ≃ Set.range conn :=
    castMark.trans (edge.trans (Equiv.ofInjective conn conn.injective))
  have hdis : Disjoint D (Set.range conn) := hd.mono_left Set.sdiff_subset
  have hedge (x : D) : G.Adj x.1 (f x).1 :=
    ha (edge (castMark x)) (castMark x).1 (hmem (castMark x))
  obtain ⟨M, hv, hm⟩ := Subgraph.IsMatching.exists_of_disjoint_sets_of_equiv hdis f hedge
  refine ⟨M, hm, hv.trans ?_⟩
  ext x
  constructor
  · rintro (h | h)
    · exact ⟨Or.inl h.1, h.2⟩
    · refine ⟨Or.inr h, ?_⟩
      rintro rfl
      exact Set.disjoint_left.mp hd r.2 h
  · rintro ⟨h | h, hn⟩
    · exact Or.inl ⟨h, hn⟩
    · exact Or.inr h

/-- A matching of the indices chooses a single mark in each cell. Orient each
matched pair by an auxiliary order so its two ends use the same realizing edge. -/
private theorem consistentMarks {I : Type*} {K : SimpleGraph I}
    {M : K.Subgraph} (hm : M.IsPerfectMatching) {G : SimpleGraph V}
    {mark : I → Set V}
    (hedge : ∀ ⦃i j⦄, M.Adj i j → ∃ x ∈ mark i, ∃ y ∈ mark j, G.Adj x y) :
    ∃ m : I → V, (∀ i, m i ∈ mark i) ∧ ∀ ⦃i j⦄, M.Adj i j → G.Adj (m i) (m j) := by
  classical
  let : LinearOrder I := linearOrderOfSTO WellOrderingRel
  have hh (i : I) := (Subgraph.isPerfectMatching_iff.mp hm i).exists
  choose mate hmate using hh
  choose x hx y hy ha using fun i => hedge (hmate i)
  let m := fun i => if i < mate i then x i else y (mate i)
  have heq {i j} (h : M.Adj i j) : mate i = j := hm.1.eq_of_adj_left (hmate i) h
  have hforward {i j} (h : M.Adj i j) (hlt : i < j) : G.Adj (m i) (m j) := by
    have := ha i
    simpa [m, heq h, heq h.symm, hlt, hlt.not_gt] using this
  refine ⟨m, ?_, ?_⟩
  · intro i
    unfold m
    split
    · exact hx i
    · have h := hy (mate i)
      rwa [heq (hmate i).symm] at h
  · intro i j h
    rcases lt_or_gt_of_ne h.ne with hij | hji
    · exact hforward h hij
    · exact (hforward h.symm hji).symm

/-- Lift a perfect matching of indices to disjoint sets of vertices. Each set
must allow all but any chosen mark to be covered internally. The conclusion
keeps track of the intercell edges as well as the vertices covered. -/
theorem liftCellMatching {I : Type*} {K : SimpleGraph I} {M : K.Subgraph}
    (hm : M.IsPerfectMatching) {G : SimpleGraph V} {cell mark : I → Set V}
    (hd : Pairwise fun i j => Disjoint (cell i) (cell j))
    (hs : ∀ i, mark i ⊆ cell i)
    (hloc : ∀ i, ∀ x ∈ mark i, ∃ N : G.Subgraph, N.IsMatching ∧ N.verts = cell i \ {x})
    (hedge : ∀ ⦃i j⦄, M.Adj i j → ∃ x ∈ mark i, ∃ y ∈ mark j, G.Adj x y) :
    ∃ N : G.Subgraph, N.IsMatching ∧ N.verts = (⋃ i, cell i) ∧
      ∀ ⦃i j⦄, M.Adj i j → ∃ x ∈ mark i, ∃ y ∈ mark j, N.Adj x y := by
  obtain ⟨m, hmemb, hadj⟩ := consistentMarks hm hedge
  have hc (i : I) := hs i (hmemb i)
  have heq {i j : I} {x : V} (hi : x ∈ cell i) (hj : x ∈ cell j) : i = j :=
    Classical.byContradiction fun h => Set.disjoint_left.mp (hd h) hi hj
  have hinj : Injective m := by
    intro i j h
    exact heq (hc i) (h.symm ▸ hc j)
  let B : G.Subgraph := {
    verts := Set.range m
    Adj := fun x y => ∃ i j, M.Adj i j ∧ m i = x ∧ m j = y
    adj_sub := by
      rintro _ _ ⟨i, j, h, rfl, rfl⟩
      exact hadj h
    edge_vert := by
      rintro _ _ ⟨i, j, _, rfl, rfl⟩
      exact ⟨i, rfl⟩
    symm := by
      constructor
      rintro _ _ ⟨i, j, h, rfl, rfl⟩
      exact ⟨j, i, h.symm, rfl, rfl⟩ }
  have hb : B.IsMatching := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨j, hj, hj'⟩ := Subgraph.isPerfectMatching_iff.mp hm i
    refine ⟨m j, ⟨i, j, hj, rfl, rfl⟩, ?_⟩
    rintro _ ⟨k, l, hkl, hk, rfl⟩
    have := hinj hk
    subst k
    exact congrArg m (hj' _ hkl)
  choose N hN hv using fun i => hloc i (m i) (hmemb i)
  have hn : (⨆ i, N i).IsMatching := by
    refine Subgraph.IsMatching.iSup hN ?_
    have hsub (i : I) : (N i).support ⊆ cell i := by
      rw [(hN i).support_eq_verts, hv]
      exact Set.sdiff_subset
    exact fun i j h => (hd h).mono (hsub i) (hsub j)
  have hd' : Disjoint B.support (⨆ i, N i).support := by
    rw [hb.support_eq_verts, hn.support_eq_verts, Subgraph.verts_iSup, Set.disjoint_left]
    rintro _ ⟨i, rfl⟩ h
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp h
    rw [hv j] at hj
    have := heq (hc i) hj.1
    subst j
    exact hj.2 rfl
  refine ⟨B ⊔ ⨆ i, N i, hb.sup hn hd', ?_, ?_⟩
  · rw [Subgraph.verts_sup, Subgraph.verts_iSup]
    ext x
    constructor
    · rintro (⟨i, rfl⟩ | h)
      · exact Set.mem_iUnion.mpr ⟨i, hc i⟩
      · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
        rw [hv i] at hi
        exact Set.mem_iUnion.mpr ⟨i, hi.1⟩
    · intro h
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
      by_cases he : x = m i
      · exact Or.inl ⟨i, he.symm⟩
      · exact Or.inr (Set.mem_iUnion.mpr ⟨i, (hv i).symm ▸ ⟨hi, he⟩⟩)
  · intro i j h
    exact ⟨m i, hmemb i, m j, hmemb j, Or.inl ⟨i, j, h, rfl, rfl⟩⟩

/-- The retained trees, their distinct connectors, and the realization of
label edges by actual edges between retained marks. -/
structure RetainedCells (G : SimpleGraph V) (H : SimpleGraph L) where
  mark : L → Set V
  tree : ∀ i, SimpleGraph (mark i)
  isTree : ∀ i, (tree i).IsTree
  conn : ∀ i, (tree i).edgeSet ↪ V
  separate : ∀ i, Disjoint (mark i) (Set.range (conn i))
  adj : ∀ i (e : (tree i).edgeSet) (x : mark i), x ∈ e.val → G.Adj x.val (conn i e)
  disjoint : Pairwise fun i j =>
    Disjoint (mark i ∪ Set.range (conn i)) (mark j ∪ Set.range (conn j))
  link : ∀ ⦃i j⦄, H.Adj i j → ∃ x ∈ mark i, ∃ y ∈ mark j, G.Adj x y

namespace RetainedCells

variable {G : SimpleGraph V} (C : RetainedCells G H)

/-- The retained vertices of one subdivided tree. -/
def cell (i : L) : Set V := C.mark i ∪ Set.range (C.conn i)

/-- The fixed set in Section 8, chosen before the actual contacts. -/
def Q : Set V := ⋃ i, C.cell i

theorem odd_cell [Finite V] (i : L) : Odd (C.cell i).ncard := by
  rw [cell, Set.ncard_union_eq (C.separate i), Set.ncard_range_of_injective (C.conn i).injective]
  have h := (isTree_iff_connected_and_card.mp (C.isTree i)).2
  rw [Nat.card_coe_set_eq (C.mark i)] at h
  rw [Nat.odd_iff]
  omega

theorem even_Q [Finite L] [Finite V] (hl : Even (Nat.card L)) : Even C.Q.ncard := by
  let := Fintype.ofFinite L
  rw [Q, Set.ncard_iUnion_of_finite (s := C.cell) (fun _ => Set.toFinite _) C.disjoint,
    finsum_eq_sum_of_fintype, Finset.even_sum_iff_even_card_odd]
  simpa [C.odd_cell, Nat.card_eq_fintype_card] using hl

/-- The matching step in Lemma 8.1(ii). Each actual contact offers two
possible new ends. The offers point to disjoint pairs of labels, and ends
from different contacts cannot coincide. A single choice per contact gives
a matching covering exactly the fixed set and the chosen ends. Every chosen
end is matched to a retained mark in its chosen cell. -/
theorem matchEnds [Finite L] [Finite A] [Finite V]
    (ht : Tough H 2) (hl : Even (Nat.card L)) (ha : Even (Nat.card A))
    (hi : Injective label) (z : A × Bool → V)
    (hz : ∀ p, ∃ x ∈ C.mark (label p), G.Adj (z p) x)
    (ho : ∀ p, z p ∉ C.Q)
    (hd : ∀ ⦃a a' : A⦄, a ≠ a' → ∀ b b', z (a, b) ≠ z (a', b')) :
    ∃ (pick : A → Bool) (N : G.Subgraph), N.IsMatching ∧
      N.verts = C.Q ∪ Set.range (fun a => z (a, pick a)) ∧
      ∀ a, ∃ x ∈ C.mark (label (a, pick a)), N.Adj (z (a, pick a)) x := by
  obtain ⟨M, hM⟩ := choiceGraph_perfectMatching ht (hl.add ha) hi
  obtain ⟨pick, hp⟩ := contactLabels hM
  let endV := fun a => z (a, pick a)
  let cells : L ⊕ A → Set V := Sum.elim C.cell fun a => {endV a}
  let marks : L ⊕ A → Set V := Sum.elim C.mark fun a => {endV a}
  have sep (i : L) (a : A) : Disjoint (C.cell i) {endV a} := by
    refine Set.disjoint_left.mpr ?_
    rintro _ h rfl
    exact ho (a, pick a) (Set.mem_iUnion.mpr ⟨i, h⟩)
  have hdis : Pairwise fun i j => Disjoint (cells i) (cells j) := by
    rintro (i | a) (j | b) h
    · exact C.disjoint (fun he => h (congrArg Sum.inl he))
    · exact sep i b
    · exact (sep j a).symm
    · exact Set.disjoint_singleton.mpr (hd (fun he => h (congrArg Sum.inr he)) _ _)
  have hsub : ∀ i, marks i ⊆ cells i := by
    rintro (i | a)
    · exact Set.subset_union_left
    · exact Set.Subset.rfl
  have hloc : ∀ i, ∀ x ∈ marks i,
      ∃ N : G.Subgraph, N.IsMatching ∧ N.verts = cells i \ {x} := by
    rintro (i | a) x hx
    · exact matchSubdividedTree (C.isTree i) (C.conn i) (C.separate i) (C.adj i) ⟨x, hx⟩
    · change x = endV a at hx
      subst x
      exact ⟨⊥, fun _ h => False.elim h, by simp [cells]⟩
  have ha' (a : A) (i : L) (h : M.Adj (.inr a) (.inl i)) :
      ∃ x ∈ C.mark i, G.Adj (endV a) x := by
    have := Sum.inl.inj (hM.1.eq_of_adj_left h (hp a))
    subst i
    exact hz (a, pick a)
  have he : ∀ ⦃i j⦄, M.Adj i j → ∃ x ∈ marks i, ∃ y ∈ marks j, G.Adj x y := by
    rintro (i | a) (j | b) h
    · exact C.link (M.adj_sub h)
    · obtain ⟨x, hx, hxy⟩ := ha' b i h.symm
      exact ⟨x, hx, endV b, rfl, hxy.symm⟩
    · exact ⟨endV a, rfl, ha' a j h⟩
    · exact False.elim (M.adj_sub h)
  obtain ⟨N, hN, hv, he'⟩ := liftCellMatching hM hdis hsub hloc he
  refine ⟨pick, N, hN, hv.trans ?_, ?_⟩
  · ext x
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨i | a, h⟩
      · exact Or.inl (Set.mem_iUnion.mpr ⟨i, h⟩)
      · exact Or.inr ⟨a, Eq.symm (show x = endV a from h)⟩
    · rintro (h | ⟨a, rfl⟩)
      · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
        exact ⟨.inl i, hi⟩
      · exact ⟨.inr a, rfl⟩
  · intro a
    obtain ⟨x, hx, y, hy, hxy⟩ := he' (hp a)
    change x = endV a at hx
    subst x
    exact ⟨y, hy, hxy⟩

end RetainedCells

private theorem incidence_bound {I Y : Type*} [Finite I] [Finite Y]
    (T : Set I) (R : I → Set Y) {k : ℕ} (hk : ∀ i, (R i).ncard ≤ k) :
    {y | ∃ i ∈ T, y ∈ R i}.ncard ≤ T.ncard * k := by
  let := Fintype.ofFinite T
  have he : {y | ∃ i ∈ T, y ∈ R i} ⊆ ⋃ i : T, R i := by
    rintro y ⟨i, hi, hy⟩
    exact Set.mem_iUnion.mpr ⟨⟨i, hi⟩, hy⟩
  refine (Set.ncard_le_ncard he).trans ((Set.ncard_iUnion_le_of_fintype _).trans ?_)
  exact (Finset.sum_le_sum (s := Finset.univ) (fun (i : T) _ => hk i)).trans (by simp)

section MarkLists

variable {U R X : Type*}

/-- Assign every position a neighboring mark with load at most `k`. In
Section 8 the relation comes from the module factor, `f` is the factor
degree and `k` is the number of copies of each mark. The same choice works
for all cores together. -/
theorem assignMarks [Finite U] [Finite R] (N : U → Set R) {k f : ℕ} (hf : 0 < f)
    (hleft : ∀ u, f ≤ (N u).ncard * k)
    (hright : ∀ r, {u | r ∈ N u}.ncard ≤ f) :
    ∃ assign : U → R, (∀ u, assign u ∈ N u) ∧ ∀ r, {u | assign u = r}.ncard ≤ k := by
  classical
  let t (u : U) : Finset (R × Fin k) := (N u).toFinite.toFinset ×ˢ Finset.univ
  have mem (u : U) (p : R × Fin k) : p ∈ t u ↔ p.1 ∈ N u := by simp [t]
  have hall (s : Finset U) : s.card ≤ (s.biUnion t).card := by
    apply Nat.le_of_mul_le_mul_right _ hf
    apply Finset.card_mul_le_card_mul (fun u p => p ∈ t u)
    · intro u hu
      have inc : t u ⊆ (s.biUnion t).bipartiteAbove (fun x p => p ∈ t x) u :=
        fun p hp => (Finset.mem_bipartiteAbove _).mpr ⟨Finset.mem_biUnion.mpr ⟨u, hu, hp⟩, hp⟩
      refine le_trans ?_ (Finset.card_le_card inc)
      change f ≤ ((N u).toFinite.toFinset ×ˢ (Finset.univ : Finset (Fin k))).card
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin,
        ← Set.ncard_eq_toFinset_card]
      exact hleft u
    · intro p _
      rw [← Set.ncard_coe_finset]
      refine (Set.ncard_le_ncard ?_).trans (hright p.1)
      exact fun u hu => (mem u p).mp ((Finset.mem_bipartiteBelow _).mp hu).2
  obtain ⟨g, hi, hg⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  refine ⟨fun u => (g u).1, fun u => (mem u _).mp (hg u), ?_⟩
  intro r
  let W := {u | (g u).1 = r}
  have hinj : Injective (fun u : W => (g u).2) := by
    intro u v huv
    exact Subtype.ext (hi (Prod.ext (u.2.trans v.2.symm) huv))
  have := Nat.card_le_card_of_injective _ hinj
  rwa [Nat.card_fin] at this

/-- Specialization to the edges of a graph of maximum degree at most `f`.
The inequality on each position in `U` is the integer form of the lower
bound on its neighbors among the marks. -/
theorem assignNeighborMarks [Finite V] {F : SimpleGraph V} (U R : Set V)
    {k f : ℕ} (hf : 0 < f) (hdeg : ∀ r ∈ R, (F.neighborSet r).ncard ≤ f)
    (hl : ∀ u ∈ U, f ≤ (R ∩ F.neighborSet u).ncard * k) :
    ∃ assign : U → R, (∀ u, F.Adj u.val (assign u).val) ∧
      ∀ r, {u | assign u = r}.ncard ≤ k := by
  let N (u : U) : Set R := {r | F.Adj u.val r.val}
  have hleft (u : U) : f ≤ (N u).ncard * k := by
    have heq : Subtype.val '' N u = R ∩ F.neighborSet u.val := by
      ext r
      exact ⟨by rintro ⟨r, hr, rfl⟩; exact ⟨r.2, hr⟩,
        fun h => ⟨⟨r, h.1⟩, h.2, rfl⟩⟩
    rw [← Set.ncard_image_of_injective (N u) Subtype.val_injective, heq]
    exact hl u u.2
  have hright (r : R) : {u | r ∈ N u}.ncard ≤ f :=
    (Set.ncard_le_ncard_of_injOn Subtype.val (fun _ hu => SimpleGraph.Adj.symm hu)
      Subtype.val_injective.injOn).trans (hdeg r r.2)
  exact assignMarks N hf hleft hright

/-- Given a load bound per mark and an upper bound on the number of marks
in each cell, take a list of positions with distinct cell labels. -/
theorem distinctCellList [Finite U] [Finite R] [Finite L]
    (assign : U → R) (cell : R → L) (P : Set U) {k b n : ℕ}
    (hload : ∀ r, {u | assign u = r}.ncard ≤ k)
    (hsize : ∀ i, {r | cell r = i}.ncard ≤ b)
    (hpos : 0 < b * k) (hlarge : n * (b * k) ≤ P.ncard) :
    ∃ z : Fin n → U, (∀ j, z j ∈ P) ∧ Injective (fun j => cell (assign (z j))) := by
  let D := (cell ∘ assign) '' P
  have hcell (i : L) : {u | cell (assign u) = i}.ncard ≤ b * k := by
    have hu := incidence_bound {r | cell r = i} (fun r => {u | assign u = r}) hload
    refine (Set.ncard_le_ncard ?_).trans (hu.trans (Nat.mul_le_mul_right k (hsize i)))
    exact fun u h => ⟨assign u, h, rfl⟩
  have he := incidence_bound D (fun i => {u | cell (assign u) = i}) hcell
  have hd : n ≤ D.ncard := by
    apply Nat.le_of_mul_le_mul_right _ hpos
    refine hlarge.trans ((Set.ncard_le_ncard ?_).trans he)
    exact fun u h => ⟨_, ⟨u, h, rfl⟩, rfl⟩
  let := Fintype.ofFinite D
  obtain ⟨pick⟩ : Nonempty (Fin n ↪ D) :=
    Function.Embedding.nonempty_iff_card_le.mpr (by simpa using hd)
  have pick_mem (j : Fin n) : ∃ u ∈ P, cell (assign u) = (pick j).val := (pick j).2
  choose z hz heq using pick_mem
  refine ⟨z, hz, ?_⟩
  intro i j hij
  exact pick.injective (Subtype.ext ((heq i).symm.trans (hij.trans (heq j))))

/-- Simultaneous lists for all possible positions, before sampling. The
number of lists using a mark is bounded by the assigned load times the
number of positions allowing any one displaced end. -/
theorem prepareMarkLists [Finite V] [Finite L] [Finite X]
    {F : SimpleGraph V} (U R : Set V) (cell : R → L) (P : X → Set U)
    {k f b n a : ℕ} (hf : 0 < f)
    (hdeg : ∀ r ∈ R, (F.neighborSet r).ncard ≤ f)
    (hl : ∀ u ∈ U, f ≤ (R ∩ F.neighborSet u).ncard * k)
    (hsize : ∀ i, {r | cell r = i}.ncard ≤ b)
    (hpos : 0 < b * k) (hlarge : ∀ x, n * (b * k) ≤ (P x).ncard)
    (hocc : ∀ u, {x | u ∈ P x}.ncard ≤ a) :
    ∃ (assign : U → R) (z : X → Fin n → U),
      (∀ u, F.Adj u.val (assign u).val) ∧
      (∀ r, {u | assign u = r}.ncard ≤ k) ∧
      (∀ x j, z x j ∈ P x) ∧
      (∀ x, Injective fun j => cell (assign (z x j))) ∧
      (∀ r, {x | ∃ j, assign (z x j) = r}.ncard ≤ k * a) ∧
      (∀ i, {x | ∃ j, cell (assign (z x j)) = i}.ncard ≤ b * (k * a)) := by
  obtain ⟨assign, hadj, hload⟩ := assignNeighborMarks U R hf hdeg hl
  choose z hz hi using fun x =>
    distinctCellList assign cell (P x) hload hsize hpos (hlarge x)
  have hr (r : R) : {x | ∃ j, assign (z x j) = r}.ncard ≤ k * a := by
    have hu := incidence_bound {u | assign u = r} (fun u => {x | u ∈ P x}) hocc
    refine (Set.ncard_le_ncard ?_).trans (hu.trans (Nat.mul_le_mul_right a (hload r)))
    rintro x ⟨j, hj⟩
    exact ⟨z x j, hj, hz x j⟩
  refine ⟨assign, z, hadj, hload, hz, hi, hr, ?_⟩
  intro i
  have hc := incidence_bound {r | cell r = i} (fun r => {x | ∃ j, assign (z x j) = r}) hr
  refine (Set.ncard_le_ncard ?_).trans (hc.trans (Nat.mul_le_mul_right _ (hsize i)))
  rintro x ⟨j, hj⟩
  exact ⟨assign (z x j), hj, j, rfl⟩

end MarkLists

section Contacts

variable {X S : Type*} {G : SimpleGraph V} {C : RetainedCells G H}

/-- The two saved offers at each possible position. The touched strands are
recorded before the actual contacts become known. The fields describe the
positions and the incidences used in the matching step. -/
structure ContactOffers (C : RetainedCells G H) (X S : Type*) where
  label : X × Bool → L
  distinct : ∀ u, Injective fun b => label (u, b)
  x : X → V
  z : X × Bool → V
  different : ∀ p, x p.1 ≠ z p
  available : ∀ p, ∃ y ∈ C.mark (label p), G.Adj (z p) y
  strands : S → Set V
  apart : Pairwise fun i j => Disjoint (strands i) (strands j)
  outside : ∀ i, Disjoint (strands i) C.Q
  touch : X × Bool → Set S
  hasX : ∀ p, ∃ i ∈ touch p, x p.1 ∈ strands i
  hasZ : ∀ p, ∃ i ∈ touch p, z p ∈ strands i

namespace ContactOffers

variable (F : ContactOffers C X S)

def labels (u : X) : Set L := Set.range fun b => F.label (u, b)

def affected (u : X) : Set S := ⋃ b, F.touch (u, b)

/-- If every touched strand has a vertex near the proposed position,
its order times an upper bound on the number of nearby positions bounds
its incidence over all lists. -/
theorem strand_incidence_bound [Finite X] [Finite V] {n l a : ℕ}
    (strands : S → Set V) (touch : X → Fin n → Set S) (near : V → Set X)
    (hsize : ∀ s, (strands s).ncard ≤ l)
    (hnear : ∀ v, (near v).ncard ≤ a)
    (hmeet : ∀ u j, ∀ s ∈ touch u j, ∃ v ∈ strands s, u ∈ near v) :
    ∀ s, {u | ∃ j, s ∈ touch u j}.ncard ≤ l * a := by
  intro s
  refine (Set.ncard_le_ncard ?_).trans
    ((incidence_bound (strands s) near hnear).trans (Nat.mul_le_mul_right _ (hsize s)))
  rintro u ⟨j, hj⟩
  exact hmeet u j s hj

/-- Save two sampled entries on every list, keeping the recorded position
and the strands of that very entry. The label and strand incidence bounds
survive the selection. The sample and the original strand data are inputs. -/
theorem saveOffers [Finite X] {n k d r : ℕ} (U R : Set V)
    (assign : U → R) (cell : R → L) (z : X → Fin n → U) (x : X → V)
    (sample : Set R) (strands : S → Set V) (touch : X → Fin n → Set S)
    (hadj : ∀ u : U, G.Adj u.val (assign u).val)
    (hi : ∀ u, Injective fun j => cell (assign (z u j)))
    (hk : ∀ i, {u | ∃ j, cell (assign (z u j)) = i}.ncard ≤ k)
    (hkeep : ∀ y ∈ sample, y.val ∈ C.mark (cell y))
    (hs : ∀ u, 2 ≤ {j | assign (z u j) ∈ sample}.ncard)
    (hne : ∀ u j, x u ≠ (z u j).val)
    (hapart : Pairwise fun i j => Disjoint (strands i) (strands j))
    (hout : ∀ i, Disjoint (strands i) C.Q)
    (hx : ∀ u j, ∃ i ∈ touch u j, x u ∈ strands i)
    (hz : ∀ u j, ∃ i ∈ touch u j, (z u j).val ∈ strands i)
    (hd : ∀ u j, (touch u j).ncard ≤ d)
    (hr : ∀ s, {u | ∃ j, s ∈ touch u j}.ncard ≤ r) :
    ∃ (F : ContactOffers C X S) (entry : X → Bool → Fin n),
      F.x = x ∧ F.strands = strands ∧
      (∀ u b, assign (z u (entry u b)) ∈ sample ∧
        F.z (u, b) = (z u (entry u b)).val ∧
        F.label (u, b) = cell (assign (z u (entry u b))) ∧
        F.touch (u, b) = touch u (entry u b)) ∧
      (∀ p, (F.touch p).ncard ≤ d) ∧
      (∀ s, {u | s ∈ F.affected u}.ncard ≤ r) ∧
      (∀ i, {u | i ∈ F.labels u}.ncard ≤ k) := by
  have two (u : X) : ∃ e : Bool → Fin n, Injective e ∧
      ∀ b, assign (z u (e b)) ∈ sample := by
    obtain ⟨i, hi, j, hj, hne⟩ := (Set.one_lt_ncard (Set.toFinite _)).mp (hs u)
    refine ⟨fun b => if b then j else i, ?_, ?_⟩
    · rintro (_ | _) (_ | _) h
      · rfl
      · exact (hne h).elim
      · exact (hne h.symm).elim
      · rfl
    · rintro (_ | _)
      · exact hi
      · exact hj
  choose entry he hmem using two
  let E := fun p : X × Bool => entry p.1 p.2
  let F : ContactOffers C X S := {
    label := fun p => cell (assign (z p.1 (E p)))
    distinct := fun u => (hi u).comp (he u)
    x := x
    z := fun p => (z p.1 (E p)).val
    different := fun p => hne p.1 (E p)
    available := fun p =>
      ⟨_, hkeep _ (hmem p.1 p.2), hadj (z p.1 (E p))⟩
    strands := strands
    apart := hapart
    outside := hout
    touch := fun p => touch p.1 (E p)
    hasX := fun p => hx p.1 (E p)
    hasZ := fun p => hz p.1 (E p) }
  refine ⟨F, entry, rfl, rfl, fun u b => ⟨hmem u b, rfl, rfl, rfl⟩,
    fun p => hd p.1 (E p), ?_, ?_⟩
  · intro s
    refine (Set.ncard_le_ncard ?_).trans (hr s)
    intro u hu
    obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hu
    exact ⟨entry u b, hb⟩
  · intro i
    refine (Set.ncard_le_ncard ?_).trans (hk i)
    rintro u ⟨b, hb⟩
    exact ⟨entry u b, hb⟩

/-- Two positions conflict if their saved offers share a label or touch a
common original strand. Pull this relation back along the map from contacts
to positions. It includes a position's conflict with itself. -/
def Conflict (u v : X) : Prop :=
  (∃ i ∈ F.labels u, i ∈ F.labels v) ∨ (∃ s ∈ F.affected u, s ∈ F.affected v)

theorem conflict_refl (u : X) : F.Conflict u u :=
  Or.inl ⟨F.label (u, false), ⟨false, rfl⟩, ⟨false, rfl⟩⟩

theorem conflict_symm {u v : X} (h : F.Conflict u v) : F.Conflict v u := by
  rcases h with ⟨i, hu, hv⟩ | ⟨s, hu, hv⟩
  · exact Or.inl ⟨i, hv, hu⟩
  · exact Or.inr ⟨s, hv, hu⟩

/-- Count conflicts with one contact. Each of its two offers touches at most
`d` strands. A strand occurs at at most `r` positions and a label at at most
`k` positions. At most `t` contacts use each position. -/
theorem ncard_conflicts [Finite L] [Finite X] [Finite S] [Finite A]
    (pos : A → X) {d r k t : ℕ}
    (hd : ∀ p, (F.touch p).ncard ≤ d)
    (hr : ∀ s, {u | s ∈ F.affected u}.ncard ≤ r)
    (hk : ∀ i, {u | i ∈ F.labels u}.ncard ≤ k)
    (ht : ∀ u, {a | pos a = u}.ncard ≤ t) (a : A) :
    {a' | F.Conflict (pos a) (pos a')}.ncard ≤ (2 * d * r + 2 * k) * t := by
  let u := pos a
  let B : Set X := {v | F.Conflict u v}
  have hl : (F.labels u).ncard = 2 := by
    rw [labels, Set.ncard_range_of_injective (F.distinct u)]
    simp
  have hs : (F.affected u).ncard ≤ 2 * d := by
    refine (Set.ncard_iUnion_le_of_fintype (fun b => F.touch (u, b))).trans ?_
    exact (Finset.sum_le_sum (s := Finset.univ) (fun b _ => hd (u, b))).trans (by simp)
  have h₁ := incidence_bound (F.labels u) (fun i => {v | i ∈ F.labels v}) hk
  have h₂ := incidence_bound (F.affected u) (fun s => {v | s ∈ F.affected v}) hr
  have hb : B.ncard ≤ 2 * d * r + 2 * k := by
    rw [add_comm]
    refine (Set.ncard_union_le {v | ∃ i ∈ F.labels u, i ∈ F.labels v}
      {v | ∃ s ∈ F.affected u, s ∈ F.affected v}).trans ?_
    exact Nat.add_le_add (hl ▸ h₁) (h₂.trans (Nat.mul_le_mul_right r hs))
  have h₃ := incidence_bound B (fun v => {b | pos b = v}) ht
  have hsub : {b | F.Conflict (pos a) (pos b)} ⊆ {b | ∃ v ∈ B, pos b = v} :=
    fun b h => ⟨pos b, h, rfl⟩
  exact (Set.ncard_le_ncard hsub).trans (h₃.trans (Nat.mul_le_mul_right t hb))

/-- Index the two new end vertices by false for the fixed end and true for
the displaced end. The second Boolean selects the offer. -/
def endpoint (u : X) (b : Bool) : Bool → V
  | false => F.x u
  | true => F.z (u, b)

private theorem endpoint_mem (u : X) (b c : Bool) :
    ∃ i ∈ F.touch (u, b), F.endpoint u b c ∈ F.strands i := by
  cases c
  · exact F.hasX (u, b)
  · exact F.hasZ (u, b)

theorem disjoint_touch {u v : X} (h : ¬ F.Conflict u v) (b c : Bool) :
    Disjoint (F.touch (u, b)) (F.touch (v, c)) := by
  exact Set.disjoint_left.mpr fun i hi hi' =>
    h (Or.inr ⟨i, Set.mem_iUnion.mpr ⟨b, hi⟩, Set.mem_iUnion.mpr ⟨c, hi'⟩⟩)

theorem endpoint_ne {u v : X} (h : ¬ F.Conflict u v) (b c i j : Bool) :
    F.endpoint u b i ≠ F.endpoint v c j := by
  obtain ⟨s, hs, h₁⟩ := F.endpoint_mem u b i
  obtain ⟨t, ht, h₂⟩ := F.endpoint_mem v c j
  have hn := (F.disjoint_touch h b c).ne_of_mem hs ht
  exact (F.apart hn).ne_of_mem h₁ h₂

/-- For every even set of nonconflicting contacts the same choices give
pairwise disjoint sets of strands, distinct new end vertices, and the required
matching. This assertion concerns the saved offers. The construction of their
rotation sequences is a separate step. -/
theorem matchCompatible [Finite L] [Finite A] [Finite V] (ht : Tough H 2)
    (hl : Even (Nat.card L)) (pos : A → X) (U : Set A) (hu : Even U.ncard)
    (hfree : U.Pairwise fun a b => ¬ F.Conflict (pos a) (pos b)) :
    ∃ (pick : U → Bool) (N : G.Subgraph),
      (Pairwise fun a b : U =>
        Disjoint (F.touch (pos a, pick a)) (F.touch (pos b, pick b))) ∧
      Injective (fun p : U × Bool => F.endpoint (pos p.1) (pick p.1) p.2) ∧
      N.IsMatching ∧ N.verts = C.Q ∪ Set.range (fun a : U => F.z (pos a, pick a)) ∧
      ∀ a : U, ∃ y ∈ C.mark (F.label (pos a, pick a)), N.Adj (F.z (pos a, pick a)) y := by
  let loc : U × Bool → X × Bool := fun p => (pos p.1, p.2)
  have hc : Pairwise fun a b : U => ¬ F.Conflict (pos a) (pos b) := by
    intro a b hab
    exact hfree a.2 b.2 (fun h => hab (Subtype.ext h))
  have hi : Injective (F.label ∘ loc) := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ he
    change F.label (pos a, b) = F.label (pos a', b') at he
    by_cases h : a = a'
    · subst a'
      exact Prod.ext rfl (F.distinct (pos a) he)
    · exact (hc h (Or.inl ⟨_, ⟨b, rfl⟩, ⟨b', he.symm⟩⟩)).elim
  have ho (p : U × Bool) : F.z (loc p) ∉ C.Q := by
    obtain ⟨i, _, hi⟩ := F.hasZ (loc p)
    exact Set.disjoint_left.mp (F.outside i) hi
  obtain ⟨pick, N, hm, hv, hmatch⟩ :=
    C.matchEnds ht hl (show Even (Nat.card U) from hu) hi (F.z ∘ loc)
      (fun p => F.available (loc p)) ho
      (fun _ _ h b b' => F.endpoint_ne (hc h) b b' true true)
  refine ⟨pick, N, fun a b h => F.disjoint_touch (hc h) (pick a) (pick b),
    ?_, hm, hv, hmatch⟩
  rintro ⟨a, i⟩ ⟨b, j⟩ he
  by_cases h : a = b
  · subst b
    cases i <;> cases j
    · rfl
    · exact (F.different (pos a, pick a) he).elim
    · exact (F.different (pos a, pick a) he.symm).elim
    · rfl
  · exact (F.endpoint_ne (hc h) _ _ _ _ he).elim

end ContactOffers

end Contacts

end Chvatal
