import Chvatal.Cuts.LeafTransfer
import Chvatal.Cuts.Tail
import Chvatal.Cuts.Target
import Chvatal.Factor
import Chvatal.IndependentLists
import Chvatal.Join
import Chvatal.Join.Complete
import Chvatal.Join.Enlarge
import Chvatal.Join.Local
import Chvatal.Join.Matches
import Chvatal.Join.Mixed
import Chvatal.Join.Select
import Chvatal.LocalLemma.Sampling
import Chvatal.Outside
import Chvatal.ShortTrees
import Chvatal.Thinning.Tails
import V49Part1

/- Chvatal.V49.Factor.Cut -/
section

/-!
# Saving one incidence for every component meeting the first independent set

Keep a single dart from I into each component of the graph outside X ∪ Y
that I can reach by an edge. Delete X and the far endpoint of every other
dart from I outside X. A kept dart can lose its far endpoint to a deleted
dart, which only helps the separation argument.
-/

namespace Chvatal.V49.Factor

open SimpleGraph Chvatal.Factor

variable {V : Type*} (G : SimpleGraph V) (X Y I : Set V)

abbrev Parts := (G.induce (X ∪ Y)ᶜ).ConnectedComponent

def touched : Set (Parts G X Y) :=
  {C | ∃ d : G.Dart, d.fst ∈ I ∧ ∃ hu : d.snd ∈ (X ∪ Y)ᶜ,
    (G.induce (X ∪ Y)ᶜ).connectedComponentMk ⟨d.snd,hu⟩ = C}

variable {G X Y I}

noncomputable def pick (C : touched G X Y I) : G.Dart :=
  Classical.choose C.property

lemma picked (C : touched G X Y I) :
    (pick C).fst ∈ I ∧ ∃ hu : (pick C).snd ∈ (X ∪ Y)ᶜ,
      (G.induce (X ∪ Y)ᶜ).connectedComponentMk ⟨(pick C).snd,hu⟩ = C.val :=
  Classical.choose_spec C.property

lemma pick_inj : Function.Injective (pick (G := G) (X := X) (Y := Y) (I := I)) := by
  intro C D h
  obtain ⟨hc,he⟩ := (picked C).2
  obtain ⟨hd,hf⟩ := (picked D).2
  apply Subtype.ext
  exact he.symm.trans ((congrArg (G.induce (X ∪ Y)ᶜ).connectedComponentMk
    (Subtype.ext (congrArg (fun d : G.Dart ↦ d.snd) h))).trans hf)

variable (G X Y I)

def keep : Set G.Dart := Set.range (pick (G := G) (X := X) (Y := Y) (I := I))

def cut : Set V := X ∪ (fun d : G.Dart ↦ d.snd) '' (cost G X I \ keep G X Y I)

variable {G X Y I}

theorem cut_cost [Finite V] (G : SimpleGraph V) (X Y I : Set V) :
    (cut G X Y I).ncard + (touched G X Y I).ncard ≤
      X.ncard + (cost G X I).ncard := by
  have hs : keep G X Y I ⊆ cost G X I := by
    rintro _ ⟨C,rfl⟩
    obtain ⟨h,hu,_⟩ := picked C
    exact ⟨h, fun hx ↦ hu (.inl hx)⟩
  have he : (keep G X Y I).ncard = (touched G X Y I).ncard := by
    rw [keep, Set.ncard_range_of_injective pick_inj, Nat.card_coe_set_eq]
  have hb : (cut G X Y I).ncard ≤ X.ncard + (cost G X I \ keep G X Y I).ncard :=
    (Set.ncard_union_le _ _).trans (Nat.add_le_add (le_refl _) Set.ncard_image_le)
  have := Set.ncard_sdiff_add_ncard_of_subset hs
  omega

lemma live_dart {d : G.Dart} (hd : d.fst ∈ I) (h : d.snd ∉ cut G X Y I) :
    d ∈ keep G X Y I := by
  by_contra he
  exact h (.inr ⟨d, ⟨⟨hd, fun hx ↦ h (.inl hx)⟩, he⟩, rfl⟩)

lemma live_I (hd : Disjoint X Y) (hI : I ⊆ Y) (hi : G.IsIndepSet I) (x : I) :
    x.val ∉ cut G X Y I := by
  rintro (hx | ⟨d,⟨h,_⟩,he⟩)
  · exact Set.disjoint_left.mp hd hx (hI x.property)
  · change d.snd = x.val at he
    exact (G.isIndepSet_iff.mp hi) h.1 (he.symm ▸ x.property) d.adj.ne d.adj

lemma live_part (x : ↥((X ∪ Y)ᶜ))
    (hu : (G.induce (X ∪ Y)ᶜ).connectedComponentMk x ∉ touched G X Y I) :
    x.val ∉ cut G X Y I := by
  rintro (hx | ⟨d,⟨h,_⟩,he⟩)
  · exact x.property (.inl hx)
  · change d.snd = x.val at he
    exact hu ⟨d,h.1,he.symm ▸ x.property,
      congrArg (G.induce (X ∪ Y)ᶜ).connectedComponentMk (Subtype.ext he)⟩

lemma cover (X : Set V) (hc : Y ⊆ I ∪ neighbors G I) :
    Y \ I ⊆ cut G X Y I := by
  intro y hy
  obtain ⟨x,hx,e⟩ := (hc hy.1).resolve_left hy.2
  by_contra hn
  let d : G.Dart := ⟨(x,y),e⟩
  obtain ⟨C,he⟩ := live_dart (d := d) hx hn
  have hu := (picked C).2.choose
  rw [he] at hu
  exact hu (.inr hy.1)

end Chvatal.V49.Factor

end

/- Chvatal.V49.Factor.Labels -/
section

/-!
# Components surviving the incidence cut

Give every vertex of I its own label. Each component outside X ∪ Y takes
the label of the tail of its chosen dart if there is one, and receives a
fresh label otherwise. Every surviving edge preserves labels.
-/

namespace Chvatal.V49.Factor

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {X Y I : Set V}

abbrev Labels (G : SimpleGraph V) (X Y I : Set V) := ↥I ⊕ ↥(touched G X Y I)ᶜ

open scoped Classical in
noncomputable def partLabel (I : Set V) (c : Parts G X Y) : Labels G X Y I :=
  if h : c ∈ touched G X Y I then .inl ⟨(pick ⟨c,h⟩).fst,(picked ⟨c,h⟩).1⟩
  else .inr ⟨c,h⟩

lemma outside (hc : Y ⊆ I ∪ neighbors G I) {x : ↥(cut G X Y I)ᶜ} (hx : x.val ∉ I) :
    x.val ∈ (X ∪ Y)ᶜ :=
  fun h ↦ x.property (h.elim Or.inl (fun hy ↦ cover X hc ⟨hy,hx⟩))

open scoped Classical in
noncomputable def label (hc : Y ⊆ I ∪ neighbors G I) (x : ↥(cut G X Y I)ᶜ) :
    Labels G X Y I :=
  if hx : x.val ∈ I then .inl ⟨x.val,hx⟩ else
    partLabel I ((G.induce (X ∪ Y)ᶜ).connectedComponentMk ⟨x.val,outside hc hx⟩)

lemma label_adj_left (hc : Y ⊆ I ∪ neighbors G I) (hI : I ⊆ Y)
    {x y : ↥(cut G X Y I)ᶜ} (e : G.Adj x.val y.val) (hx : x.val ∈ I) :
    label hc x = label hc y := by
  classical
  let d : G.Dart := ⟨(x.val,y.val),e⟩
  obtain ⟨C,he⟩ := live_dart (d := d) hx y.property
  obtain ⟨hu,hc'⟩ := (picked C).2
  have hu' : y.val ∈ (X ∪ Y)ᶜ := by rw [he] at hu; exact hu
  have hC : (G.induce (X ∪ Y)ᶜ).connectedComponentMk ⟨y.val,hu'⟩ = C.val :=
    (congrArg (G.induce (X ∪ Y)ᶜ).connectedComponentMk
      (Subtype.ext (congrArg (fun d : G.Dart ↦ d.snd) he.symm))).trans hc'
  have hy : y.val ∉ I := fun h ↦ hu' (.inr (hI h))
  rw [label, dite_eq_left hx, label, dite_eq_right hy, hC, partLabel, dite_eq_left C.property]
  exact congrArg Sum.inl (Subtype.ext (congrArg (fun d : G.Dart ↦ d.fst) he.symm))

lemma label_adj (hc : Y ⊆ I ∪ neighbors G I) (hI : I ⊆ Y)
    {x y : ↥(cut G X Y I)ᶜ} (e : G.Adj x.val y.val) : label hc x = label hc y := by
  classical
  by_cases hx : x.val ∈ I
  · exact label_adj_left hc hI e hx
  by_cases hy : y.val ∈ I
  · exact (label_adj_left hc hI e.symm hy).symm
  have he : (G.induce (X ∪ Y)ᶜ).Adj ⟨x.val, outside hc hx⟩ ⟨y.val, outside hc hy⟩ := e
  rw [label, dite_eq_right hx, label, dite_eq_right hy, ConnectedComponent.sound he.reachable]

lemma label_onto (hd : Disjoint X Y) (hc : Y ⊆ I ∪ neighbors G I)
    (hI : I ⊆ Y) (hi : G.IsIndepSet I) : Function.Surjective (label (X := X) hc) := by
  classical
  rintro (x | ⟨C,hC⟩)
  · refine ⟨⟨x.val,live_I hd hI hi x⟩,?_⟩
    rw [label, dite_eq_left x.property]
  · obtain ⟨v,rfl⟩ := C.exists_rep
    have hu : v.val ∉ I := fun h ↦ v.property (.inr (hI h))
    refine ⟨⟨v.val,live_part v hC⟩,?_⟩
    rw [label,dite_eq_right hu,partLabel]
    split
    · exact (hC ‹_›).elim
    · rfl

/-- Count vertices of I and untouched components simultaneously. -/
theorem separated [Finite V] (hd : Disjoint X Y) (hc : Y ⊆ I ∪ neighbors G I)
    (hI : I ⊆ Y) (hi : G.IsIndepSet I) :
    I.ncard + (touched G X Y I)ᶜ.ncard ≤
      Nat.card (G.induce (cut G X Y I)ᶜ).ConnectedComponent := by
  let H := G.induce (cut G X Y I)ᶜ
  have hw (x y : ↥(cut G X Y I)ᶜ) (p : H.Walk x y) : label hc x = label hc y := by
    induction p with
    | nil => rfl
    | @cons u v _ e _ ih =>
      exact (label_adj hc hI (x := u) (y := v) e).trans ih
  let f : H.ConnectedComponent → Labels G X Y I :=
    ConnectedComponent.lift (label hc) (fun u v p _ ↦ hw u v p)
  have hf : Function.Surjective f := by
    intro z
    obtain ⟨x,hx⟩ := label_onto hd hc hI hi z
    exact ⟨H.connectedComponentMk x,hx⟩
  have := Nat.card_le_card_of_surjective f hf
  rwa [Labels,Nat.card_sum,Nat.card_coe_set_eq,Nat.card_coe_set_eq] at this

end Chvatal.V49.Factor

end

/- Chvatal.V49.Factor.Peel -/
section

/-!
# Counting the later independent sets in the regular factor argument

We adapt the independent sets in the proof of the Enomoto–Jackson–Katerinis–Saito
theorem (see *Factors and Graphic Parameters*, §3.1, Theorem 3.1.2).
After peeling off a maximal independent set each vertex still present has at
least one new neighbor outside the remaining set. After k steps any remaining
vertices already pay for themselves, so the coarse obstruction in
§2 of the formalization suffices without a minimality or parity argument.
-/

namespace Chvatal.V49.Factor

open SimpleGraph Chvatal.Factor

variable {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ} {X Y I : Set V}

/-- Expansion by k also holds on orders between k + 1 and 2k. -/
theorem expand (h : Tough G k) (hn : k + 1 ≤ Nat.card V) (hi : G.IsIndepSet I) :
    k * I.ncard ≤ (neighbors G I).ncard := by
  by_cases hg : G = ⊤
  · subst G
    rcases I.eq_empty_or_nonempty with hI | ⟨x, hx⟩
    · simp [hI]
    have he : I = {x} := by
      exact Set.eq_singleton_iff_unique_mem.mpr ⟨hx, fun y hy ↦ by
        by_contra hne
        exact ((⊤ : SimpleGraph V).isIndepSet_iff.mp hi) hy hx hne (top_adj _ _ |>.mpr hne)⟩
    rw [he, Set.ncard_singleton, mul_one, neighbors_singleton, SimpleGraph.neighborSet_top]
    have := Set.ncard_compl_add_ncard ({x} : Set V)
    rw [Set.ncard_singleton] at this
    omega
  · have := h.order_of_not_top hg
    exact h.independent_expansion (by omega) hi

theorem cost_split (G : SimpleGraph V) (X : Set V) (hI : I ⊆ Y) :
    (cost G X Y).ncard = (cost G X I).ncard + (cost G X (Y \ I)).ncard := by
  have he : cost G X Y = cost G X I ∪ cost G X (Y \ I) := by
    ext d
    simp only [cost, Set.mem_ofPred_eq, Set.mem_union, Set.mem_sdiff]
    have : d.fst ∈ I → d.fst ∈ Y := fun hi ↦ hI hi
    tauto
  rw [he, Set.ncard_union_eq (Set.disjoint_left.mpr fun _ h h' ↦ h'.1.2 h.1)]

lemma pay (h : Tough G k) (hn : k + 1 ≤ Nat.card V) (hi : G.IsIndepSet I) (X : Set V) :
    k * I.ncard ≤ X.ncard + (cost G X I).ncard := by
  have hs : neighbors G I ⊆ X ∪ (fun d : G.Dart ↦ d.snd) '' (cost G X I) := by
    rintro y ⟨x,hx,e⟩
    by_cases hy : y ∈ X
    · exact .inl hy
    · exact .inr ⟨⟨(x,y),e⟩, ⟨hx, hy⟩, rfl⟩
  exact (expand h hn hi).trans ((Set.ncard_le_ncard hs).trans
    ((Set.ncard_union_le _ _).trans (Nat.add_le_add (le_refl _) Set.ncard_image_le)))

lemma gain (hd : Disjoint X Y) (hI : I ⊆ Y)
    (hc : Y ⊆ I ∪ neighbors G I) {x : V} (hx : x ∈ Y \ I) :
    (G.neighborSet x \ (X ∪ Y)).ncard + 1 ≤
      (G.neighborSet x \ (X ∪ (Y \ I))).ncard := by
  obtain ⟨y,hy,e⟩ := (hc hx.1).resolve_left hx.2
  have hs : insert y (G.neighborSet x \ (X ∪ Y)) ⊆
      G.neighborSet x \ (X ∪ (Y \ I)) := by
    rintro z (rfl | ⟨hz,hz'⟩)
    · exact ⟨e.symm, fun h ↦ h.elim (fun h' ↦ Set.disjoint_left.mp hd h' (hI hy))
        (fun h' ↦ h'.2 hy)⟩
    · exact ⟨hz, fun h ↦ hz' (h.imp_right fun h' ↦ h'.1)⟩
  have hn : y ∉ G.neighborSet x \ (X ∪ Y) := fun h ↦ h.2 (.inr (hI hy))
  simpa only [Set.ncard_insert_of_notMem hn] using Set.ncard_le_ncard hs

/-- Each layer of an independent-set decomposition needs at most one copy
of X in the incidence bound. The stopping condition counts neighbors from
earlier layers. -/
theorem peel (h : Tough G k) (hn : k + 1 ≤ Nat.card V) (m : ℕ) (hd : Disjoint X Y)
    (hb : ∀ x ∈ Y, k ≤ (G.neighborSet x \ (X ∪ Y)).ncard + m) :
    k * Y.ncard ≤ m * X.ncard + (cost G X Y).ncard := by
  induction m generalizing Y with
  | zero =>
    rw [Nat.zero_mul, zero_add]
    apply cost_high
    intro x hx
    specialize hb x hx
    rw [add_zero] at hb
    exact hb.trans (Set.ncard_le_ncard
      (fun _ hz ↦ ⟨hz.1,fun e ↦ hz.2 (.inl e)⟩))
  | succ m ih =>
    obtain ⟨I,hI,hi,hc⟩ := independent_dominating G Y
    have hr := ih (hd.mono_right (Set.sdiff_subset (t := I))) (fun x hx ↦ by
      have := gain hd hI hc hx
      specialize hb x hx.1
      omega)
    have h₁ := pay h hn hi X
    rw [cost_split G X hI, Nat.succ_mul]
    conv_lhs => rw [← Set.ncard_sdiff_add_ncard_of_subset hI, Nat.mul_add]
    omega

end Chvatal.V49.Factor

end

/- Chvatal.V49.Factor -/
section

/-!
# The even-degree case of the Enomoto–Jackson–Katerinis–Saito theorem

The factor obstruction charges two units beyond the degree deficit. Counting
the first independent set pays for every component except possibly one.
Counting the later independent sets then rules out the obstruction. The
argument uses the ordinary perfect matching theorem via Chvatal.Factor.

The independent sets and incidence cut follow the proof of Theorem 3.1.2
in Qinglin Roger Yu and Guizhen Liu, *Graph Factors and Matching Extensions*
(2009), §3.1, pp. 78–81, https://doi.org/10.1007/978-3-540-93952-8.
Here the first layer can lose one component, and the later layers stop
after k rounds even when the remaining set is nonempty.
-/

namespace Chvatal

open SimpleGraph Factor

variable {V : Type*} [Finite V] {G : SimpleGraph V} {k f t : ℕ} {X Y I : Set V}

namespace V49.Factor

/-- If there are at least two components outside X ∪ Y, the incidence cut
pays for all the labels even when it leaves only one component. -/
lemma label_bound (h : Tough G k) (hk : 0 < k) (hd : Disjoint X Y)
    (hc : Y ⊆ I ∪ neighbors G I) (hI : I ⊆ Y) (hi : G.IsIndepSet I)
    (hp : 2 ≤ Nat.card (Parts G X Y)) :
    k * (I.ncard + (touched G X Y I)ᶜ.ncard) ≤ (cut G X Y I).ncard := by
  by_cases hb : 2 ≤ I.ncard + (touched G X Y I)ᶜ.ncard
  · have hs := separated hd hc hI hi
    exact (Nat.mul_le_mul_left k hs).trans (h _ (hb.trans hs))
  have hs : X ∪ (Y \ I) ⊆ cut G X Y I :=
    Set.union_subset (fun _ hx ↦ .inl hx) (cover X hc)
  have he := Set.ncard_le_ncard hs
  rw [Set.ncard_union_eq (hd.mono_right Set.sdiff_subset)] at he
  have hh := (Nat.mul_le_mul_left k hp).trans (h (X ∪ Y) hp)
  rw [Set.ncard_union_eq hd] at hh
  have := Set.ncard_sdiff_add_ncard_of_subset hI
  refine (Nat.mul_le_mul_left k (show I.ncard + (touched G X Y I)ᶜ.ncard ≤ 1 by omega)).trans ?_
  rw [mul_one]
  omega

lemma first (h : Tough G k) (hk : 0 < k) (hn : k + 1 ≤ Nat.card V) (hd : Disjoint X Y)
    (hc : Y ⊆ I ∪ neighbors G I) (hI : I ⊆ Y) (hi : G.IsIndepSet I) :
    k * I.ncard + Nat.card (Parts G X Y) ≤ X.ncard + (cost G X I).ncard + 1 := by
  by_cases hp : 2 ≤ Nat.card (Parts G X Y)
  · have hh := label_bound h hk hd hc hI hi hp
    rw [Nat.mul_add] at hh
    have hu := Nat.le_mul_of_pos_left (touched G X Y I)ᶜ.ncard hk
    have he := Set.ncard_compl_add_ncard (touched G X Y I)
    have := cut_cost G X Y I
    omega
  · have := pay h hn hi X
    omega

/-- The incidence inequality complementary to the matching obstruction. -/
theorem incidence (h : Tough G k) (hk : 0 < k) (hn : k + 1 ≤ Nat.card V)
    (hd : Disjoint X Y) :
    k * Y.ncard + Nat.card (G.induce (X ∪ Y)ᶜ).ConnectedComponent ≤
      k * X.ncard + (cost G X Y).ncard + 1 := by
  obtain ⟨I,hI,hi,hc⟩ := independent_dominating G Y
  have ha := first h hk hn hd hc hI hi
  have hb := peel h hn (k - 1) (hd.mono_right (Set.sdiff_subset (t := I))) (fun x hx ↦ by
    have := gain hd hI hc hx
    omega)
  have he : (k - 1) * X.ncard + X.ncard = k * X.ncard := by
    rw [← Nat.succ_mul, show (k - 1).succ = k by omega]
  rw [cost_split G X hI]
  conv_lhs => lhs; rw [← Set.ncard_sdiff_add_ncard_of_subset hI, Nat.mul_add]
  unfold Parts at ha
  omega

end V49.Factor

/-- A k-tough graph of order at least k + 1 has a k-factor for even k > 0. -/
theorem Tough.even_factor_linear (h : Tough G t) (hn : f + 1 ≤ Nat.card V)
    (hf : 0 < f) (he : Even f) (ht : f ≤ t) :
    ∃ H : SimpleGraph V, H ≤ G ∧ ∀ x, (H.neighborSet x).ncard = f := by
  apply exists_regular_of_matching
  by_contra hm
  have hh := h.weaken ht
  have hd : ∀ x : V, (G.neighborSet x).Nonempty := by
    intro x
    have hi : G.IsIndepSet {x} := G.isIndepSet_iff.mpr (by simp)
    have := V49.Factor.expand hh hn hi
    rw [Set.ncard_singleton, mul_one, neighbors_singleton] at this
    exact (Set.ncard_pos (s := G.neighborSet x)).mp (hf.trans_le this)
  obtain ⟨X,Y,hxy,hbad⟩ := obstruction hf he hd hm
  have := V49.Factor.incidence hh hf hn hxy
  omega

end Chvatal

end

/- Chvatal.V49.Factor.Draws -/
section

/-!
# Factor degrees in the numerical construction

The second auxiliary factor on a module has degree t₂, the full
toughness guaranteed for that module. The factors on a core and on
the inner reserve also use the full toughness.
-/

namespace Chvatal.V49.Quant

open SimpleGraph

variable {V : Type*} [Finite V] {G : SimpleGraph V}

/-- The initial degree-10⁹ factor before the first sampling. -/
theorem initial_factor (h : Tough G t₀) (hn : f₀ + 1 ≤ Nat.card V) :
    ∃ H : SimpleGraph V, H ≤ G ∧ ∀ x, (H.neighborSet x).ncard = f₀ :=
  h.even_factor_linear hn (by decide) (by rw [Nat.even_iff]; decide) (by decide)

/-- Both factors on a module, without a disjointness requirement. -/
theorem module_factors (h : Tough G t₂) (hn : m₀ ≤ Nat.card V) :
    (∃ H : SimpleGraph V, H ≤ G ∧ ∀ x, (H.neighborSet x).ncard = f) ∧
    (∃ K : SimpleGraph V, K ≤ G ∧ ∀ x, (K.neighborSet x).ncard = t₂) := by
  constructor
  · exact h.even_factor_linear ((show f + 1 ≤ m₀ by decide).trans hn)
      (by decide) (by rw [Nat.even_iff]; decide) (by decide)
  · exact h.even_factor_linear hn (by decide) (by rw [Nat.even_iff]; decide) le_rfl

theorem core_factor (h : Tough G t₁) (hn : n₀ ≤ Nat.card V) :
    ∃ H : SimpleGraph V, H ≤ G ∧ ∀ x, (H.neighborSet x).ncard = f :=
  h.even_factor_linear ((show f + 1 ≤ n₀ by decide).trans hn)
    (by decide) (by rw [Nat.even_iff]; decide) le_rfl

/-- The factor on the reserve within a module of level at least two. -/
theorem plus_factor (h : Tough G τPlus) (hn : 1081 ≤ Nat.card V) :
    ∃ H : SimpleGraph V, H ≤ G ∧ ∀ x, (H.neighborSet x).ncard = 1080 :=
  h.even_factor_linear hn (by decide) (by rw [Nat.even_iff]) le_rfl

/-- The new degree-10⁹ factor within the sampled set S₀. -/
theorem selected_factor (h : Tough G τ₀) (hn : f₀ + 1 ≤ Nat.card V) :
    ∃ H : SimpleGraph V, H ≤ G ∧ ∀ x, (H.neighborSet x).ncard = f₀ :=
  h.even_factor_linear hn (by decide) (by rw [Nat.even_iff]; decide) (by decide)

end Chvatal.V49.Quant

end

/- Chvatal.V49.Outside -/
section

/-!
# The 1.04 expansion hypothesis for simultaneous edge assignment

The high capacity case allows an almost full new piece whenever
the current set meets less than one percent of a deficient group.
The extra vertices cost at most 1.016 times the demand rate per
new vertex. Expansion by 1.04 times that rate then limits the size
of the final set, uniformly over all cuts of the assignment network.
-/

namespace Chvatal.V49.Outside

open SimpleGraph Chvatal.Outside

variable {V I : Type*} {G : SimpleGraph V} {U C X O : I → Set V}
    {l : I → ℕ} {P M : ℕ} {r : ℝ} {W Y Z : Set V}

structure Input (G : SimpleGraph V) (U C : I → Set V) (l : I → ℕ) (P : ℕ) (r : ℝ) : Prop where
  pos : 1 ≤ r
  size : 10000 * r ≤ P
  demand : ∀ i, l i ≤ r * (U i).ncard
  exceptions : ∀ i, P * (C i).ncard ≤ 2 * l i
  expand : ∀ Y, Pieces G U C Y → 1.04 * r * Y.ncard ≤ (neighbors G Y \ Y).ncard

variable [Finite V]

private lemma extras_after_step (Y Z U X C O : Set V) :
    ((Z ∪ U ∪ O) \ (Y ∪ ((U \ Z) \ (X ∪ C)))).ncard ≤
      (Z \ Y).ncard + (X.ncard + C.ncard + O.ncard) := by
  have hs : ((Z ∪ U ∪ O) \ (Y ∪ ((U \ Z) \ (X ∪ C)))) ⊆
      (Z \ Y) ∪ (X ∪ C ∪ O) := by
    intro x h
    simp only [Set.mem_sdiff, Set.mem_union] at *
    tauto
  exact (Set.ncard_le_ncard hs).trans ((Set.ncard_union_le _ _).trans
    (Nat.add_le_add_left ((Set.ncard_union_le _ _).trans
      (Nat.add_le_add_right (Set.ncard_union_le _ _) _)) _))

theorem small_region (D : Input G U C l P r) (s : Stage G U C (1.016*r/16) W Y Z) :
    100 * r * Z.ncard ≤ (P : ℝ) * W.ncard := by
  have h₁ : 1.04 * r * Y.ncard ≤ ((Z \ Y).ncard : ℝ) :=
    (D.expand Y s.pieces).trans (by
      exact_mod_cast Set.ncard_le_ncard (Set.sdiff_subset_sdiff_left s.closed))
  have h₂ : (Z.ncard : ℝ) = ((Z \ Y).ncard : ℝ) + Y.ncard := by
    exact_mod_cast (Set.ncard_sdiff_add_ncard_of_subset s.sub).symm
  have h₃ : (Z.ncard : ℝ) ≤ 100 * W.ncard := by
    linarith only [s.extra, h₁, h₂, mul_le_mul_of_nonneg_right D.pos
      (Nat.cast_nonneg (α := ℝ) Y.ncard),Nat.cast_nonneg (α := ℝ) W.ncard]
  linarith only [mul_le_mul_of_nonneg_left h₃ (by linarith [D.pos] : 0 ≤ r),
    mul_le_mul_of_nonneg_right D.size (Nat.cast_nonneg (α := ℝ) W.ncard)]

omit [Finite V] in
lemma loss (D : Input G U C l P r) {i : I} (h : P * (X i).ncard + (O i).ncard < l i) :
    10000 * ((X i).ncard + (C i).ncard) ≤ 3 * (U i).ncard := by
  have hc : P * ((X i).ncard + (C i).ncard) ≤ 3 * l i := by
    rw [Nat.mul_add]
    have := D.exceptions i
    omega
  have he : (P:ℝ) * ((X i).ncard + (C i).ncard : ℝ) ≤ 3 * (l i:ℝ) := by exact_mod_cast hc
  have hh : 10000 * ((X i).ncard + (C i).ncard : ℝ) ≤ 3 * ((U i).ncard : ℝ) := by
    apply le_of_mul_le_mul_left _ (by linarith [D.pos] : 0 < r)
    linarith only [mul_le_mul_of_nonneg_right D.size
      (by positivity : 0 ≤ ((X i).ncard + (C i).ncard : ℝ)),he,D.demand i]
  exact_mod_cast hh

theorem advance (D : Input G U C l P r) (s : Stage G U C (1.016*r/16) W Y Z)
    {i : I} (hc : Covers G U W X O i)
    (h : P * (X i).ncard + (O i).ncard < l i)
    (hz : 100 * (U i ∩ Z).ncard < (U i).ncard) :
    ∃ Y' Z', Stage G U C (1.016*r/16) W Y' Z' ∧ Y.ncard < Y'.ncard := by
  let B := (U i \ Z) \ (X i ∪ C i)
  have hl := loss D h
  have hB : 989 * (U i).ncard ≤ 1000 * B.ncard := by
    have hu : U i ⊆ (U i ∩ Z) ∪ (B ∪ (X i ∪ C i)) := by
      intro v hv
      simp only [B,Set.mem_union,Set.mem_inter_iff,Set.mem_sdiff]
      tauto
    have hu' := (Set.ncard_le_ncard hu).trans ((Set.ncard_union_le _ _).trans
      (Nat.add_le_add_left ((Set.ncard_union_le _ _).trans
        (Nat.add_le_add_left (Set.ncard_union_le _ _) _)) _))
    omega
  have hdis : Disjoint Z B := Set.disjoint_left.mpr fun _ hZ hb ↦ hb.1.2 hZ
  have hdis' := hdis.mono_left s.sub
  have he := Set.ncard_union_eq hdis'
  refine ⟨Y ∪ B, Z ∪ U i ∪ O i, ?_, by omega⟩
  refine ⟨.add (i := i) s.pieces (fun _ hb ↦ ⟨hb.1.1,fun e ↦ hb.2 (.inr e)⟩)
    hdis' (hdis.mono_left s.closed), fun _ hw ↦ .inl (.inl (s.init hw)), ?_, ?_, ?_⟩
  · rintro x (hy|hb)
    · exact .inl (.inl (s.sub hy))
    · exact .inl (.inr hb.1.1)
  · rintro y ⟨x, hx, e⟩
    rcases hx with hx | hb
    · exact .inl (.inl (s.closed ⟨x,hx,e⟩))
    by_cases hy : y ∈ U i
    · exact .inl (.inr hy)
    rcases hc x hb.1.1 y hy e with hx | ho | hw
    · exact (hb.2 (.inl hx)).elim
    · exact .inr ho
    · exact .inl (.inl (s.init hw))
  · have hh : ((Z ∪ U i ∪ O i) \ (Y ∪ B)).ncard ≤
        (Z \ Y).ncard + ((X i).ncard + (C i).ncard + (O i).ncard) :=
      extras_after_step _ _ _ _ _ _
    have hh' : (((Z ∪ U i ∪ O i) \ (Y ∪ B)).ncard : ℝ) ≤
        ((Z \ Y).ncard : ℝ) + ((X i).ncard + (C i).ncard + (O i).ncard : ℝ) := by
      exact_mod_cast hh
    have hB' : 989 * ((U i).ncard : ℝ) ≤ 1000 * (B.ncard : ℝ) := by exact_mod_cast hB
    have hO : ((O i).ncard : ℝ) ≤ l i := by exact_mod_cast (by omega : (O i).ncard ≤ l i)
    have hL : 10000 * ((X i).ncard + (C i).ncard : ℝ) ≤ 3 * ((U i).ncard : ℝ) := by
      exact_mod_cast hl
    rw [he,Nat.cast_add]
    linarith only [s.extra, hh', hO, hL, D.demand i,
      mul_le_mul_of_nonneg_left hB' (by linarith [D.pos] : 0 ≤ r),
      mul_le_mul_of_nonneg_right D.pos (Nat.cast_nonneg (α := ℝ) (U i).ncard),
      Nat.cast_nonneg (α := ℝ) (U i).ncard]

theorem cover_deficient (D : Input G U C l P r) (W : Set V) :
    ∃ Z : Set V, 100 * r * Z.ncard ≤ (P : ℝ) * W.ncard ∧
      ∀ (X O : I → Set V) i, Covers G U W X O i →
        P * (X i).ncard + (O i).ncard < l i → (U i).ncard ≤ 100 * (U i ∩ Z).ncard := by
  let T : Set (Set V) := {Y | ∃ Z, Stage G U C (1.016*r/16) W Y Z}
  have ht : T.Nonempty := by
    refine ⟨∅, W, .empty, Set.Subset.rfl, Set.empty_subset _, ?_, ?_⟩
    · simp [neighbors]
    · simp
  obtain ⟨Y, ⟨Z,hZ⟩, hmax⟩ := Set.Finite.exists_maximalFor Set.ncard T T.toFinite ht
  refine ⟨Z, small_region D hZ, ?_⟩
  intro X O i hc h
  by_contra! hsmall
  obtain ⟨Y',Z',hs,hlt⟩ := advance D hZ hc h hsmall
  exact hlt.not_ge (hmax (j := Y') ⟨Z',hs⟩ hlt.le)

variable [Finite I]

theorem Input.bound (D : Input G U C l P r)
    (hm : ∀ v, {i | v ∈ U i}.ncard ≤ M) : Bound G U l P (P * M) := by
  intro T W X O hc
  obtain ⟨Z,hz,hs⟩ := cover_deficient D W
  let c (i : I) := P * (X i).ncard + (O i).ncard
  have hh (i : I) (hi : i ∈ T) :
      (l i : ℝ) ≤ (c i : ℝ) + 100 * r * (U i ∩ Z).ncard := by
    by_cases h : c i < l i
    · have hsmall : ((U i).ncard : ℝ) ≤ 100 * ((U i ∩ Z).ncard : ℝ) := by
        exact_mod_cast hs X O i (hc i hi) h
      linarith only [D.demand i, Nat.cast_nonneg (α := ℝ) (c i),
        mul_le_mul_of_nonneg_left hsmall (zero_le_one.trans D.pos)]
    · have he : (l i : ℝ) ≤ c i := by exact_mod_cast le_of_not_gt h
      exact he.trans (le_add_of_nonneg_right
        (mul_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans D.pos)) (Nat.cast_nonneg _)))
  have hb : ∑ i ∈ T, ((U i ∩ Z).ncard : ℝ) ≤ (M : ℝ) * Z.ncard := by
    exact_mod_cast incidence T Z hm
  have hr : 100 * r * ∑ i ∈ T, ((U i ∩ Z).ncard : ℝ) ≤
      (P : ℝ) * M * W.ncard := by
    linarith only [mul_le_mul_of_nonneg_left hb (zero_le_one.trans D.pos),
      mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
  have he := Finset.sum_le_sum hh
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at he
  have h := he.trans (add_le_add le_rfl hr)
  change ∑ i ∈ T, l i ≤ ∑ i ∈ T, c i + P * M * W.ncard
  exact_mod_cast h

/-- The demands may be any integers below the real bounds. In particular
one can take the floors used in the paper. -/
theorem assign (D : Input G U C l P r)
    (hm : ∀ v, {i | v ∈ U i}.ncard ≤ M) : Nonempty (Selection G U l P (P * M)) :=
  choose_edges (D.bound hm)

end Chvatal.V49.Outside

end

/- Chvatal.V49.Rows -/
section

/-!
# Neighbor lists under expansion by 1.04 times the demand

For groups of a common order the sharper simultaneous assignment
gives each group the required distinct outside neighbors. Only the
load parameter changes in the original group counting argument.
-/

namespace Chvatal.V49.Rows

open SimpleGraph Finset Groups
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {T r M : ℕ}

def ExpandsBy (G : SimpleGraph V) (T : ℕ) :=
  ∀ D, G.IsIndepSet D → 1.04 * T * (D.ncard : ℝ) ≤ (neighbors G D).ncard

variable [Finite V]

omit [Finite V] in
lemma row_input (ht : 0 < T) (he : ExpandsBy G T)
    (H : Finset (Set V)) (hh : ∀ D ∈ H, Eligible G r D) :
    V49.Outside.Input G (fun a : H ↦ a.val) (fun _ ↦ ∅) (fun _ ↦ T*r) (10000*T) T := by
  refine ⟨by exact_mod_cast ht, by simp, ?_, ?_, ?_⟩
  · intro a
    rw [(hh _ a.property).1]
    simp
  · simp
  · intro Y hY
    have hh' := he Y (pieces_independent (fun i ↦ (hh _ i.property).2) hY)
    have hs : neighbors G Y \ Y = neighbors G Y := by
      refine Set.Subset.antisymm Set.sdiff_subset (fun x hx ↦ ⟨hx,?_⟩)
      obtain ⟨y,hy,hyx⟩ := hx
      intro hx
      have hi := pieces_independent (fun i ↦ (hh _ i.property).2) hY
      exact G.isIndepSet_iff.mp hi hy hx hyx.ne hyx
    rw [hs]
    exact hh'

theorem one_round (ht : 0 < T) (he : ExpandsBy G T)
    (H : Finset (Set V)) (hh : ∀ D ∈ H, Eligible G r D)
    (hm : ∀ v, #{D ∈ H | v ∈ D} ≤ M) :
    ∃ R : Set V → Set V, (∀ D ∈ H, (R D).ncard = T*r ∧ R D ⊆ neighbors G D) ∧
      ∀ v, #{D ∈ H | v ∈ R D} ≤ 10000*T*M := by
  have hm' : ∀ v, {a : H | v ∈ a.val}.ncard ≤ M := by
    intro v
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
    have hs : Subtype.val '' {a : H | v ∈ a.val} ⊆ (↑{D ∈ H | v ∈ D} : Set (Set V)) := by
      rintro D ⟨a,ha,rfl⟩
      exact mem_filter.mpr ⟨a.property,ha⟩
    exact (Set.ncard_le_ncard hs).trans (by rw [Set.ncard_coe_finset]; exact hm v)
  obtain ⟨A⟩ := Outside.assign (row_input ht he H hh) hm'
  let R (D : Set V) := if h : D ∈ H then
      Set.range (fun j : Fin (T*r) ↦ A.outside ⟨⟨D,h⟩,j⟩) else ∅
  refine ⟨R,?_,?_⟩
  · intro D hD
    simp only [R,dite_eq_left hD]
    constructor
    · rw [Set.ncard_range_of_injective (A.distinct ⟨D,hD⟩), Nat.card_fin]
    · rintro _ ⟨j,rfl⟩
      exact ⟨_,A.mem ⟨⟨D,hD⟩,j⟩,A.adj _⟩
  · intro v
    let B := {a | A.outside a = v}
    have hs : (↑{D ∈ H | v ∈ R D} : Set (Set V)) ⊆ (fun a ↦ a.fst.val) '' B := by
      intro D hD
      obtain ⟨hd,hv⟩ := mem_filter.mp hD
      simp only [R,dite_eq_left hd] at hv
      obtain ⟨j,hj⟩ := hv
      exact ⟨⟨⟨D,hd⟩,j⟩,hj,rfl⟩
    rw [← Set.ncard_coe_finset]
    exact (Set.ncard_le_ncard hs).trans ((Set.ncard_image_le).trans (A.total v))

theorem picker (ht : 0 < T) (he : ExpandsBy G T) (K : ℝ) (hK : 0 ≤ K) :
    ∃ pick : ℕ → Finset (Set V) → Set V → Set V, ∀ r H,
      (∀ D ∈ H, Eligible G r D) →
      (∀ D ∈ H, ((pick r H D).ncard : ℝ) ≤ T * (r : ℝ)) ∧
      ((∀ v, (#{D ∈ H | v ∈ D} : ℝ) ≤ cap K r) →
        (∀ D ∈ H, (pick r H D).ncard = T*r ∧ pick r H D ⊆ neighbors G D) ∧
        ∀ v, (#{D ∈ H | v ∈ pick r H D} : ℝ) ≤ (10000*T : ℝ) * cap K r) := by
  classical
  suffices ∀ r (H : Finset (Set V)), ∃ R : Set V → Set V,
      (∀ D ∈ H, Eligible G r D) →
      (∀ D ∈ H, ((R D).ncard : ℝ) ≤ T * (r : ℝ)) ∧
      ((∀ v, (#{D ∈ H | v ∈ D} : ℝ) ≤ cap K r) →
        (∀ D ∈ H, (R D).ncard = T*r ∧ R D ⊆ neighbors G D) ∧
        ∀ v, (#{D ∈ H | v ∈ R D} : ℝ) ≤ (10000*T : ℝ) * cap K r) by
    choose pick hp using this
    exact ⟨pick,hp⟩
  intro r H
  by_cases hh : ∀ D ∈ H, Eligible G r D
  · by_cases hb : ∀ v, (#{D ∈ H | v ∈ D} : ℝ) ≤ cap K r
    · have hm (v : V) : #{D ∈ H | v ∈ D} ≤ ⌊cap K r⌋₊ := Nat.le_floor (hb v)
      obtain ⟨R,hr,hu⟩ := one_round ht he H hh hm
      refine ⟨R,fun _ ↦ ⟨fun D hd ↦ ?_,fun _ ↦ ⟨hr,fun v ↦ ?_⟩⟩⟩
      · rw [(hr D hd).1, Nat.cast_mul]
      · have : (#{D ∈ H | v ∈ R D} : ℝ) ≤ (10000*T : ℝ) * (⌊cap K r⌋₊ : ℝ) := by
          exact_mod_cast hu v
        exact this.trans (mul_le_mul_of_nonneg_left (Nat.floor_le (cap_nonneg hK r)) (by positivity))
    · exact ⟨fun _ ↦ ∅,fun _ ↦ ⟨fun _ _ ↦ by simp; positivity,fun e ↦ (hb e).elim⟩⟩
  · exact ⟨fun _ ↦ ∅,fun e ↦ (hh e).elim⟩

def kbound (T : ℕ) := 10^20 * T^2

structure ReadyLists (G : SimpleGraph V) (T : ℕ) (F : Family V) (R : Lists V) : Prop where
  mem : ∀ r D, D ∈ F r ↔ Eligible G r D ∧ (r = 1 ∨ ∃ b, Merged F R 100 r b D)
  aux : ∀ r, 0 < r → ∀ D ∈ F r, (R r D).ncard = T*r ∧ R r D ⊆ neighbors G D
  load : ∀ r, 0 < r → ∀ v, #{D ∈ F r | v ∈ R r D} ≤ 10000*T*(kbound T)^(2*r-1)

omit [Finite V] in
private lemma initial_count {F : Family V} {R : Lists V} {K : ℝ} (hK : 2 ≤ K)
    (hf : ∀ r D, D ∈ F r ↔ Eligible G r D ∧ (r = 1 ∨ ∃ b, Merged F R 100 r b D))
    (r : ℕ) (v : V) :
    (#{D ∈ through F r v | ¬ ∃ b, Merged F R 100 r b D} : ℝ) ≤ cap K r / 2 := by
  let S := {D ∈ through F r v | ¬ ∃ b, Merged F R 100 r b D}
  by_cases hs : S.Nonempty
  · have hh (D : Set V) (hd : D ∈ S) : r = 1 ∧ D = {v} := by
      obtain ⟨hd,hn⟩ := mem_filter.mp hd
      obtain ⟨hD,hv⟩ := mem_filter.mp hd
      obtain ⟨he,h⟩ := (hf r D).mp hD
      have hr := h.resolve_right hn
      obtain ⟨x,hx⟩ := Set.ncard_eq_one.mp (he.1.trans hr)
      rw [hx] at hv
      exact ⟨hr, hx.trans (congrArg singleton (Set.mem_singleton_iff.mp hv).symm)⟩
    obtain ⟨D,hD⟩ := hs
    have hc : S ⊆ {{v}} := fun E hE ↦ mem_singleton.mpr (hh E hE).2
    have hc' : (S.card : ℝ) ≤ 1 := by exact_mod_cast (card_le_card hc).trans (card_singleton _).le
    apply hc'.trans
    rw [(hh D hD).1, cap_eq (by linarith) (by decide)]
    norm_num
    linarith
  · change (S.card : ℝ) ≤ _
    rw [not_nonempty_iff_eq_empty.mp hs, card_empty, Nat.cast_zero]
    exact div_nonneg (cap_nonneg (by linarith) _) (by norm_num)

theorem generate (ht : 0 < T) (he : ExpandsBy G T) :
    ∃ (F : Family V) (R : Lists V), ReadyLists G T F R := by
  let K : ℝ := kbound T
  have heq : K = 10^20 * (T : ℝ)^2 := by norm_num [K, kbound]
  have hK : 2 ≤ K := by
    have hh : (1 : ℝ) ≤ T := by exact_mod_cast ht
    nlinarith
  have hK' : 0 < K := by linarith
  obtain ⟨pick,hp⟩ := picker ht he K hK'.le
  obtain ⟨F,R,hf,hr⟩ := stages 100 (Eligible G) (fun r _ ↦ r = 1) pick
  have hel (r : ℕ) (D : Set V) (hD : D ∈ F r) : Eligible G r D := ((hf r D).mp hD).1
  have setup : Setup F R K T (10000*T) 100 := by
    refine ⟨hK',?_,by positivity,by positivity,by decide,?_,?_,fun r _ ↦ initial_count hK hf r⟩
    · norm_num
      nlinarith [sq_nonneg (T : ℝ)]
    · intro r _ D hd
      rw [hr r]
      exact (hp _ _ (hel r)).1 D hd
    · intro r _ hb v
      rw [hr r]
      exact ((hp _ _ (hel r)).2 hb).2 v
  refine ⟨F,R,hf,?_,?_⟩
  · intro r h
    rw [hr r]
    exact ((hp _ _ (hel r)).2 (count setup h).groups).1
  · intro r h v
    have hh := (count setup h).uses v
    have hb : (1 : ℝ) ≤ r := by exact_mod_cast h
    have hc : cap K r ≤ K^(2*r-1) := by
      rw [cap_eq hK' h]
      exact div_le_self (by positivity) (one_le_pow₀ hb)
    have hu := hh.trans (mul_le_mul_of_nonneg_left hc (by positivity))
    unfold K at hu
    exact_mod_cast hu

end Chvatal.V49.Rows

end

/- Chvatal.V49.Independent -/
section

namespace Chvatal.V49.Rows

open SimpleGraph Finset Groups
open scoped Classical

variable {V : Type*} [Finite V] {G : SimpleGraph V} {T : ℕ}
    {F : Family V} {R : Lists V} {I : Set V}

lemma singletons (p : ReadyLists G T F R) (I : Set V) :
    ∃ S, Packing F I S ∧ ∑ U ∈ S, U.ncard = I.ncard := by
  let S := I.toFinite.toFinset.image (fun v ↦ ({v} : Set V))
  refine ⟨S,⟨?_,?_⟩,?_⟩
  · intro U hu
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
    simp only [Set.ncard_singleton]
    exact ⟨Set.singleton_subset_iff.mpr (by simpa using hv), by decide,
      (p.mem 1 _).mpr ⟨⟨Set.ncard_singleton _,G.isIndepSet_iff.mpr (by simp)⟩,.inl rfl⟩⟩
  · intro U hu W hw hne
    obtain ⟨v,_,rfl⟩ := mem_image.mp hu
    obtain ⟨w,_,rfl⟩ := mem_image.mp hw
    exact Set.disjoint_singleton.mpr (fun e ↦ hne (e ▸ rfl))
  · unfold S
    rw [sum_image (by intro x _ y _ h; simpa using h)]
    simp only [Set.ncard_singleton, sum_const, smul_eq_mul, mul_one]
    exact (Set.ncard_eq_toFinset_card I I.toFinite).symm

lemma stable (p : ReadyLists G T F R) (hi : G.IsIndepSet I) :
    Closed (Packing F I) Set.ncard (cross R) 100 := by
  intro S hs U hu b M hm he rule
  let D := glue U M
  have he' : ∀ W ∈ M, W.ncard = b := fun W hw ↦ (he W hw).2
  have hw : ∀ W ∈ M, Disjoint U W :=
    fun W hW ↦ hs.2 U hu W (hm hW) (he W hW).1.1
  have hd : D.ncard = U.ncard + M.card * b := by
    have hh : Disjoint U (⋃ W ∈ M, W) := by
      apply Set.disjoint_left.mpr
      intro x hx hy
      obtain ⟨W,hW⟩ := Set.mem_iUnion.mp hy
      obtain ⟨hW,hx'⟩ := Set.mem_iUnion.mp hW
      exact Set.disjoint_left.mp (hw W hW) hx hx'
    unfold D glue
    rw [Set.ncard_union_eq hh, union_size M (fun W hW X hX ↦ hs.2 W (hm hW) X (hm hX)),
      sum_congr rfl (g := fun _ ↦ b) he', sum_const, smul_eq_mul]
  have hds : D ⊆ I := by
    rintro x (hx|hx)
    · exact (hs.1 _ hu).1 hx
    obtain ⟨W,hW⟩ := Set.mem_iUnion.mp hx
    obtain ⟨hW,hx'⟩ := Set.mem_iUnion.mp hW
    exact (hs.1 _ (hm hW)).1 hx'
  have hdp : 0 < D.ncard := (hs.1 _ hu).2.1.trans_le (by rw [hd]; omega)
  have hdf : D ∈ F D.ncard := by
    refine (p.mem _ _).mpr ⟨⟨rfl, G.isIndepSet_iff.mpr
      ((G.isIndepSet_iff.mp hi).mono hds)⟩, .inr ⟨b, U.ncard, M.card, rule, hd,
        U, (hs.1 _ hu).2.2, M, rfl, ?_, rfl⟩⟩
    intro W hW
    rw [← he' W hW]
    exact ⟨(hs.1 _ (hm hW)).2.2,(he W hW).1.2⟩
  have hdw (W : Set V) (hW : W ∈ S \ insert U M) : Disjoint D W := by
    obtain ⟨hw',hn⟩ := mem_sdiff.mp hW
    refine Set.disjoint_left.mpr ?_
    rintro x (hx|hx) h'
    · exact Set.disjoint_left.mp (hs.2 _ hu _ hw'
        (fun e ↦ hn (mem_insert.mpr (.inl e.symm)))) hx h'
    obtain ⟨X,hX⟩ := Set.mem_iUnion.mp hx
    obtain ⟨hX,hx'⟩ := Set.mem_iUnion.mp hX
    exact Set.disjoint_left.mp (hs.2 _ (hm hX) _ hw'
      (fun e ↦ hn (mem_insert.mpr (.inr (e ▸ hX))))) hx' h'
  refine ⟨D,?_,hd,?_,?_⟩
  · intro hn
    obtain ⟨x,hx⟩ := (Set.ncard_pos (s := D)).mp hdp
    exact Set.disjoint_left.mp (hdw _ hn) hx hx
  · intro W hW
    rcases mem_insert.mp hW with rfl | hw'
    · exact ⟨hds,hdp,hdf⟩
    · exact hs.1 _ (mem_sdiff.mp hw').1
  · intro W hW X hX hn
    rcases mem_insert.mp hW with rfl | hw'
    · exact hdw _ ((mem_insert.mp hX).resolve_left hn.symm)
    rcases mem_insert.mp hX with rfl | hx'
    · exact (hdw _ hw').symm
    · exact hs.2 _ (mem_sdiff.mp hw').1 _ (mem_sdiff.mp hx').1 hn

theorem independent_lists (ht : 0 < T)
    (hex : ExpandsBy G T) :
    ∃ (H : Finset (Set V)) (L : Set V → Set V),
      (∀ U ∈ H, 0 < U.ncard ∧ (L U).ncard = T * U.ncard ∧ L U ⊆ neighbors G U) ∧
      (∀ v (j : ℕ), 0 < j →
        #{U ∈ H | v ∈ L U ∧ (L U).ncard = T*j} ≤ 10000*T*(10^20*T^2)^(2*j-1)) ∧
      ∀ I : Set V, G.IsIndepSet I → ∃ U : Finset (Set V),
        U ⊆ H ∧ (∀ D ∈ U, L D ⊆ neighbors G I) ∧
        (∀ D ∈ U, ∀ E ∈ U, D ≠ E → Disjoint (L D) (L E)) ∧
        49 * T * I.ncard ≤ 50 * ∑ D ∈ U, (L D).ncard := by
  obtain ⟨F,R,p⟩ := generate ht hex
  let H := {D : Set V | 0 < D.ncard ∧ D ∈ F D.ncard}.toFinite.toFinset
  let L (D : Set V) := R D.ncard D
  have hh (D : Set V) : D ∈ H ↔ 0 < D.ncard ∧ D ∈ F D.ncard := by simp [H]
  have hl (D : Set V) (hd : D ∈ H) : (L D).ncard = T*D.ncard ∧ L D ⊆ neighbors G D :=
    p.aux _ ((hh D).mp hd).1 D ((hh D).mp hd).2
  refine ⟨H,L,fun D hd ↦ ⟨((hh D).mp hd).1,hl D hd⟩,?_,?_⟩
  · intro v j hj
    apply le_trans _ (p.load j hj v)
    apply card_le_card
    intro D hmem
    obtain ⟨hd,hv,he⟩ := mem_filter.mp hmem
    have e : D.ncard = j := Nat.eq_of_mul_eq_mul_left ht ((hl D hd).1.symm.trans he)
    subst j
    exact mem_filter.mpr ⟨((hh D).mp hd).2,hv⟩
  · intro I hi
    obtain ⟨S,hs,hS⟩ := singletons p I
    have hr (U : Set V) : ¬ cross R U U := fun e ↦ e.1 rfl
    have hsym (U W : Set V) (e : cross R U W) : cross R W U :=
      ⟨e.1.symm, by rw [Set.inter_comm]; exact e.2⟩
    obtain ⟨A,U,pa,_,hu,hsep,hb⟩ := merge_prune (stable p hi) hr hsym
      (fun _ hp D hd ↦ (hp.1 D hd).2.1) hs
    have hU : U ⊆ H := fun D hd ↦ (hh D).mpr (pa.1 D (hu hd)).2
    refine ⟨U,hU,?_,?_,?_⟩
    · intro D hd x hx
      obtain ⟨y,hy,e⟩ := (hl D (hU hd)).2 hx
      exact ⟨y,(pa.1 D (hu hd)).1 hy,e⟩
    · intro D hd E he hn
      exact Set.disjoint_left.mpr fun x hx hy ↦ hsep D hd E he ⟨hn,x,hx,hy⟩
    · rw [hS] at hb
      have hh' : 49 * I.ncard ≤ 50 * ∑ D ∈ U, D.ncard := by omega
      rw [sum_congr rfl (g := fun D ↦ T * D.ncard) (fun D hd ↦ (hl D (hU hd)).1),
        ← mul_sum]
      convert Nat.mul_le_mul_left T hh' using 1 <;> ring

end Chvatal.V49.Rows

end

/- Chvatal.V49.Join.Local -/
section

/-!
# Labels supported in the linking set

An unmarked vertex of the starting set represents itself whenever the
starting set is inside the linking set. In particular a missing label
in that case is paid for entirely by marked endpoints. Its cost involves
neither marked interiors nor the sizes of lists through them.
-/

namespace Chvatal.V49.Quant

open Finset ShortTrees
open Chvatal.Join (Short Respects Represents ToughOn blocked blocked_bound)
open scoped Classical

variable {V A : Type*} [DecidableEq V] [Fintype V] {G F : SimpleGraph V}
    {L P M X Y : Finset V} {c : V → A} {b : V → V} {m f : ℕ} {t μ : ℝ}

/-- The two sources of deleted vertices inside L are counted separately
so marked endpoints outside L do not consume its toughness budget. -/
lemma represented [DecidableEq A] (hsub : F ≤ G) (ht : 0 < t)
    (htough : ToughOn G L t) (hc : Respects G P L X Y c) :
    ∃ D : Finset A, (D.card : ℝ) ≤
        1 + (((X ∩ L).card : ℝ) + Y.card + (blocked F L P X).card) / t ∧
      ∀ u ∈ P, c u ∉ D → u ∉ X → u ∉ L ∧
        ∀ x ∈ offers F L u, x ∉ P → x ∈ Y := by
  let M := L.filter (fun x ↦ ∃ u, Represents F P L X Y x u)
  have he : ∀ x, ∃ u, x ∈ M → Represents F P L X Y x u := by
    intro x
    by_cases hx : x ∈ M
    · obtain ⟨u, hu⟩ := (mem_filter.mp hx).2
      exact ⟨u, fun _ ↦ hu⟩
    · exact ⟨x, fun hy ↦ (hx hy).elim⟩
  choose v hv using he
  let d (x : V) := c (v x)
  have hd : ∀ x ∈ M, ∀ y ∈ M, G.Adj x y → d x = d y :=
    fun x hx y hy hxy ↦ hc.same_or_adjacent hsub (hv x hx) (hv y hy) (Or.inr hxy)
  have hcover : L \ M ⊆ X ∩ L ∪ Y ∪ blocked F L P X := by
    intro x hx
    obtain ⟨hxL, hn⟩ := mem_sdiff.mp hx
    by_cases hxX : x ∈ X
    · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hxX,hxL⟩))
    by_cases hxY : x ∈ Y
    · exact mem_union_left _ (mem_union_right _ hxY)
    have hxp : x ∉ P := fun hxP ↦
      hn (mem_filter.mpr ⟨hxL, x, mem_sdiff.mpr ⟨hxP, hxX⟩, Or.inl rfl⟩)
    apply mem_union_right
    refine mem_filter.mpr ⟨hxL, ?_⟩
    intro u hu
    obtain ⟨huP, hadj⟩ := mem_filter.mp hu
    by_contra huX
    exact hn (mem_filter.mpr ⟨hxL, u, mem_sdiff.mpr ⟨huP, huX⟩,
      Or.inr ⟨mem_sdiff.mpr ⟨hxL, hxp⟩, hxY, hadj⟩⟩)
  have hcost : ((L \ M).card : ℝ) ≤ ((X ∩ L).card : ℝ) + Y.card + (blocked F L P X).card := by
    have hu := (card_le_card hcover).trans (card_union_le _ _)
    have hu' := hu.trans (Nat.add_le_add_right (card_union_le _ _) _)
    exact_mod_cast hu'
  have hm : M ⊆ L := filter_subset _ _
  refine ⟨M.image d, (htough.labels ht hm hd).trans
    (add_le_add_right (div_le_div_of_nonneg_right hcost ht.le) _), ?_⟩
  intro u hu hn huX
  have hnone : ∀ x ∈ L, ¬ Represents F P L X Y x u := by
    intro x hx hx'
    have hxm : x ∈ M := mem_filter.mpr ⟨hx, u, hx'⟩
    exact hn (mem_image.mpr
      ⟨x, hxm, hc.same_or_adjacent hsub (hv x hxm) hx' (Or.inl rfl)⟩)
  refine ⟨fun h ↦ hnone u h ⟨mem_sdiff.mpr ⟨hu,huX⟩,Or.inl rfl⟩,?_⟩
  intro x hx hxP
  obtain ⟨hxl, hadj⟩ := mem_filter.mp hx
  by_contra hxY
  exact hnone _ hxl ⟨mem_sdiff.mpr ⟨hu, huX⟩, Or.inr
    ⟨mem_sdiff.mpr ⟨hxl, hxP⟩, hxY, hadj.symm⟩⟩

omit [Fintype V] in
/-- Each absent label accounts for at least one whole node. -/
lemma missing [DecidableEq A] (hlarge : Large P m b) (D : Finset A)
    (hb : ∀ x ∈ P, ∀ y ∈ P, b x = b y → c x = c y)
    (hbad : ∀ u ∈ P, c u ∉ D → u ∈ M) : (P.image c \ D).card * m ≤ M.card := by
  let W := P.image c \ D
  have hc : (∑ _w ∈ W, m) = W.card * m := sum_const_nat (fun _ _ ↦ rfl)
  have hlo : (∑ _w ∈ W, m) ≤ ∑ w ∈ W, (P.filter (fun x ↦ c x = w)).card := by
    refine sum_le_sum ?_
    intro w hw
    obtain ⟨x, hx, rfl⟩ := mem_image.mp (mem_sdiff.mp hw).1
    refine (hlarge x hx).trans (card_le_card ?_)
    intro y hy
    obtain ⟨hy', hyb⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hy', hb _ hy' _ hx hyb⟩
  rw [hc, sum_card_fiberwise_eq_card_filter] at hlo
  exact hlo.trans (card_le_card (fun _ hx ↦ hbad _ (mem_filter.mp hx).1
    (mem_sdiff.mp (mem_filter.mp hx).2).2))

omit [Fintype V] in
lemma charge_missing [DecidableEq A] (hm : 0 < m) (hlarge : Large P m b)
    (D : Finset A) (hb : ∀ x ∈ P, ∀ y ∈ P, b x = b y → c x = c y)
    (hbad : ∀ u ∈ P, c u ∉ D → u ∈ M) :
    ((P.image c).card : ℝ) ≤ D.card + (M.card : ℝ) / m := by
  have h₁ := missing hlarge D hb hbad
  have h₂ : ((P.image c \ D).card : ℝ) ≤ (M.card : ℝ) / m :=
    (le_div_iff₀ (Nat.cast_pos.mpr hm)).mpr (by exact_mod_cast h₁)
  have hn : (P.image c).card ≤ D.card + (P.image c \ D).card := by
    have := card_sdiff_add_card_inter (P.image c) D
    have hh : (P.image c ∩ D).card ≤ D.card := card_le_card inter_subset_right
    omega
  exact (show ((P.image c).card : ℝ) ≤ D.card + ((P.image c \ D).card : ℝ) by
    exact_mod_cast hn).trans (add_le_add_right h₂ _)

/-- The single-partition bound when all nodes are inside L. -/
theorem inside_bound [DecidableEq A] (hp : P ⊆ L) (hsub : F ≤ G)
    (ht : 0 < t) (htough : ToughOn G L t) (hm : 0 < m) (hlarge : Large P m b)
    (hf : 0 < f) (hμ : 0 < μ) (hdeg : ∀ v, (F.neighborSet v).ncard ≤ f)
    (hmin : ∀ x ∈ L, μ * f ≤ ((offers F P x).card : ℝ))
    (hc : Respects G P L X Y c)
    (hb : ∀ x ∈ P, ∀ y ∈ P, b x = b y → c x = c y) :
    ((P.image c).card : ℝ) ≤ 1 + (((X.card : ℝ) + Y.card + X.card / μ) / t +
      (X.card : ℝ) / m) := by
  obtain ⟨D,hD,hbad⟩ := represented hsub ht htough hc
  have h₁ := charge_missing hm hlarge D hb (M := X) (fun u hu hn ↦
    of_not_not fun h ↦ (hbad u hu hn h).1 (hp hu))
  have h₂ := blocked_bound hf hμ hdeg hmin X
  have h₃ : ((X ∩ L).card : ℝ) ≤ X.card := Nat.cast_le.mpr (card_le_card inter_subset_left)
  rw [← add_assoc]
  exact h₁.trans (add_le_add (hD.trans (add_le_add (le_refl _)
    (div_le_div_of_nonneg_right (add_le_add (add_le_add h₃ (le_refl _)) h₂) ht.le))) (le_refl _))

end Chvatal.V49.Quant

end

/- Chvatal.V49.Join.Diagram -/
section

/-!
# Simultaneous joins with optional neighbor sets

A key names one partition. Parallel edges can encode different choices
of extra vertices for a single short route. The choice at each interior
vertex can be empty, as it is for the ordinary sampling step.
-/

namespace Chvatal.V49.Quant

open Finset ShortTrees Conflict
open Chvatal.Join (Short Together Respects)
open scoped Classical

structure Diagram (V K : Type*) [DecidableEq V] where
  G : SimpleGraph V
  P : K → Finset V
  L : K → Finset V
  b : K → V → V
  nonempty : ∀ k, (P k).Nonempty
  apart : ∀ k l, Disjoint (L k \ P k) (P l)
  lists : Set (Set V)
  allowed : K → Route V → (V → Finset V) → Prop
  outside : ∀ k p q, Short G (P k) (L k) p → allowed k p q →
    ∀ l, Disjoint (p.inside.biUnion q) (P l)

namespace Diagram

variable {V K : Type*} [DecidableEq V] (D : Diagram V K)

abbrev Node := {z : K × V // z.2 ∈ (D.P z.1).image (D.b z.1)}

structure Edge where
  key : K
  path : Route V
  gifts : V → Finset V
  short : Short D.G (D.P key) (D.L key) path
  valid : D.allowed key path gifts

namespace Edge

variable {D} (e : D.Edge)

def interior := e.path.inside ∪ e.path.inside.biUnion e.gifts

def used := insert e.path.start (insert e.path.stop e.interior)

lemma outside (k : K) : Disjoint e.interior (D.P k) :=
  Finset.disjoint_union_left.mpr
    ⟨(D.apart _ k).mono_left e.short.inside.1, D.outside _ _ _ e.short e.valid k⟩

lemma used_sub : e.path.used ⊆ e.used :=
  insert_subset_insert _ (insert_subset_insert _ subset_union_left)

end Edge

/-- A total node map. Only its values on P are used to evaluate a path. -/
noncomputable def node (k : K) (x : V) : D.Node :=
  if hx : x ∈ D.P k then ⟨(k, D.b k x), mem_image_of_mem _ hx⟩
  else ⟨(k, D.b k (D.nonempty k).choose),
    mem_image_of_mem _ (D.nonempty k).choose_spec⟩

lemma node_key (k : K) (x : V) : (D.node k x).val.1 = k := by
  unfold node
  split <;> rfl

lemma node_val (k : K) {x : V} (hx : x ∈ D.P k) :
    (D.node k x).val = (k, D.b k x) := by
  unfold node
  rw [dite_eq_left hx]

lemma node_eq (k : K) {x y : V} (hx : x ∈ D.P k) (hy : y ∈ D.P k)
    (he : D.b k x = D.b k y) : D.node k x = D.node k y := by
  apply Subtype.ext
  rw [D.node_val k hx, D.node_val k hy, he]

lemma node_rep (z : D.Node) :
    ∃ x ∈ D.P z.val.1, D.node z.val.1 x = z := by
  obtain ⟨x, hx, he⟩ := mem_image.mp z.property
  refine ⟨x, hx, Subtype.ext ?_⟩
  rw [D.node_val _ hx, he]

noncomputable def network : Multigraph D.Node D.Edge where
  src e := D.node e.key e.path.start
  dst e := D.node e.key e.path.stop

def conflicts : Conflicts D.Edge where
  rel e f := e ≠ f ∧ (¬ Disjoint e.used f.used ∨
    ∃ x ∈ e.path.inside, ∃ y ∈ f.path.inside, Together D.lists x y)
  symm := by
    rintro e f ⟨hne, hn | ⟨x, hx, y, hy, W, hw, hxw, hyw⟩⟩
    · exact ⟨hne.symm, Or.inl (fun hd ↦ hn hd.symm)⟩
    · exact ⟨hne.symm, Or.inr ⟨y, hy, x, hx, W, hw, hyw, hxw⟩⟩
  irrefl := fun _ h ↦ h.1 rfl

variable [Fintype V] [Fintype K]

noncomputable instance edgeFintype : Fintype D.Edge :=
  Fintype.ofInjective (fun e ↦ (e.key, e.path, e.gifts))
    (by rintro ⟨a,b,c,_,_⟩ ⟨d,e,f,_,_⟩ h; simpa using h)

noncomputable def palette (A : Finset D.Edge) (k : K) :=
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

lemma count_ge_keys : Fintype.card K ≤ D.network.count univ := by
  let f (k : K) := D.network.comp univ (D.node k (D.nonempty k).choose)
  have hi : Function.Injective f := by
    intro k l he
    have hh := D.network.comp_eq.mp he
    have hh' := hh.map_eq (fun z ↦ z.val.1) (by
      intro e _
      exact (D.node_key _ _).trans (D.node_key _ _).symm)
    simpa only [D.node_key] using hh'
  exact Fintype.card_le_of_injective f hi

/-- Nonnegative charges bounding the excess number of components over
one per partition after deleting the edges covered by any conflicts. -/
def Ready : Prop :=
  ∀ H : Finset (D.Edge × D.Edge), ∃ u : K → ℝ, (∀ k, 0 ≤ u k) ∧
    (∑ k, u k) ≤ H.card ∧
      ∀ k, ((D.palette (D.conflicts.remaining H) k).card : ℝ) ≤ 1 + u k

variable {D}

lemma Ready.deletion_bound (h : D.Ready) :
    D.conflicts.DeletionBound D.network.componentCount := by
  intro H _
  obtain ⟨u,_,hu,hp⟩ := h H
  let A := D.conflicts.remaining H
  have h₁ : (D.network.count A : ℝ) ≤ ∑ k, ((D.palette A k).card : ℝ) := by
    rw [← Nat.cast_sum]
    exact Nat.cast_le.mpr (D.count_le_palettes A)
  have h₂ := sum_le_sum (s := (univ : Finset K)) (fun k _ ↦ hp k)
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one] at h₂
  have h₃ : (Fintype.card K : ℝ) ≤ (D.network.count univ : ℝ) :=
    Nat.cast_le.mpr D.count_ge_keys
  have hh := h₁.trans (h₂.trans (add_le_add h₃ hu))
  change D.network.count A ≤ D.network.count univ + H.card
  exact_mod_cast hh

lemma Ready.linked_full (h : D.Ready) (k : K) {x y : V} (hx : x ∈ D.P k) (hy : y ∈ D.P k) :
    D.network.Linked univ (D.node k x) (D.node k y) := by
  obtain ⟨u,hn,hu,hp⟩ := h ∅
  have hk := (single_le_sum (f := u) (fun i _ ↦ hn i) (mem_univ k)).trans hu
  have hcard : (D.palette (D.conflicts.remaining ∅) k).card ≤ 1 := by
    have hh := (hp k).trans (add_le_add (le_refl _) hk)
    simpa using hh
  have hh := card_le_one.mp hcard _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy)
  exact (D.network.comp_eq.mp hh).mono (subset_univ _)

theorem Ready.select (h : D.Ready) :
    ∃ T : Finset D.Edge, D.network.IsSpanningForest T ∧ D.conflicts.Free T :=
  D.network.exists_conflict_free_spanning_forest D.conflicts h.deletion_bound

end Diagram

end Chvatal.V49.Quant

end

/- Chvatal.V49.Join.Deletion -/
section

/-! # Marked vertices for a set of conflicts -/

namespace Chvatal.V49.Quant.Diagram

open Finset ShortTrees Conflict
open Chvatal.Join (Short Together Respects)
open scoped Classical

variable {V K : Type*} [DecidableEq V] (D : Diagram V K) [Fintype V] [Fintype K]

/-- Endpoints and enlarged interior sets needed to cover all conflicts. -/
noncomputable def charged (H : Finset (D.Edge × D.Edge)) := H.image Prod.fst ∪ H.image Prod.snd

noncomputable def lostEnds (H : Finset (D.Edge × D.Edge)) : Finset V :=
  (D.charged H).biUnion (fun e ↦ {e.path.start, e.path.stop})

noncomputable def zone (x : V) := insert x {y | Together D.lists x y}.toFinset

noncomputable def lostInside (H : Finset (D.Edge × D.Edge)) : Finset V :=
  (D.charged H).biUnion (fun e ↦ e.path.inside.biUnion D.zone)

omit [Fintype V] [Fintype K] in
lemma charge_size (H : Finset (D.Edge × D.Edge)) : (D.charged H).card ≤ 2 * H.card := by
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

omit [Fintype V] [Fintype K] in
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

omit [Fintype K] in
lemma lostInside_size {d : ℕ} (hfreq : ∀ x, {y | Together D.lists x y}.ncard ≤ d)
    (H : Finset (D.Edge × D.Edge)) :
    (D.lostInside H).card ≤ 4 * H.card * (1 + d) := by
  have hzone : ∀ x, (D.zone x).card ≤ 1 + d := by
    intro x
    have hh := hfreq x
    have hx : {y | Together D.lists x y}.toFinset.card ≤ d := by
      rwa [← Set.ncard_coe_finset, Set.coe_toFinset]
    exact (card_insert_le _ _).trans (by omega)
  have hp : ∀ e : D.Edge, (e.path.inside.biUnion D.zone).card ≤ 2 * (1 + d) := by
    intro e
    have hsum : (∑ _x ∈ e.path.inside, (1 + d)) = e.path.inside.card * (1 + d) :=
      sum_const_nat (fun _ _ ↦ rfl)
    exact card_biUnion_le.trans ((sum_le_sum (fun x _ ↦ hzone x)).trans
      (hsum.le.trans (Nat.mul_le_mul_right _ (Short.inside e.short).2)))
  have he : (∑ _e ∈ D.charged H, (2 * (1 + d))) = (D.charged H).card * (2 * (1 + d)) :=
    sum_const_nat (fun _ _ ↦ rfl)
  refine card_biUnion_le.trans ((sum_le_sum (fun e _ ↦ hp e)).trans (he.le.trans ?_))
  rw [← Nat.mul_assoc]
  have := D.charge_size H
  exact Nat.mul_le_mul_right _ (by omega)

noncomputable def occupied (H : Finset (D.Edge × D.Edge)) : Finset V :=
  (D.charged H).biUnion Edge.interior

/-- An enlarged set of marks on the interiors. Any route avoiding the
marks can be equipped to avoid the old interiors and their extra vertices. -/
def Protects (H : Finset (D.Edge × D.Edge)) (Y : Finset V) : Prop :=
  D.lostInside H ⊆ Y ∧
  ∀ k p, Short D.G (D.P k) (D.L k) p → Disjoint p.inside Y →
    ∃ q, D.allowed k p q ∧ Disjoint (p.inside ∪ p.inside.biUnion q) (D.occupied H)

omit [Fintype K] in
lemma no_contact {H : Finset (D.Edge × D.Edge)} {e f : D.Edge}
    (hf : f ∈ D.charged H)
    (hx : e.path.start ∉ D.lostEnds H) (hy : e.path.stop ∉ D.lostEnds H)
    (hz : Disjoint e.path.inside (D.lostInside H))
    (hw : Disjoint e.interior (D.occupied H)) :
    e ≠ f ∧ ¬ D.conflicts.rel e f := by
  have hs : f.path.start ∈ D.lostEnds H :=
    mem_biUnion.mpr ⟨f, hf, mem_insert_self _ _⟩
  have ht : f.path.stop ∈ D.lostEnds H :=
    mem_biUnion.mpr ⟨f, hf, mem_insert_of_mem (mem_singleton_self _)⟩
  have hd : Disjoint e.used f.used := by
    apply disjoint_left.mpr
    intro v hv hv'
    have hx' : v ∈ e.interior → v ∈ D.P f.key → False :=
      fun hv ↦ disjoint_left.mp (e.outside f.key) hv
    have hy' : v ∈ f.interior → v ∈ D.P e.key → False :=
      fun hv ↦ disjoint_left.mp (f.outside e.key) hv
    simp only [Edge.used, mem_insert] at hv hv'
    rcases hv with rfl | rfl | hv
    · rcases hv' with heq | heq | hv'
      · exact hx (heq ▸ hs)
      · exact hx (heq ▸ ht)
      · exact hy' hv' e.short.1
    · rcases hv' with heq | heq | hv'
      · exact hy (heq ▸ hs)
      · exact hy (heq ▸ ht)
      · exact hy' hv' e.short.2.1
    · rcases hv' with heq | heq | hv'
      · exact hx' hv (heq ▸ f.short.1)
      · exact hx' hv (heq ▸ f.short.2.1)
      · exact disjoint_left.mp hw hv (mem_biUnion.mpr ⟨f,hf,hv'⟩)
  refine ⟨fun he ↦ hx (he ▸ hs), ?_⟩
  rintro ⟨_, hnd | ⟨u, hu, v, hv, W, hW, huW, hvW⟩⟩
  · exact hnd hd
  · apply disjoint_left.mp hz hu
    exact mem_biUnion.mpr ⟨f, hf, mem_biUnion.mpr ⟨v, hv, mem_insert_of_mem
      (Set.mem_toFinset.mpr ⟨W, hW, hvW, huW⟩)⟩⟩

/-- Only marked endpoints in P and marked interior vertices in L are needed
to control the labels of a given partition. -/
lemma remaining_respects (H : Finset (D.Edge × D.Edge)) (k : K)
    {Y : Finset V} (h : D.Protects H Y) :
    Respects D.G (D.P k) (D.L k) (D.lostEnds H ∩ D.P k) (Y ∩ D.L k)
      (fun x ↦ D.network.comp (D.conflicts.remaining H) (D.node k x)) := by
  intro p hp hx hy hz
  have hx' : p.start ∉ D.lostEnds H := fun h ↦ hx (mem_inter.mpr ⟨h,hp.1⟩)
  have hy' : p.stop ∉ D.lostEnds H := fun h ↦ hy (mem_inter.mpr ⟨h,hp.2.1⟩)
  have hz' : Disjoint p.inside Y := by
    apply disjoint_left.mpr
    intro v hv h
    exact disjoint_left.mp hz hv (mem_inter.mpr ⟨h, (mem_sdiff.mp (hp.inside.1 hv)).1⟩)
  obtain ⟨q,hq,hw⟩ := h.2 k p hp hz'
  let e : D.Edge := ⟨k,p,q,hp,hq⟩
  have hm : e ∈ D.conflicts.remaining H := by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    intro r hr
    have h₁ := D.no_contact (e := e) (f := r.1)
      (mem_union_left _ (mem_image_of_mem Prod.fst hr)) hx' hy' (hz'.mono_right h.1) hw
    have h₂ := D.no_contact (e := e) (f := r.2)
      (mem_union_right _ (mem_image_of_mem Prod.snd hr)) hx' hy' (hz'.mono_right h.1) hw
    exact ⟨h₁.1, h₁.2, h₂.1, h₂.2⟩
  exact D.network.comp_eq.mpr (.edge hm)

omit [Fintype K] in
/-- Without auxiliary neighbors only the interiors and the lists through
them have to be marked. -/
lemma plain (H : Finset (D.Edge × D.Edge))
    (hp : ∀ k p q, D.allowed k p q ↔ q = fun _ ↦ ∅) :
    D.Protects H (D.lostInside H) := by
  refine ⟨Subset.refl _,fun k p _ hz ↦ ⟨fun _ ↦ ∅,(hp _ _ _).mpr rfl,?_⟩⟩
  have emp (A : Finset V) : A.biUnion (fun _ ↦ (∅ : Finset V)) = ∅ := by
    ext
    simp
  have hs : D.occupied H ⊆ D.lostInside H := by
    intro v hv
    obtain ⟨e,he,hv⟩ := mem_biUnion.mp hv
    rw [Edge.interior,(hp _ _ _).mp e.valid] at hv
    rw [emp, union_empty] at hv
    exact mem_biUnion.mpr ⟨e,he,mem_biUnion.mpr ⟨v,hv,mem_insert_self _ _⟩⟩
  rw [emp, union_empty]
  exact hz.mono_right hs

end Chvatal.V49.Quant.Diagram

end

/- Chvatal.V49.Join.Budget -/
section

/-!
# The cost of the simultaneous joins

Every graph has j partitions. Their marked vertices are charged to the
same graph. Disjointness between graphs lets the sum of those charges use
the global size bounds, even if a list meets several graphs.
-/

namespace Chvatal.V49.Quant

open Finset ShortTrees
open Chvatal.Join (ToughOn)
open scoped Classical

variable {V B : Type*} [DecidableEq V] [Fintype B] {L : B → Finset V}
    {f m j d : ℕ} {t μ : ℝ}

lemma marked_sum (h : ∀ i j, i ≠ j → Disjoint (L i) (L j)) (X : Finset V) :
    (∑ i, ((X ∩ L i).card : ℝ)) ≤ (X.card : ℝ) := by
  have hd : (↑(univ : Finset B) : Set B).PairwiseDisjoint (fun i ↦ X ∩ L i) :=
    fun i _ j _ hne ↦ (h i j hne).mono inter_subset_right inter_subset_right
  have hs : univ.biUnion (fun i ↦ X ∩ L i) ⊆ X :=
    biUnion_subset.mpr fun _ _ ↦ inter_subset_left
  rw [← Nat.cast_sum, ← card_biUnion hd]
  exact Nat.cast_le.mpr (card_le_card hs)

noncomputable def fee (t μ : ℝ) (m : ℕ) (u v : ℝ) :=
  (u + v + u / μ) / t + u / m

lemma fee_mono (ht : 0 < t) (hμ : 0 < μ) {u v u' v' : ℝ} (hu : u ≤ u') (hv : v ≤ v') :
    fee t μ m u v ≤ fee t μ m u' v' :=
  add_le_add (div_le_div_of_nonneg_right
    (add_le_add (add_le_add hu hv) (div_le_div_of_nonneg_right hu hμ.le)) ht.le)
    (div_le_div_of_nonneg_right hu (Nat.cast_nonneg _))

lemma total_fee (ht : 0 < t) (hμ : 0 < μ)
    (hcost : 4 * (j : ℝ) * ((2 + d + 1 / μ) / t + 1 / m) ≤ 1)
    (u v : B → ℝ) {h : ℝ} (hh : 0 ≤ h) (hu : (∑ i, u i) ≤ 4 * h)
    (hv : (∑ i, v i) ≤ 4 * h * (1 + d)) :
    (∑ k : B × Fin j, fee t μ m (u k.1) (v k.1)) ≤ h := by
  calc
    _ = j * (∑ i, fee t μ m (u i) (v i)) := by
      rw [Fintype.sum_prod_type, mul_sum]
      simp [nsmul_eq_mul]
    _ = j * fee t μ m (∑ i, u i) (∑ i, v i) := by
      simp only [fee, sum_add_distrib, div_eq_mul_inv, ← sum_mul]
    _ ≤ j * fee t μ m (4 * h) (4 * h * (1 + d)) :=
      mul_le_mul_of_nonneg_left (fee_mono ht hμ hu hv) (by positivity)
    _ = (4 * (j : ℝ) * ((2 + d + 1 / μ) / t + 1 / m)) * h := by unfold fee; ring
    _ ≤ h := (mul_le_mul_of_nonneg_right hcost hh).trans (one_mul h).le

variable [Fintype V]

/-- The deletion condition for simultaneous joins when each partition is
inside the linking set of its graph. The choice of any extra neighbors is
isolated in the bound on the enlarged marks. -/
theorem Diagram.inside_ready (D : Diagram V (B × Fin j)) {F : SimpleGraph V}
    (hL : ∀ k, D.L k = L k.1) (hd : ∀ i j, i ≠ j → Disjoint (L i) (L j))
    (hP : ∀ k, D.P k ⊆ D.L k) (hm : 0 < m) (large : ∀ k, Large (D.P k) m (D.b k))
    (hsub : F ≤ D.G) (hf : 0 < f) (hdeg : ∀ v, (F.neighborSet v).ncard ≤ f)
    (hμ : 0 < μ) (hmin : ∀ k, ∀ x ∈ D.L k, μ * f ≤ ((offers F (D.P k) x).card : ℝ))
    (ht : 0 < t) (htough : ∀ i, ToughOn D.G (L i) t)
    (hcost : 4 * (j : ℝ) * ((2 + d + 1 / μ) / t + 1 / m) ≤ 1)
    (hy : ∀ H, ∃ Y : Finset V, D.Protects H Y ∧ Y.card ≤ 4 * H.card * (1 + d)) :
    D.Ready := by
  intro H
  obtain ⟨Y,hY,hcard⟩ := hy H
  let u (i : B) : ℝ := (D.lostEnds H ∩ L i).card
  let v (i : B) : ℝ := (Y ∩ L i).card
  refine ⟨fun k ↦ fee t μ m (u k.1) (v k.1), ?_, ?_, ?_⟩
  · intro k
    unfold fee u v
    positivity
  · refine total_fee ht hμ hcost u v (by positivity) ?_ ?_
    · exact (marked_sum hd _).trans (by exact_mod_cast D.lostEnds_size H)
    · exact (marked_sum hd _).trans (by exact_mod_cast hcard)
  · intro k
    have hh : ToughOn D.G (D.L k) t := by rw [hL]; exact htough _
    have hl := inside_bound (hP k) hsub ht hh hm (large k) hf hμ hdeg (hmin k)
      (D.remaining_respects H k hY)
      (fun _ hx _ hy hb ↦ congrArg _ (D.node_eq k hx hy hb))
    refine hl.trans (add_le_add (le_refl _) (fee_mono (m := m) ht hμ ?_ ?_))
    · have hpk := hP k
      rw [hL] at hpk
      exact Nat.cast_le.mpr (card_le_card (inter_subset_inter (Subset.refl _) hpk))
    · unfold v
      rw [hL]

end Chvatal.V49.Quant

end

/- Chvatal.V49.Join.Routes -/
section

/-! # The short routes of a selected forest -/

namespace Chvatal.V49.Quant.Diagram

open Finset ShortTrees Conflict
open Chvatal.Join (Short Together)
open scoped Classical

variable {V K : Type*} [DecidableEq V] (D : Diagram V K)

noncomputable def routes (T : Finset D.Edge) (k : K) :=
  (T.filter (fun e ↦ e.key = k)).image Edge.path

lemma mem_routes {T : Finset D.Edge} {k : K} {p : Route V} :
    p ∈ D.routes T k ↔ ∃ e ∈ T, e.key = k ∧ e.path = p := by
  constructor
  · intro h
    obtain ⟨e, he, he'⟩ := mem_image.mp h
    obtain ⟨heT, hek⟩ := mem_filter.mp he
    exact ⟨e, heT, hek, he'⟩
  · rintro ⟨e, heT, hek, he⟩
    exact mem_image.mpr ⟨e, mem_filter.mpr ⟨heT, hek⟩, he⟩

lemma routes_short {T : Finset D.Edge} {k : K} {p : Route V} (hp : p ∈ D.routes T k) :
    Short D.G (D.P k) (D.L k) p := by
  obtain ⟨e, _, rfl, rfl⟩ := (D.mem_routes).mp hp
  exact e.short

lemma apart_edges {T : Finset D.Edge} (h : D.conflicts.Free T)
    {e f : D.Edge} (he : e ∈ T) (hf : f ∈ T) (hne : e ≠ f) :
    Disjoint e.used f.used ∧
      ∀ x ∈ e.path.inside, ∀ y ∈ f.path.inside, ¬ Together D.lists x y := by
  exact ⟨of_not_not fun hn ↦ h e he f hf ⟨hne, Or.inl hn⟩,
    fun x hx y hy hxy ↦ h e he f hf ⟨hne, Or.inr ⟨x,hx,y,hy,hxy⟩⟩⟩

lemma routes_apart {T : Finset D.Edge} (h : D.conflicts.Free T)
    {k l : K} {p q : Route V} (hp : p ∈ D.routes T k) (hq : q ∈ D.routes T l)
    (hne : (k,p) ≠ (l,q)) : Disjoint p.used q.used := by
  obtain ⟨e, he, rfl, rfl⟩ := (D.mem_routes).mp hp
  obtain ⟨f, hf, rfl, rfl⟩ := (D.mem_routes).mp hq
  have hef : e ≠ f := fun hh ↦ hne (hh ▸ rfl)
  exact (D.apart_edges h he hf hef).1.mono e.used_sub f.used_sub

lemma routes_separate {T : Finset D.Edge} (h : D.conflicts.Free T) {s : ℕ}
    (j : Fin s ↪ K) : Separate (fun i ↦ D.routes T (j i)) := by
  intro a b p q hp hq v hv hw
  have he : (j a,p) = (j b,q) := by
    by_contra hn
    exact disjoint_left.mp (D.routes_apart h hp hq hn) hv hw
  exact ⟨j.injective (Prod.mk.inj he).1, (Prod.mk.inj he).2⟩

def added (T : Finset D.Edge) := T.biUnion (fun e ↦ e.path.inside)

lemma inside_added {T : Finset D.Edge} {k : K} {p : Route V} (hp : p ∈ D.routes T k) :
    p.inside ⊆ D.added T := by
  obtain ⟨e, he, _, rfl⟩ := (D.mem_routes).mp hp
  exact fun _ hx ↦ mem_biUnion.mpr ⟨e,he,hx⟩

lemma added_cost {T : Finset D.Edge} (h : D.conflicts.Free T) {W : Set V} (hw : W ∈ D.lists) :
    ((↑(D.added T) : Set V) ∩ W).ncard ≤ 2 := by
  by_cases hn : ((↑(D.added T) : Set V) ∩ W).Nonempty
  case neg => simp [Set.not_nonempty_iff_eq_empty.mp hn]
  obtain ⟨x, hxe, hxw⟩ := hn
  obtain ⟨e, he, hx⟩ := mem_biUnion.mp hxe
  have hsub : (↑(D.added T) : Set V) ∩ W ⊆ (↑e.path.inside : Set V) := by
    intro y hy
    obtain ⟨f, hf, hyf⟩ := mem_biUnion.mp hy.1
    have hh : e = f := by
      by_contra hne
      exact (D.apart_edges h he hf hne).2 x hx y hyf ⟨W, hw, hxw, hy.2⟩
    exact hh.symm ▸ hyf
  have hc := Set.ncard_le_ncard hsub
  rw [Set.ncard_coe_finset] at hc
  exact hc.trans e.short.inside.2

lemma lift_color (k : K) (c : V → Bool)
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

variable [Fintype K] [Fintype V]

lemma routes_links (hr : D.Ready) {T : Finset D.Edge} (ht : D.network.IsSpanningForest T)
    (k : K) : Links D.G (D.P k) (D.b k) (D.routes T k) := by
  refine ⟨fun _ hp ↦ (D.routes_short hp).valid, ?_⟩
  intro c hc hp x hx y hy
  obtain ⟨C, hC⟩ := D.lift_color k c hc
  have he : ∀ e ∈ T, C (D.network.src e) = C (D.network.dst e) := by
    intro e he
    change C (D.node e.key e.path.start) = C (D.node e.key e.path.stop)
    rw [hC _ _ e.short.1, hC _ _ e.short.2.1]
    by_cases h : e.key = k
    · have hmem : e.path ∈ D.routes T k :=
        (D.mem_routes).mpr ⟨e,he,h,rfl⟩
      rw [ite_eq_left h, ite_eq_left h]
      exact hp _ hmem
    · simp [h]
  have hh := (ht.spans (hr.linked_full k hx hy)).map_eq C he
  rw [hC k _ hx, hC k _ hy, ite_eq_left rfl, ite_eq_left rfl] at hh
  exact hh

end Chvatal.V49.Quant.Diagram

end

/- Chvatal.V49.Join.Forest -/
section

/-!
# The tighter deletion count for many large nodes

The charges for splitting a piece and for a component disjoint
from the surviving starting set each use at most one hundredth
of the deletion budget when a and R are at least 100 s. This gives the bound
s/4.04 before rounding down to the requested integer toughness.
-/

namespace Chvatal.V49.Quant

open Finset ShortTrees
open scoped Classical

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P B S U : Finset V}
    {s m a R : ℕ} {F : Finset (Finset V)} {K : Fin s → Finset (Route V)}

lemma count_scaled [Nonempty V] (pack : Packing G m a P F B) (C : Children G P B s)
    (hs : 0 < s) (ha : 100*s ≤ a) (hr : 100*s ≤ R) (h : Expands G P R)
    {b : Fin s → V → V}
    (hpart : ∀ i, Contracts B P F (b i) (C.child i))
    (hk : ∀ i, Links G P (b i) (K i)) (hsep : Separate K)
    (hu : P ⊆ U) (hin : ∀ i, ∀ p ∈ K i, p.used ⊆ U)
    {c : V → V} (hc : ConstantOnEdges G (U \ S) c) :
    100*s * ((U \ S).image c).card ≤ 100*s + 202 * S.card := by
  obtain ⟨i, hi⟩ := best_index hs C hsep S
  obtain ⟨n, hn, hcard⟩ := count_index pack C (hpart i) (hk i) hu (hin i) hc
  have hm := Nat.mul_le_mul_left s hcard
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_one] at hm
  rw [Nat.mul_add] at hi
  have hn' := (Nat.mul_le_mul_right n ha).trans hn
  have hx := (Nat.mul_le_mul_right _ hr).trans (absent_labels h hu hc)
  have hsub : ((P \ S).image c) ⊆ ((U \ S).image c) :=
    image_subset_image fun _ h ↦ mem_sdiff.mpr
      ⟨hu (mem_sdiff.mp h).1, (mem_sdiff.mp h).2⟩
  rw [← card_sdiff_add_card_eq_card hsub, Nat.mul_add]
  simp only [Nat.mul_assoc] at hn' hx ⊢
  omega

variable [Fintype V]

theorem forest {Q : ℕ} (hj : 41*Q ≤ 10*s) (hp : P.Nonempty) (hs : 0 < s) (hm : 0 < m)
    (ha : 100*s ≤ a) (hr : (s + 1) * (m + a) ≤ R) (hex : Expands G P R) :
    ∃ b : Fin s → V → V, (∀ i, Large P m (b i)) ∧
      ∀ (K : Fin s → Finset (Route V)), (∀ i, Links G P (b i) (K i)) → Separate K →
      ∀ U : Finset V, P ⊆ U → (∀ i, ∀ p ∈ K i, p.used ⊆ U) →
      Tough (G.induce (↑U : Set V)) Q := by
  obtain ⟨x, _⟩ := hp
  have : Nonempty V := ⟨x⟩
  obtain ⟨F, B, pack⟩ := get_packing G hm a P
  obtain ⟨C⟩ := get_children pack.bare hex hr
  choose b hb using get_partition C pack hm
  refine ⟨b, fun i ↦ (hb i).1, ?_⟩
  intro K hk hsep U hu hin D hd
  obtain ⟨S, c, heq, hc, hsize⟩ := label_components G U D
  have hr' : 100*s ≤ R := ha.trans ((Nat.le_add_left _ _).trans
    ((Nat.le_mul_of_pos_left _ (Nat.succ_pos s)).trans hr))
  have hlo := (Nat.mul_le_mul_left (100*s) hsize).trans
    (count_scaled pack C hs ha hr' hex (fun i ↦ (hb i).2) hk hsep hu hin hc)
  have hhi := Nat.mul_le_mul_left s hd
  rw [Nat.mul_two] at hhi
  have hj' := Nat.mul_le_mul_right
    (Nat.card ((G.induce (↑U : Set V)).induce Dᶜ).ConnectedComponent) hj
  rw [Nat.mul_assoc,Nat.mul_assoc] at hj'
  rw [Nat.mul_assoc] at hlo
  omega

end Chvatal.V49.Quant

end

/- Chvatal.V49.Join.Complete -/
section

/-!
# Simultaneous enlargement in disjoint graphs

We find the node partitions separately and then connect them simultaneously.
A single conflict system ensures the two-entry bound on every list, including
a list that meets several graphs.
-/

namespace Chvatal.V49.Quant

open Finset ShortTrees SimpleGraph
open Chvatal.Join (Together ToughOn offers_card)
open Chvatal.Join.Sample (complete complete_induce complete_links complete_expands)
open scoped Classical

variable {V B : Type*} [DecidableEq V] [Fintype V] {G F : SimpleGraph V}
    {P L : Finset V} {s m a Q R f d : ℕ} {t μ : ℝ}

omit [Fintype V] in
lemma local_degrees (hclosed : ∀ x ∈ L, G.neighborSet x ⊆ (↑L : Set V))
    (hf : F ≤ G) (hinc : ∀ x, μ * f ≤ ((F.neighborSet x ∩ (↑P : Set V)).ncard : ℝ)) :
    ∀ x ∈ L, μ * f ≤ ((offers F (P ∩ L) x).card : ℝ) := by
  intro x hx
  have hc := (neighborSet_mono hf x).trans (hclosed x hx)
  rw [offers_card, coe_inter, ← Set.inter_assoc,
    Set.inter_eq_self_of_subset_left (Set.inter_subset_left.trans hc)]
  exact hinc x

omit [Fintype V] in
lemma local_ne (hne : L.Nonempty) (hf : 0 < f) (hμ : 0 < μ)
    (hin : ∀ x ∈ L, μ * f ≤ ((offers F (P ∩ L) x).card : ℝ)) :
    (P ∩ L).Nonempty := by
  obtain ⟨x, hx⟩ := hne
  have hh := lt_of_lt_of_le (mul_pos hμ (Nat.cast_pos.mpr hf)) (hin x hx)
  exact (card_pos.mp (Nat.cast_pos.mp hh)).mono (filter_subset _ _)

lemma local_part (hj : 41 * Q ≤ 10 * s) (hs : 0 < s) (hm : 0 < m)
    (ha : 100 * s ≤ a) (hr : (s + 1) * (m + a) ≤ R)
    (hex : Expands G P R) (hne : L.Nonempty)
    (hclosed : ∀ x ∈ L, G.neighborSet x ⊆ (↑L : Set V)) (hp : (P ∩ L).Nonempty) :
    ∃ b : Fin s → V → V, (∀ j, Large (P ∩ L) m (b j)) ∧
      ∀ K : Fin s → Finset (Route V), (∀ j, Links G (P ∩ L) (b j) (K j)) →
      Separate K → ∀ U : Finset V, U ⊆ L → P ∩ L ⊆ U →
        (∀ j, ∀ p ∈ K j, p.used ⊆ U) → Tough (G.induce (↑U : Set V)) Q := by
  obtain ⟨b,hb,hres⟩ := forest hj hp hs hm ha hr (complete_expands hex hne hclosed)
  refine ⟨b,hb,?_⟩
  intro K hk hd U hu hpu hin
  rw [← complete_induce hu]
  exact hres K (fun j ↦ complete_links (hk j)) hd U hpu hin

variable [Fintype B] {A : B → Finset V}

/-- Once the selected edges join every partition, enlargement preserves
any property guaranteed by the local forest argument. -/
theorem Diagram.maintain (D : Diagram V (B × Fin s)) (hr : D.Ready)
    (hL : ∀ k, D.L k = A k.1) (hP : ∀ k, D.P k = P ∩ A k.1)
    {Goal : B → Finset V → Prop}
    (hres : ∀ i, ∀ K : Fin s → Finset (Route V),
      (∀ j, Links D.G (P ∩ A i) (D.b (i,j)) (K j)) → Separate K →
        ∀ U : Finset V, U ⊆ A i → P ∩ A i ⊆ U →
          (∀ j, ∀ p ∈ K j, p.used ⊆ U) → Goal i U) :
    ∃ T : Finset D.Edge, D.conflicts.Free T ∧
      ∀ U : Finset V, P ∪ D.added T ⊆ U → ∀ i, Goal i (U ∩ A i) := by
  obtain ⟨T,ht,hfree⟩ := hr.select
  refine ⟨T,hfree,?_⟩
  intro U hu i
  have hpu := (union_subset_iff.mp hu).1
  have heu := (union_subset_iff.mp hu).2
  have hs : P ∩ A i ⊆ U ∩ A i := inter_subset_inter hpu (Subset.refl _)
  let J : Fin s ↪ B × Fin s :=
    ⟨fun j ↦ (i,j), fun _ _ he ↦ (Prod.mk.inj he).2⟩
  have hk (j : Fin s) : Links D.G (P ∩ A i) (D.b (i,j)) (D.routes T (i,j)) := by
    have := D.routes_links hr ht (i,j)
    rwa [hP] at this
  refine hres i (fun j ↦ D.routes T (i,j)) hk (D.routes_separate hfree J) _
    inter_subset_right hs ?_
  intro j p hp
  have h' := (hk j).valid p hp
  refine insert_subset (hs h'.1) (insert_subset (hs h'.2.1) ?_)
  intro x hx
  have hLx := (mem_sdiff.mp ((D.routes_short hp).inside.1 hx)).1
  rw [hL] at hLx
  exact mem_inter.mpr ⟨heu (D.inside_added hp hx), hLx⟩

/-- The version of the joining lemma used in the ordinary sampling step. -/
theorem enlarge (A : B → Finset V) {lists : Set (Set V)}
    (hj : 41 * Q ≤ 10 * s) (hs : 0 < s) (hm : 0 < m)
    (ha : 100 * s ≤ a) (hr : (s + 1) * (m + a) ≤ R)
    (hex : Expands G P R) (hne : ∀ i, (A i).Nonempty)
    (hdis : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (hclosed : ∀ i, ∀ x ∈ A i, G.neighborSet x ⊆ (↑(A i) : Set V))
    (hsub : F ≤ G) (hf : 0 < f) (hdeg : ∀ x, (F.neighborSet x).ncard ≤ f)
    (hμ : 0 < μ) (hinc : ∀ x, μ * f ≤ ((F.neighborSet x ∩ (↑P : Set V)).ncard : ℝ))
    (ht : 0 < t) (htough : ∀ i, ToughOn G (A i) t)
    (hfreq : ∀ x, {y | Together lists x y}.ncard ≤ d)
    (hcost : 4 * (s : ℝ) * ((2 + d + 1 / μ) / t + 1 / m) ≤ 1) :
    ∃ Y : Finset V, P ⊆ Y ∧
      (∀ W ∈ lists, ((↑Y : Set V) ∩ W).ncard ≤ ((↑P : Set V) ∩ W).ncard + 2) ∧
      ∀ U : Finset V, Y ⊆ U → ∀ i, Tough (G.induce (↑(U ∩ A i) : Set V)) Q := by
  have hin i := local_degrees (hclosed i) hsub hinc
  have hp i := local_ne (hne i) hf hμ (hin i)
  choose b hb hres using fun i ↦
    local_part hj hs hm ha hr hex (hne i) (hclosed i) (hp i)
  let D : Diagram V (B × Fin s) :=
    { G := G, P := fun k ↦ P ∩ A k.1, L := fun k ↦ A k.1,
      b := fun k ↦ b k.1 k.2, nonempty := fun k ↦ hp k.1,
      apart := fun k l ↦ by
        by_cases he : k.1 = l.1
        · rw [he]; exact sdiff_disjoint
        · exact (hdis _ _ he).mono sdiff_subset inter_subset_right
      lists := lists, allowed := fun _ _ q ↦ q = fun _ ↦ ∅
      outside := fun _ _ _ _ h _ ↦ by
        rw [h]
        exact disjoint_left.mpr fun _ hv ↦ by
          obtain ⟨_,_,hx⟩ := mem_biUnion.mp hv
          exact (notMem_empty _ hx).elim }
  have hready : D.Ready := by
    apply D.inside_ready (fun _ ↦ rfl) hdis (fun _ ↦ inter_subset_right)
      hm (fun k ↦ hb k.1 k.2) hsub hf hdeg hμ (fun k ↦ hin k.1) ht htough hcost
    exact fun H ↦ ⟨_, D.plain H (fun _ _ _ ↦ Iff.rfl), D.lostInside_size hfreq H⟩
  obtain ⟨T,hfree,hgood⟩ := D.maintain (A := A) (P := P)
    (Goal := fun _ U ↦ Tough (G.induce (↑U : Set V)) Q)
    hready (fun _ ↦ rfl) (fun _ ↦ rfl) hres
  refine ⟨P ∪ D.added T,subset_union_left,?_,hgood⟩
  intro W hw
  rw [coe_union, Set.union_inter_distrib_right]
  exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left (D.added_cost hfree hw) _)

end Chvatal.V49.Quant

end

/- Chvatal.V49.Join.Edges -/
section

/-! # Edge counting for the other two forms of the joining lemma -/

namespace Chvatal.V49.Quant

open Finset ShortTrees
open Chvatal.Join (offers_card blocked)
open scoped Classical

variable {V : Type*} [DecidableEq V] {F : SimpleGraph V}
    {X Y P M : Finset V} {f z : ℕ} {a b : ℝ}

omit [DecidableEq V] in
/-- Compare the two orientations of an edge count. -/
theorem degree_ratio (hf : 0 < f)
    (lo : ∀ x ∈ X, a * f ≤ ((offers F Y x).card : ℝ))
    (hi : ∀ y ∈ Y, ((offers F X y).card : ℝ) ≤ b * f) :
    a * X.card ≤ b * Y.card := by
  have he : (∑ x ∈ X, (offers F Y x).card) = ∑ y ∈ Y, (offers F X y).card := by
    have hh : (∑ x ∈ X, (Y.bipartiteAbove F.Adj x).card) =
        ∑ y ∈ Y, (X.bipartiteBelow F.Adj y).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow F.Adj
    refine hh.trans (sum_congr rfl fun y _ ↦ congrArg card ?_)
    ext v
    exact ⟨fun h ↦ mem_filter.mpr ⟨(mem_filter.mp h).1,
      (show F.Adj v y from (mem_filter.mp h).2).symm⟩,
      fun h ↦ mem_filter.mpr ⟨(mem_filter.mp h).1,
        (show F.Adj y v from (mem_filter.mp h).2).symm⟩⟩
  have hl := sum_le_sum lo
  have hu := sum_le_sum hi
  rw [← Nat.cast_sum, he, sum_const, nsmul_eq_mul] at hl
  rw [← Nat.cast_sum, sum_const, nsmul_eq_mul] at hu
  apply (mul_le_mul_iff_left₀ (Nat.cast_pos.mpr hf : 0 < (f : ℝ))).mp
  linarith only [hl.trans hu]

/-- Count vertices all of whose eligible neighbors have been marked,
using only the actual degree bound back into M. -/
theorem blocked_ratio (hf : 0 < f) (ha : 0 < a) (hX : X ⊆ P)
    (lo : ∀ x ∈ M, a * f ≤ ((offers F P x).card : ℝ))
    (hi : ∀ y ∈ P, ((offers F M y).card : ℝ) ≤ b * f) :
    ((blocked F M P X).card : ℝ) ≤ b * X.card / a := by
  rw [le_div_iff₀ ha, mul_comm]
  apply degree_ratio (F := F) hf
  · intro x hx
    obtain ⟨hx',hs⟩ := mem_filter.mp hx
    refine (lo x hx').trans (Nat.cast_le.mpr (card_le_card ?_))
    exact fun y hy ↦ mem_filter.mpr ⟨hs hy,(mem_filter.mp hy).2⟩
  · intro y hy
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (hi y (hX hy))
    exact filter_subset_filter _ (filter_subset _ _)

/-- Give z distinct neighbors to each vertex of M when every eligible
neighborhood alone can supply the entire demand. -/
lemma give (h : ∀ x ∈ M, M.card * z ≤ (offers F P x).card) :
    ∃ J : V → Finset V, (↑M : Set V).PairwiseDisjoint J ∧
      ∀ x ∈ M, (J x).card = z ∧ J x ⊆ offers F P x := by
  let O (p : ↥M × Fin z) := offers F P p.1.val
  have hall : ∀ A : Finset (↥M × Fin z), A.card ≤ (A.biUnion O).card := by
    intro A
    rcases A.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
    · simp
    have hc := card_le_univ A
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] at hc
    exact hc.trans ((h _ x.1.property).trans
      (card_le_card (fun _ hv ↦ mem_biUnion.mpr ⟨x,hx,hv⟩)))
  obtain ⟨f, hf, hO⟩ := (all_card_le_biUnion_card_iff_existsInjective' O).mp hall
  let J (x : V) := if hx : x ∈ M then univ.image (fun i ↦ f (⟨x, hx⟩, i)) else ∅
  refine ⟨J, ?_, ?_⟩
  · intro x hx y hy hne
    have hx' : x ∈ M := hx
    have hy' : y ∈ M := hy
    change Disjoint (J x) (J y)
    simp only [J, dite_eq_left hx', dite_eq_left hy']
    apply Finset.disjoint_left.mpr
    intro v hv hv'
    obtain ⟨i, _, rfl⟩ := mem_image.mp hv
    obtain ⟨j, _, he⟩ := mem_image.mp hv'
    exact hne (congrArg Subtype.val (Prod.mk.inj (hf he)).1.symm)
  · intro x hx
    simp only [J, dite_eq_left hx]
    constructor
    · rw [card_image_of_injective _ (fun _ _ he ↦ (Prod.mk.inj (hf he)).2),
        card_univ, Fintype.card_fin]
    · intro v hv
      obtain ⟨i, _, rfl⟩ := mem_image.mp hv
      exact hO _

variable [Fintype V]

noncomputable def crowded (F : SimpleGraph V) (Y : Finset V) (f : ℕ) :=
  univ.filter (fun v ↦ f ≤ 2 * (offers F Y v).card)

omit [DecidableEq V] in
lemma crowded_bound (hf : 0 < f) (hdeg : ∀ v, (F.neighborSet v).ncard ≤ f) (Y : Finset V) :
    (crowded F Y f).card ≤ 2 * Y.card := by
  have hh : (1 / 2 : ℝ) * (crowded F Y f).card ≤ 1 * Y.card := by
    apply degree_ratio (F := F) hf
    · intro v hv
      have h : (f : ℝ) ≤ 2 * ((offers F Y v).card : ℝ) := by
        exact_mod_cast (show f ≤ 2 * (offers F Y v).card from (mem_filter.mp hv).2)
      linarith
    · intro v _
      rw [one_mul,offers_card]
      exact Nat.cast_le.mpr ((Set.ncard_le_ncard Set.inter_subset_left).trans (hdeg v))
  exact_mod_cast (show ((crowded F Y f).card : ℝ) ≤ 2 * Y.card by linarith)

end Chvatal.V49.Quant

end

/- Chvatal.V49.Join.Exact -/
section

/-! # The unrounded coefficient in the deletion estimate for the forest -/

namespace Chvatal.V49.Quant

open Finset ShortTrees
open Chvatal.Join (ToughOn)
open scoped Classical

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P B S U : Finset V}
    {s m a R : ℕ} {F : Finset (Finset V)} {K : Fin s → Finset (Route V)}

lemma count_exact [Nonempty V] (pack : Packing G m a P F B) (C : Children G P B s)
    (hs : 0 < s) (ha : 0 < a) (hr : 0 < R) (h : Expands G P R)
    {b : Fin s → V → V}
    (hpart : ∀ i, Contracts B P F (b i) (C.child i))
    (hk : ∀ i, Links G P (b i) (K i)) (hsep : Separate K)
    (hu : P ⊆ U) (hin : ∀ i, ∀ p ∈ K i, p.used ⊆ U)
    {c : V → V} (hc : ConstantOnEdges G (U \ S) c) :
    (((U \ S).image c).card : ℝ) ≤
      1 + S.card * (1 / (a : ℝ) + 2 / s + 1 / R) := by
  obtain ⟨i, hi⟩ := best_index hs C hsep S
  obtain ⟨n, hn, hcard⟩ := count_index pack C (hpart i) (hk i) hu (hin i) hc
  have hx := absent_labels h hu hc
  have hsub : ((P \ S).image c) ⊆ ((U \ S).image c) :=
    image_subset_image fun _ h ↦ mem_sdiff.mpr
      ⟨hu (mem_sdiff.mp h).1, (mem_sdiff.mp h).2⟩
  have hd {l d p : ℕ} (hl : 0 < l) (hh : l * d ≤ p * S.card) :
      (d : ℝ) ≤ S.card * ((p : ℝ) / l) := by
    rw [← mul_div_assoc, le_div_iff₀ (Nat.cast_pos.mpr hl), mul_comm, mul_comm (S.card : ℝ)]
    exact_mod_cast hh
  have hh := hd hs hi
  have hn' := hd (d := n) (p := 1) ha (by rw [one_mul]; exact hn)
  have hx' := hd (d := (((U \ S).image c) \ ((P \ S).image c)).card) (p := 1) hr (by rw [one_mul]; exact hx)
  rw [← card_sdiff_add_card_eq_card hsub]
  have hc' : (((P \ S).image c).card : ℝ) ≤ 1 + n +
      (lostArcs B S (C.child i)).card + (lostRoutes (K i) S).card := by exact_mod_cast hcard
  push_cast at hh hn' hx' ⊢
  linarith only [hh,hn',hx',hc']

variable [Fintype V]

/-- Retain the exact bound before rounding the requested toughness. -/
theorem forest_exact {Q : ℝ} (hQ : 0 ≤ Q)
    (hj : 2 * Q * (1 / (a : ℝ) + 2 / s + 1 / R) ≤ 1)
    (hp : P.Nonempty) (hs : 0 < s) (hm : 0 < m)
    (ha : 0 < a) (hr : (s + 1) * (m + a) ≤ R) (hex : Expands G P R) :
    ∃ b : Fin s → V → V, (∀ i, Large P m (b i)) ∧
      ∀ (K : Fin s → Finset (Route V)), (∀ i, Links G P (b i) (K i)) → Separate K →
      ∀ U : Finset V, P ⊆ U → (∀ i, ∀ p ∈ K i, p.used ⊆ U) →
      ToughOn G U Q := by
  obtain ⟨x, _⟩ := hp
  have : Nonempty V := ⟨x⟩
  obtain ⟨F, B, pack⟩ := get_packing G hm a P
  obtain ⟨C⟩ := get_children pack.bare hex hr
  choose b hb using get_partition C pack hm
  refine ⟨b, fun i ↦ (hb i).1, ?_⟩
  intro K hk hsep U hu hin D hd
  obtain ⟨S, c, heq, hc, hsize⟩ := label_components G U D
  have hr' : 0 < R := lt_of_lt_of_le (by positivity) hr
  have hlo := (Nat.cast_le (α := ℝ) |>.mpr hsize).trans
    (count_exact pack C hs ha hr' hex (fun i ↦ (hb i).2) hk hsep hu hin hc)
  let n := Nat.card ((G.induce (↑U : Set V)).induce Dᶜ).ConnectedComponent
  have htwo : 2 ≤ (n : ℝ) := by exact_mod_cast hd
  have hh : (n : ℝ) ≤ 2 * S.card * (1 / (a : ℝ) + 2 / s + 1 / R) := by
    change (n : ℝ) ≤ _ at hlo
    linarith only [hlo,htwo]
  rw [← heq]
  refine (mul_le_mul_of_nonneg_left hh hQ).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hj (Nat.cast_nonneg (α := ℝ) S.card)]

end Chvatal.V49.Quant

end

/- Chvatal.V49.Join.Gifts -/
section

/-!
# Extra neighbors for internal vertices

A route has at most two internal vertices. At an unmarked vertex at
least 2z eligible neighbors remain even after excluding the other
internal vertex. The two sets of z neighbors can therefore be chosen
disjointly. Conflicts preserve this disjointness across selected routes.
-/

namespace Chvatal.V49.Quant

open Finset ShortTrees
open Chvatal.Join (offers_card)
open scoped Classical

variable {V K : Type*} [DecidableEq V] [Fintype V] {F : SimpleGraph V}
    {P S U : Finset V} {f z : ℕ} {q : V → Finset V}

structure Gifts (F : SimpleGraph V) (P : Finset V) (z : ℕ) (S : Finset V)
    (q : V → Finset V) : Prop where
  separate : (↑S : Set V).PairwiseDisjoint q
  size : ∀ x ∈ S, (q x).card = z
  eligible : ∀ x ∈ S, q x ⊆ offers F (univ \ (P ∪ S)) x

lemma Gifts.outside (h : Gifts F P z S q) : Disjoint (S.biUnion q) P := by
  apply disjoint_left.mpr
  intro v hv hp
  obtain ⟨x,hx,hv⟩ := mem_biUnion.mp hv
  exact (mem_sdiff.mp (mem_filter.mp (h.eligible _ hx hv)).1).2 (mem_union_left _ hp)

lemma gifts_exist (hdeg : ∀ v, (F.neighborSet v).ncard = f)
    (hz : 8 * z ≤ f) (small : ∀ v, 4 * (offers F P v).card ≤ f)
    (hs : S.card ≤ 2) (hu : Disjoint S U) (hc : Disjoint S (crowded F U f)) :
    ∃ q, Gifts F P z S q ∧ Disjoint (S ∪ S.biUnion q) U := by
  let A := univ \ (P ∪ S ∪ U)
  have ho : ∀ x ∈ S, S.card * z ≤ (offers F A x).card := by
    intro x hx
    have hh : offers F univ x ⊆
        offers F P x ∪ offers F S x ∪ offers F U x ∪ offers F A x := by
      intro y hy
      obtain ⟨hy,e⟩ := mem_filter.mp hy
      by_cases h : y ∈ P ∪ S ∪ U
      · apply mem_union_left
        rcases mem_union.mp h with h | h
        · apply mem_union_left
          exact (mem_union.mp h).elim
            (fun h ↦ mem_union_left _ (mem_filter.mpr ⟨h,e⟩))
            (fun h ↦ mem_union_right _ (mem_filter.mpr ⟨h,e⟩))
        · exact mem_union_right _ (mem_filter.mpr ⟨h,e⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hy,h⟩,e⟩)
    have h₀ : (offers F univ x).card = f := by
      rw [offers_card,coe_univ,Set.inter_univ,hdeg]
    have h₁ : (offers F S x).card + 1 ≤ S.card := by
      have hh' : offers F S x ⊆ S.erase x := by
        intro y hy
        obtain ⟨hy,e⟩ := mem_filter.mp hy
        exact mem_erase.mpr ⟨(show F.Adj x y from e).ne.symm,hy⟩
      exact (Nat.add_le_add_right (card_le_card hh') _).trans (card_erase_add_one hx).le
    have h₂ : 2 * (offers F U x).card < f := by
      by_contra! h
      exact disjoint_left.mp hc hx (mem_filter.mpr ⟨mem_univ _,h⟩)
    have h₃ := (card_le_card hh).trans (card_union_le _ _)
    have h₄ := card_union_le (offers F P x ∪ offers F S x) (offers F U x)
    have h₅ := card_union_le (offers F P x) (offers F S x)
    specialize small x
    have := Nat.mul_le_mul_right z hs
    omega
  obtain ⟨q,hq,hsize⟩ := give ho
  refine ⟨q,⟨hq, fun x hx ↦ (hsize x hx).1, ?_⟩,disjoint_union_left.mpr ⟨hu,?_⟩⟩
  · intro x hx y hy
    obtain ⟨hy,e⟩ := mem_filter.mp ((hsize x hx).2 hy)
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hy
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨h₁, fun h ↦ h₂ (mem_union_left _ h)⟩,e⟩
  · apply disjoint_left.mpr
    intro y hy hu
    obtain ⟨x,hx,hy⟩ := mem_biUnion.mp hy
    exact (mem_sdiff.mp (mem_filter.mp ((hsize x hx).2 hy)).1).2 (mem_union_right _ hu)

namespace Diagram

variable {D : Diagram V K} {T : Finset D.Edge}

omit [Fintype V] in
lemma Edge.interior_sub (e : D.Edge) : e.interior ⊆ e.used :=
  Subset.trans (subset_insert _ _) (subset_insert _ _)

omit [Fintype V] in
lemma Edge.member {e : D.Edge} {x : V} (hx : x ∈ e.path.inside) :
    x ∈ e.used := e.interior_sub (mem_union_left _ hx)

omit [Fintype V] in
lemma Edge.gift {e : D.Edge} {x y : V} (hx : x ∈ e.path.inside) (hy : y ∈ e.gifts x) :
    y ∈ e.used := e.interior_sub (mem_union_right _ (mem_biUnion.mpr ⟨x,hx,hy⟩))

lemma combine_gifts (h : D.conflicts.Free T)
    (valid : ∀ e : D.Edge, Gifts F P z e.path.inside e.gifts) :
    ∃ q, Gifts F P z (D.added T) q := by
  by_cases hn : Nonempty D.Edge
  case neg =>
    have he : D.added T = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨e,_,_⟩ := mem_biUnion.mp hx
      exact hn ⟨e⟩
    rw [he]
    exact ⟨fun _ ↦ ∅,⟨by simp, by simp, by simp⟩⟩
  have he : ∀ x ∈ D.added T, ∃ e ∈ T, x ∈ e.path.inside :=
    fun _ hx ↦ mem_biUnion.mp hx
  choose! e heT heP using he
  let q := fun x ↦ (e x).gifts x
  refine ⟨q,?_,?_,?_⟩
  · intro x hx y hy hne
    by_cases hxy : e x = e y
    · change Disjoint ((e x).gifts x) ((e y).gifts y)
      rw [hxy]
      exact (valid _).separate (hxy ▸ heP x hx) (heP y hy) hne
    · exact (D.apart_edges h (heT x hx) (heT y hy) hxy).1.mono
        (fun _ hz ↦ Edge.gift (heP x hx) hz) (fun _ hz ↦ Edge.gift (heP y hy) hz)
  · exact fun x hx ↦ (valid _).size _ (heP x hx)
  · intro x hx y hy
    obtain ⟨hy',e'⟩ := mem_filter.mp ((valid _).eligible _ (heP x hx) hy)
    obtain ⟨hu,hn⟩ := mem_sdiff.mp hy'
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hu,?_⟩,e'⟩
    intro hm
    rcases mem_union.mp hm with hm | hm
    · exact hn (mem_union_left _ hm)
    by_cases hxy : e x = e y
    · exact hn (mem_union_right _ (hxy.symm ▸ heP y hm))
    exact disjoint_left.mp (D.apart_edges h (heT x hx) (heT y hm) hxy).1
      (Edge.gift (heP x hx) hy) (Edge.member (heP y hm))

end Diagram

end Chvatal.V49.Quant

end

/- Chvatal.V49.Join.GiftBudget -/
section

/-! # The additional cost of disjoint neighbor sets -/

namespace Chvatal.V49.Quant.Diagram

open Finset ShortTrees
open Chvatal.Join (Together)
open scoped Classical

variable {V K : Type*} [DecidableEq V] [Fintype V] {F : SimpleGraph V}
    {P : Finset V} {f z d : ℕ} (D : Diagram V K)

noncomputable def extras (H : Finset (D.Edge × D.Edge)) :=
  (D.charged H).biUnion (fun e ↦ e.path.inside.biUnion e.gifts)

omit [Fintype V] in
lemma charge_union (H : Finset (D.Edge × D.Edge)) (v : D.Edge → Finset V) {r : ℕ}
    (h : ∀ e, (v e).card ≤ 2 * r) :
    ((D.charged H).biUnion v).card ≤ 4 * H.card * r := by
  have he : (∑ _e ∈ D.charged H, 2 * r) = (D.charged H).card * (2 * r) :=
    sum_const_nat (fun _ _ ↦ rfl)
  refine card_biUnion_le.trans ((sum_le_sum (fun e _ ↦ h e)).trans (he.le.trans ?_))
  rw [← Nat.mul_assoc]
  have := D.charge_size H
  exact Nat.mul_le_mul_right _ (by omega)

lemma extras_bound (valid : ∀ e : D.Edge, Gifts F P z e.path.inside e.gifts)
    (e : D.Edge) : (e.path.inside.biUnion e.gifts).card ≤ 2 * z := by
  have he : (∑ x ∈ e.path.inside, (e.gifts x).card) = e.path.inside.card * z :=
    sum_const_nat (valid e).size
  exact card_biUnion_le.trans (he.le.trans (Nat.mul_le_mul_right _ e.short.inside.2))

lemma occupied_bound (valid : ∀ e : D.Edge, Gifts F P z e.path.inside e.gifts)
    (H : Finset (D.Edge × D.Edge)) :
    (D.occupied H).card ≤ 4 * H.card * (1 + z) := by
  refine D.charge_union H Edge.interior fun e ↦ ?_
  unfold Edge.interior
  rw [Nat.mul_add, Nat.mul_one]
  exact (card_union_le _ _).trans (Nat.add_le_add e.short.inside.2 (D.extras_bound valid e))

lemma occupied_sub (H : Finset (D.Edge × D.Edge)) :
    D.occupied H ⊆ D.lostInside H ∪ D.extras H := by
  intro x hx
  obtain ⟨e,he,hx⟩ := mem_biUnion.mp hx
  rcases mem_union.mp hx with hx | hx
  · exact mem_union_left _ (mem_biUnion.mpr
      ⟨e,he,mem_biUnion.mpr ⟨x,hx,mem_insert_self _ _⟩⟩)
  · exact mem_union_right _ (mem_biUnion.mpr ⟨e,he,hx⟩)

/-- The marked set consists of interiors and their lists, the extra
neighbors, and the vertices with at least half the factor neighborhood
already occupied. The additional charge is exactly 2 + 3z. -/
theorem protect_gifts
    (allow : ∀ k p q, D.allowed k p q ↔ Gifts F P z p.inside q)
    (hf : 0 < f) (hdeg : ∀ v, (F.neighborSet v).ncard = f)
    (hz : 8 * z ≤ f) (small : ∀ v, 4 * (offers F P v).card ≤ f)
    (hfreq : ∀ x, {y | Together D.lists x y}.ncard ≤ d)
    (H : Finset (D.Edge × D.Edge)) :
    ∃ Y : Finset V, D.Protects H Y ∧ Y.card ≤ 4 * H.card * (1 + (d + 2 + 3 * z)) := by
  have valid : ∀ e : D.Edge, Gifts F P z e.path.inside e.gifts :=
    fun e ↦ (allow _ _ _).mp e.valid
  let U := D.occupied H
  let Y := D.lostInside H ∪ D.extras H ∪ crowded F U f
  refine ⟨Y, ⟨Subset.trans subset_union_left subset_union_left, ?_⟩, ?_⟩
  · intro k p hp hy
    have hu : Disjoint p.inside U :=
      hy.mono_right ((D.occupied_sub H).trans subset_union_left)
    obtain ⟨q,hq,havoid⟩ :=
      gifts_exist hdeg hz small hp.inside.2 hu (hy.mono_right subset_union_right)
    exact ⟨q,(allow k p q).mpr hq,havoid⟩
  · have h₁ := D.lostInside_size hfreq H
    have h₂ : (D.extras H).card ≤ 4 * H.card * z :=
      D.charge_union H _ (D.extras_bound valid)
    have h₃ := (crowded_bound hf (fun v ↦ (hdeg v).le) U).trans
      (Nat.mul_le_mul_left 2 (D.occupied_bound valid H))
    exact (card_union_le _ _).trans
      ((Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add h₁ h₂)) h₃).trans
        (by apply le_of_eq; ring))

end Chvatal.V49.Quant.Diagram

end

/- Chvatal.V49.Join.Equipped -/
section

/-! # Simultaneous enlargement with lists for the new vertices -/

namespace Chvatal.V49.Quant

open Finset ShortTrees SimpleGraph
open Chvatal.Join (Together ToughOn)
open Chvatal.Join.Sample (complete complete_induce complete_links complete_expands)
open scoped Classical

variable {V B : Type*} [DecidableEq V] [Fintype V] {G F : SimpleGraph V}
    {P L : Finset V} {s m a R f d z : ℕ} {t μ Q : ℝ}

lemma local_exact (hQ : 0 ≤ Q)
    (hj : 2 * Q * (1 / (a : ℝ) + 2 / s + 1 / R) ≤ 1) (hs : 0 < s) (hm : 0 < m)
    (ha : 0 < a) (hr : (s + 1) * (m + a) ≤ R)
    (hex : Expands G P R) (hne : L.Nonempty)
    (hclosed : ∀ x ∈ L, G.neighborSet x ⊆ (↑L : Set V)) (hp : (P ∩ L).Nonempty) :
    ∃ b : Fin s → V → V, (∀ j, Large (P ∩ L) m (b j)) ∧
      ∀ K : Fin s → Finset (Route V), (∀ j, Links G (P ∩ L) (b j) (K j)) →
      Separate K → ∀ U : Finset V, U ⊆ L → P ∩ L ⊆ U →
        (∀ j, ∀ p ∈ K j, p.used ⊆ U) → ToughOn G U Q := by
  obtain ⟨b,hb,hres⟩ :=
    forest_exact hQ hj hp hs hm ha hr (complete_expands hex hne hclosed)
  refine ⟨b,hb,?_⟩
  intro K hk hd U hu hpu hin
  have hh := hres K (fun j ↦ complete_links (hk j)) hd U hpu hin
  unfold ToughOn at hh
  rwa [complete_induce hu] at hh

/-- Connect all the partitions simultaneously and retain the extra
neighbors of each internal vertex. Extra neighbors avoid the whole
enlargement, including the original sample P. -/
theorem enlarge_gifts [Fintype B] (A : B → Finset V) {lists : Set (Set V)}
    (hQ : 0 ≤ Q) (hj : 2 * Q * (1 / (a : ℝ) + 2 / s + 1 / R) ≤ 1)
    (hs : 0 < s) (hm : 0 < m) (ha : 0 < a) (hr : (s + 1) * (m + a) ≤ R)
    (hex : Expands G P R) (hne : ∀ i, (A i).Nonempty)
    (hdis : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (hclosed : ∀ i, ∀ x ∈ A i, G.neighborSet x ⊆ (↑(A i) : Set V))
    (hsub : F ≤ G) (hf : 0 < f) (hdeg : ∀ x, (F.neighborSet x).ncard = f)
    (hμ : 0 < μ) (hinc : ∀ x, μ * f ≤ ((F.neighborSet x ∩ (↑P : Set V)).ncard : ℝ))
    (hz : 8 * z ≤ f) (small : ∀ v, 4 * (offers F P v).card ≤ f)
    (ht : 0 < t) (htough : ∀ i, ToughOn G (A i) t)
    (hfreq : ∀ x, {y | Together lists x y}.ncard ≤ d)
    (hcost : 4 * (s : ℝ) * ((2 + ((d + 2 + 3 * z : ℕ) : ℝ) + 1 / μ) / t + 1 / m) ≤ 1) :
    ∃ (E : Finset V) (q : V → Finset V), Disjoint E P ∧ Gifts F P z E q ∧
      (∀ W ∈ lists, ((↑E : Set V) ∩ W).ncard ≤ 2) ∧
      ∀ U : Finset V, P ∪ E ⊆ U → ∀ i, ToughOn G (U ∩ A i) Q := by
  have hin i := local_degrees (hclosed i) hsub hinc
  have hp i := local_ne (hne i) hf hμ (hin i)
  choose b hb hres using fun i ↦
    local_exact hQ hj hs hm ha hr hex (hne i) (hclosed i) (hp i)
  let D : Diagram V (B × Fin s) :=
    { G := G, P := fun k ↦ P ∩ A k.1, L := fun k ↦ A k.1,
      b := fun k ↦ b k.1 k.2, nonempty := fun k ↦ hp k.1,
      apart := fun k l ↦ by
        by_cases he : k.1 = l.1
        · rw [he]; exact sdiff_disjoint
        · exact (hdis _ _ he).mono sdiff_subset inter_subset_right
      lists := lists, allowed := fun _ p q ↦ Gifts F P z p.inside q
      outside := fun _ _ _ _ h _ ↦ h.outside.mono_right inter_subset_left }
  have hready : D.Ready := by
    apply D.inside_ready (fun _ ↦ rfl) hdis (fun _ ↦ inter_subset_right)
      hm (fun k ↦ hb k.1 k.2) hsub hf (fun v ↦ (hdeg v).le)
      hμ (fun k ↦ hin k.1) ht htough hcost
    exact D.protect_gifts (fun _ _ _ ↦ Iff.rfl) hf hdeg hz small hfreq
  obtain ⟨T,hfree,hgood⟩ := D.maintain (A := A) (P := P)
    (Goal := fun _ U ↦ ToughOn G U Q)
    hready (fun _ ↦ rfl) (fun _ ↦ rfl) hres
  obtain ⟨q,hq⟩ := Diagram.combine_gifts (F := F) (P := P) (z := z) hfree (fun e ↦ e.valid)
  refine ⟨D.added T,q,?_,hq,fun _ hw ↦ D.added_cost hfree hw,hgood⟩
  apply Finset.disjoint_left.mpr
  intro x hx hxp
  obtain ⟨e,_,he⟩ := mem_biUnion.mp hx
  obtain ⟨hxL,hxP⟩ := mem_sdiff.mp (e.short.inside.1 he)
  exact hxP (mem_inter.mpr ⟨hxp,hxL⟩)

end Chvatal.V49.Quant

end

/- Chvatal.V49.Join.Rare -/
section

/-!
# Extra neighbors in the second rare choice

The sampled factor degrees lie between 1365 and 4875. The twelve node
partitions yield real toughness 5/2, and each new internal vertex receives
28Λ distinct neighbors outside the enlarged set.
-/

namespace Chvatal.V49.Quant

open Finset ShortTrees SimpleGraph
open Chvatal.Join (Together ToughOn offers_card)
open scoped Classical

variable {V B : Type*} [DecidableEq V] [Fintype V] [Fintype B] {G F : SimpleGraph V}
    {P : Finset V} {lists : Set (Set V)}

theorem rare_paths (A : B → Finset V) (hex : Expands G P 1274)
    (hne : ∀ i, (A i).Nonempty) (hdis : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (hclosed : ∀ i, ∀ x ∈ A i, G.neighborSet x ⊆ (↑(A i) : Set V))
    (hsub : F ≤ G) (hdeg : ∀ x, (F.neighborSet x).ncard = t₂)
    (hinc : ∀ v, 1365 ≤ (offers F P v).card ∧ (offers F P v).card ≤ 4875)
    (htough : ∀ i, ToughOn G (A i) t₂)
    (hfreq : ∀ x, {y | Together lists x y}.ncard ≤ 40000 * f) :
    ∃ (E : Finset V) (J : V → Finset V), Disjoint E P ∧ Gifts F P (28 * Λ) E J ∧
      (∀ W ∈ lists, ((↑E : Set V) ∩ W).ncard ≤ 2) ∧
      ∀ U : Finset V, P ∪ E ⊆ U → ∀ i, ToughOn G (U ∩ A i) (5 / 2) := by
  apply enlarge_gifts (s := 12) (a := 33) (m := 65) (μ := 1 / (6 * Λ) / 3)
    A (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide)
    hex hne hdis hclosed hsub (by decide) hdeg (by norm_num [Λ]) _
    (by decide) _ (by norm_num [t₂]) htough hfreq
  · norm_num [f,t₂,Λ]
  · intro x
    rw [← offers_card]
    refine le_trans (b := (1365 : ℝ)) ?_ (by exact_mod_cast (hinc x).1)
    norm_num [Λ,t₂]
  · intro x
    exact (Nat.mul_le_mul_left 4 (hinc x).2).trans (by decide)

end Chvatal.V49.Quant

end

/- Chvatal.V49.Sampling.Cutoff -/
section

/-!
# Numerical cutoffs for ordinary tests

An ordinary family has at most r^4 tests of size r at each vertex.
The estimate below leaves room for two such families and the two
additional families used for expansion and component preservation.
-/

namespace Chvatal.V49.Sampling

open Real

structure Cutoff (ν : ℝ) (m : ℕ) : Prop where
  pos : 0 < ν
  small : ν ≤ 1
  mass : 400 ≤ ν * m
  log : 4 * Real.log m + 2 ≤ ν * m / 4

variable {ν : ℝ} {m k : ℕ}

lemma exp_lower : (2.718:ℝ) ≤ exp 1 := by
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 7)
  norm_num [Finset.sum_range_succ, Nat.factorial]

lemma log_ten : Real.log 10 ≤ 3 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have he : (2.7:ℝ) ≤ exp 1 := by linarith only [exp_lower]
  have h := pow_le_pow_left₀ (by norm_num) he 3
  rw [← Real.exp_nat_mul] at h
  norm_num at h
  linarith

lemma ten_power {r : ℕ} (hm : 0 < m) (hr : m ≤ 10^r) :
    Real.log m ≤ (r : ℝ) * 3 := by
  have hh : (m : ℝ) ≤ 10^r := by exact_mod_cast hr
  refine (Real.log_le_log (by positivity) hh).trans ?_
  rw [Real.log_pow]
  exact mul_le_mul_of_nonneg_left log_ten (by positivity)

lemma high : Cutoff 0.00004 (10^7) := by
  refine ⟨by norm_num,by norm_num,by norm_num,?_⟩
  have h := ten_power (m := 10^7) (r := 7) (by decide) le_rfl
  norm_num at h ⊢
  linarith

lemma medium : Cutoff 0.000001 (10^9) := by
  refine ⟨by norm_num,by norm_num,by norm_num,?_⟩
  have h := ten_power (m := 10^9) (r := 9) (by decide) le_rfl
  norm_num at h ⊢
  linarith

lemma low (hk : 10^7 ≤ k) (hk' : k ≤ 10^30) :
    Cutoff (10 / (k:ℝ)^3) (10^3*k^3) := by
  have hkp : 0 < k := by omega
  have hh : (10:ℝ)^7 ≤ k := by exact_mod_cast hk
  have he : (10:ℝ) / (k:ℝ)^3 * (↑(10^3*k^3 : ℕ) : ℝ) = 10000 := by
    push_cast
    field_simp
    ring
  refine ⟨by positivity,?_,by rw [he]; norm_num,?_⟩
  · rw [div_le_iff₀ (by positivity),one_mul]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hh 3)
  · have hb : 10^3*k^3 ≤ 10^93 :=
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk' 3)).trans (by norm_num)
    have h := ten_power (by positivity) hb
    rw [he]
    norm_num at h ⊢
    linarith

lemma Cutoff.positive (h : Cutoff ν m) : 0 < m := by
  by_contra! hh
  have := h.mass
  norm_num [Nat.eq_zero_of_le_zero hh] at this

lemma Cutoff.sum (h : Cutoff ν m) :
    exp (-(ν / 2) * m) / (1 - exp (-(ν / 2))) ≤ ν / 8 := by
  have hm := h.mass
  have hp := h.positive
  refine (Cuts.geometric_tail h.pos h.small (by linarith : 8 ≤ ν*m) hp 1 ?_).trans ?_
  · norm_num
    linarith [h.log]
  · rw [pow_one,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith

lemma Cutoff.linear (h : Cutoff ν m) {r : ℕ} (hr : m ≤ r) :
    4 * Real.log r + 2 ≤ ν * r / 4 := by
  have hm : (0 : ℝ) < m := by exact_mod_cast h.positive
  have hh : (m : ℝ) ≤ r := by exact_mod_cast hr
  have hlog := Real.log_le_sub_one_of_pos (div_pos (hm.trans_le hh) hm)
  rw [Real.log_div (hm.trans_le hh).ne' hm.ne',le_sub_iff_add_le,le_div_iff₀ hm] at hlog
  apply le_of_mul_le_mul_right _ hm
  linarith only [hlog, mul_le_mul_of_nonneg_right h.log hm.le,
    mul_le_mul_of_nonneg_right h.mass (sub_nonneg.mpr hh),hh]

lemma Cutoff.polynomial (h : Cutoff ν m) {r : ℕ} (hr : m ≤ r) :
    2 * (r:ℝ)^4 ≤ exp (ν * r / 4) := by
  have hp := h.positive.trans_le hr
  rw [← Real.log_le_iff_le_exp (by positivity), Real.log_mul (by norm_num)
    (by positivity),Real.log_pow]
  norm_num
  linarith [h.linear hr,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

end Chvatal.V49.Sampling

end

/- Chvatal.V49.Sampling.Convention -/
section

/-!
# Sampling with two exceptional row sizes

The long tests use a geometric sum. For the exceptional rows of
lengths 340 and 1080 the assigned test sizes are 310000 and 750000.
Their contribution is bounded directly at each vertex.
-/

namespace Chvatal.V49.Sampling

open Real LocalLemma

noncomputable section

variable {I B J : Type*} [Fintype I] [Fintype B] [DecidableEq J]
    {ν : ℝ} {m : ℕ}

lemma Cutoff.half (h : Cutoff ν m) {r : ℕ} (hr : m ≤ r) :
    exp (-ν * r) ≤ 1 / 2 := by
  rw [neg_mul,exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  linarith only [Real.add_one_le_exp (ν*r), h.mass,
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hr) h.pos.le]

lemma Cutoff.incidence (h : Cutoff ν m) {r : ℕ} (hr : m ≤ r) :
    2 * (r:ℝ)^4 + 2 * exp (ν * r / 4) ≤ exp (ν * r / 2) := by
  have he : 3 ≤ exp (ν*r/4) := by
    linarith only [Real.add_one_le_exp (ν*r/4), h.mass,
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hr) h.pos.le]
  rw [show ν * (r:ℝ) / 2 = ν*r/4 + ν*r/4 by ring, exp_add]
  linarith only [h.polynomial hr, mul_le_mul_of_nonneg_right he (exp_pos (ν*r/4)).le]

lemma short_sum : exp (-12.4) + 1080 * exp (-30) ≤ 0.00004 / 8 := by
  have h₁ : exp (-12.4) ≤ 0.0000045 := by
    rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
    have hh := mul_le_mul (pow_le_pow_left₀ (by norm_num) exp_lower 12)
      (Real.add_one_le_exp 0.4) (by norm_num) (by positivity)
    rw [← exp_nat_mul, ← exp_add] at hh
    norm_num at hh
    linarith only [hh]
  have h₂ : exp (-30) ≤ 0.0000000001 := by
    rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
    have hh := pow_le_pow_left₀ (by norm_num) exp_lower 30
    rw [← exp_nat_mul] at hh
    norm_num at hh
    linarith only [hh]
  linarith only [h₁,h₂]

lemma load_sum (U : I → Finset J) (W : B → Finset J) (a : I → ℝ) (b : B → ℝ) (j : J) :
    load (Sum.elim U W) (Sum.elim a b) j = load U a j + load W b j := by
  simp [load, testsAt, Finset.sum_filter, Fintype.sum_sum_type]
  congr 1

lemma uniform_load (U : I → Finset J) (x : ℝ) (j : J) :
    load U (fun _ ↦ x) j = (testsAt U j).card * x := by simp [load]

variable [Fintype J] {Y : J → Type*} [∀ j, Fintype (Y j)] (D : ProductLaw Y)

lemma weighted (bad : I → Set (∀ j, Y j)) (scope : I → Finset J)
    (w : I → ℝ)
    (hd : ∀ i, Depends (bad i) (scope i))
    (hs : ∀ i, ν * (scope i).card ≤ 2 * w i)
    (hb : ∀ i, D.law.prob (bad i) ≤ exp (-2 * w i))
    (hh : ∀ i, exp (-w i) ≤ 1/2)
    (ha : ∀ j, load scope (fun i ↦ exp (-w i)) j ≤ ν / 4) :
    0 < D.law.prob (avoid bad Finset.univ) ∧ ∃ ω, ∀ i, ω ∉ bad i := by
  have hprob : 0 < D.law.prob (avoid bad Finset.univ) := by
    refine D.of_uniform_incidence hd (fun _ ↦ (exp_pos _).le) hh ha ?_
    intro i
    rw [← exp_add]
    exact (hb i).trans (exp_le_exp.mpr (by linarith only [hs i]))
  obtain ⟨ω,hω⟩ := D.law.nonempty_of_pos hprob
  exact ⟨hprob,ω,fun i ↦ hω i (Finset.mem_univ _)⟩

theorem convention (h : Cutoff ν m) (bad : I → Set (∀ j, Y j))
    (scope : I → Finset J) (len : I → ℕ)
    (hd : ∀ i, Depends (bad i) (scope i))
    (hl : ∀ i, m ≤ len i)
    (hs : ∀ i, (scope i).card ≤ 2 * len i)
    (hb : ∀ i, D.law.prob (bad i) ≤ exp (-2 * ν * len i))
    (hc : ∀ j (r : ℕ), (((testsAt scope j).filter fun i ↦ len i = r).card : ℝ) ≤
      exp (ν * r / 2)) :
    0 < D.law.prob (avoid bad Finset.univ) ∧ ∃ ω, ∀ i, ω ∉ bad i := by
  apply weighted D bad scope (fun i ↦ ν * len i) (ν := ν) hd
  · intro i
    have hh : ((scope i).card : ℝ) ≤ 2 * len i := by exact_mod_cast hs i
    linarith only [mul_le_mul_of_nonneg_left hh h.pos.le]
  · intro i
    simpa only [mul_assoc] using hb i
  · intro i
    rw [← neg_mul]
    exact h.half (hl i)
  · intro j
    simp only [← neg_mul]
    exact ((load_by_length h.pos scope len hl j (hc j)).trans h.sum).trans
      (by linarith [h.pos])

end

end Chvatal.V49.Sampling

end

/- Chvatal.V49.Sampling.Tails -/
section

/-!
# Five percent deviations and the two short rows

The full row mean is only an upper bound for a draw on a subset.
This lets the upper estimates apply even after other draws have
already used some entries.
-/

namespace Chvatal.V49.Sampling

open Real LocalLemma

lemma positive_tilt : exp (1/20) ≤ 1.0515 := by
  refine le_trans (Real.exp_bound' (by norm_num) (by norm_num) (by decide : 0 < 3)) ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

lemma negative_tilt : exp (-(1/20)) ≤ 0.9515 := by
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  linarith [Real.quadratic_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1/20)]

variable {J : Type*} [Fintype J] [DecidableEq J] {Y : J → Type*}
    [∀ j, Fintype (Y j)] (D : ProductLaw Y)
    (f : ∀ j, Y j → ℝ) (hf : ∀ j y, 0 ≤ f j y) (hf' : ∀ j y, f j y ≤ 1)
    {A : Set (∀ j, Y j)} {μ : ℝ}

include hf hf' in
lemma upper (hμ : 0 ≤ μ) (hm : D.mean f ≤ μ)
    (ha : ∀ u ∈ A, 1.05 * μ ≤ ∑ j, f j (u j)) :
    D.law.prob A ≤ exp (-μ/1000) := by
  refine (D.tilted_bound f hf hf' (1/20) (1/20 * (1.05 * μ)) A
    (fun u hu ↦ mul_le_mul_of_nonneg_left (ha u hu) (by norm_num))).trans ?_
  apply exp_le_exp.mpr
  have he : 0 ≤ exp (1/20) - 1 := sub_nonneg.mpr (one_le_exp (by norm_num))
  linarith only [mul_le_mul_of_nonneg_left hm he, mul_le_mul_of_nonneg_right positive_tilt hμ]

include hf hf' in
lemma lower (hμ : 0 ≤ μ) (hm : μ ≤ D.mean f)
    (ha : ∀ u ∈ A, ∑ j, f j (u j) ≤ 0.95 * μ) :
    D.law.prob A ≤ exp (-μ/1000) := by
  refine (D.tilted_bound f hf hf' (-(1/20)) (-(1/20) * (0.95 * μ)) A
    (fun u hu ↦ mul_le_mul_of_nonpos_left (ha u hu) (by norm_num))).trans ?_
  apply exp_le_exp.mpr
  have he : exp (-(1/20)) - 1 ≤ 0 := by linarith only [negative_tilt]
  linarith only [mul_le_mul_of_nonpos_left hm he, mul_le_mul_of_nonneg_right negative_tilt hμ]

include hf hf' in
lemma reserve (hm : D.mean f ≤ 340 * 0.19)
    (ha : ∀ u ∈ A, 2 * (340 * 0.19) ≤ ∑ j, f j (u j)) :
    D.law.prob A ≤ exp (-24.8) := by
  have hup : exp 0.693 ≤ 2 := by
    refine le_trans (Real.exp_bound' (by norm_num) (by norm_num) (by decide : 0 < 7)) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  refine (D.tilted_bound f hf hf' 0.693 (0.693 * (2 * (340 * 0.19))) A
    (fun u hu ↦ mul_le_mul_of_nonneg_left (ha u hu) (by norm_num))).trans ?_
  apply exp_le_exp.mpr
  have he : 0 ≤ exp 0.693 - 1 := sub_nonneg.mpr (one_le_exp (by norm_num))
  linarith only [mul_le_mul_of_nonneg_left hm he,hup]

include hf hf' in
lemma local_factor (hm : 1080 * 0.19 ≤ D.mean f)
    (ha : ∀ u ∈ A, ∑ j, f j (u j) ≤ 1080 * 0.19 / 3) :
    D.law.prob A ≤ exp (-60) := by
  have hup : exp (-1) ≤ 0.37 := by
    rw [exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    linarith only [exp_lower]
  refine (D.tilted_bound f hf hf' (-1) (-1 * (1080 * 0.19 / 3)) A
    (fun u hu ↦ mul_le_mul_of_nonpos_left (ha u hu) (by norm_num))).trans ?_
  apply exp_le_exp.mpr
  have he : exp (-1) - 1 ≤ 0 := by linarith only [hup]
  linarith only [mul_le_mul_of_nonpos_left hm he,hup]

end Chvatal.V49.Sampling

end

/- Chvatal.V49.Sampling.Deviations -/
section

namespace Chvatal.V49.Sampling

open Finset LocalLemma Join.Sample
open scoped Classical

noncomputable section

variable {V I J B C : Type*} [Fintype V] [DecidableEq V] [Fintype I] [Fintype J]
    [Fintype B] [Fintype C] {ν p : ℝ} {m n : ℕ}

def deviations (p : ℝ) (S : Finset V) (n : ℕ) (b : Bool) : Set (V → Bool) :=
  if b then {u | 1.05 * p * n < ((selected S u).card : ℝ)}
  else {u | S.card = n ∧ ((selected S u).card : ℝ) < 0.95 * p * n}

omit [Fintype V] [DecidableEq V] in
lemma dev_depends (S : Finset V) (b : Bool) : Depends (deviations p S n b) S := by
  intro u v he
  cases b <;> simp only [deviations, Bool.false_eq_true, ite_false, ite_true, Set.mem_ofPred_eq,
    selected_eq S he]

lemma deviation (hp : 0 < p) (hp' : p ≤ 1) (hr : 2000 * ν ≤ p)
    (S : Finset V) (hs : S.card ≤ n) (b : Bool) :
    (coins V hp hp').law.prob (deviations p S n b) ≤ Real.exp (-2 * ν * n) := by
  have ht (x : V) (b : Bool) : 0 ≤ toss S x b := by unfold toss; split <;> norm_num
  have ht' (x : V) (b : Bool) : toss S x b ≤ 1 := by unfold toss; split <;> norm_num
  have he : Real.exp (-(p*n)/1000) ≤ Real.exp (-2*ν*n) :=
    Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg n)])
  cases b
  · by_cases h : S.card = n
    · refine le_trans (Sampling.lower _ (toss S) ht ht' (μ := p*n) (by positivity) ?_ ?_) he
      · rw [mean,h]
      intro u hu
      rw [total,← mul_assoc]
      exact hu.2.le
    · have he' : deviations p S n false = ∅ := by ext; simp [deviations,h]
      rw [he',Law.empty]
      exact (Real.exp_pos _).le
  · refine le_trans (Sampling.upper _ (toss S) ht ht' (μ := p*n) (by positivity) ?_ ?_) he
    · rw [mean]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hs) hp.le
    intro u hu
    rw [total,← mul_assoc]
    exact le_of_lt hu

def upper_short (p : ℝ) (S : Finset V) : Set (V → Bool) :=
  {u | 2 * p * 340 < ((selected S u).card : ℝ)}

def lower_short (p : ℝ) (S : Finset V) : Set (V → Bool) :=
  {u | ((selected S u).card : ℝ) < p * 1080 / 3}

lemma reserve_bound (hp : 0 < p) (hp' : p ≤ 1) (h : p = 0.19) (S : Finset V)
    (hs : S.card ≤ 340) : (coins V hp hp').law.prob (upper_short p S) ≤ Real.exp (-24.8) := by
  refine reserve _ (toss S) (fun _ _ ↦ by unfold toss; split <;> norm_num)
    (fun _ _ ↦ by unfold toss; split <;> norm_num) ?_ ?_
  · rw [mean,h]
    have hh : (S.card:ℝ) ≤ 340 := by exact_mod_cast hs
    linarith
  intro u hu
  rw [total]
  change 2*p*340 < ((selected S u).card : ℝ) at hu
  linarith

lemma factor_bound (hp : 0 < p) (hp' : p ≤ 1) (h : p = 0.19) (S : Finset V)
    (hs : S.card = 1080) :
    (coins V hp hp').law.prob (lower_short p S) ≤ Real.exp (-60) := by
  refine local_factor _ (toss S) (fun _ _ ↦ by unfold toss; split <;> norm_num)
    (fun _ _ ↦ by unfold toss; split <;> norm_num) ?_ ?_
  · rw [mean,h,hs]
    norm_num
  intro u hu
  rw [total]
  change ((selected S u).card : ℝ) < p*1080/3 at hu
  linarith

end

end Chvatal.V49.Sampling

end

/- Chvatal.V49.Sampling.Short -/
section

namespace Chvatal.V49.Sampling

open Real LocalLemma

noncomputable section

variable {I B C J : Type*} [Fintype I] [Fintype B] [Fintype C] [DecidableEq J]
    [Fintype J] {Y : J → Type*} [∀ j, Fintype (Y j)] (D : ProductLaw Y)

/-- In the draw with probability 0.19, allow a disjoint family of
reserve lists of length 340 and the neighborhoods of a 1080-factor.
The two short families can coexist with all the long tests. -/
theorem with_short (U : I → Finset J) (W : B → Finset J) (F : C → Finset J)
    (len : I → ℕ) (bad : (I ⊕ B ⊕ C) → Set (∀ j, Y j))
    (hd : ∀ i, Depends (bad i) (Sum.elim U (Sum.elim W F) i))
    (hl : ∀ i, 10^7 ≤ len i) (hs : ∀ i, (U i).card ≤ 2 * len i)
    (hw : ∀ b, (W b).card ≤ 340) (hf : ∀ c, (F c).card ≤ 1080)
    (hb : ∀ i, D.law.prob (bad (.inl i)) ≤ exp (-2 * 0.00004 * len i))
    (hwb : ∀ b, D.law.prob (bad (.inr (.inl b))) ≤ exp (-24.8))
    (hfb : ∀ c, D.law.prob (bad (.inr (.inr c))) ≤ exp (-60))
    (hc : ∀ j (r : ℕ), (((testsAt U j).filter fun i ↦ len i = r).card : ℝ) ≤
      exp (0.00004 * r / 2))
    (hwc : ∀ j, (testsAt W j).card ≤ 1) (hfc : ∀ j, (testsAt F j).card ≤ 1080) :
    0 < D.law.prob (avoid bad Finset.univ) ∧ ∃ ω, ∀ i, ω ∉ bad i := by
  let w : (I ⊕ B ⊕ C) → ℝ := Sum.elim (fun i ↦ 0.00004 * len i)
    (Sum.elim (fun _ ↦ 12.4) (fun _ ↦ 30))
  refine weighted D bad _ w (ν := 0.00004) hd ?_ ?_ ?_ ?_
  · rintro (i|b|c)
    · have h : ((U i).card : ℝ) ≤ 2 * len i := by exact_mod_cast hs i
      change 0.00004 * ((U i).card : ℝ) ≤ 2 * (0.00004 * len i)
      linarith
    · have h : ((W b).card : ℝ) ≤ 340 := by exact_mod_cast hw b
      change 0.00004 * ((W b).card : ℝ) ≤ 2 * 12.4
      linarith
    · have h : ((F c).card : ℝ) ≤ 1080 := by exact_mod_cast hf c
      change 0.00004 * ((F c).card : ℝ) ≤ 2 * 30
      linarith
  · rintro (i|b|c)
    · simpa only [w,Sum.elim_inl,mul_assoc] using hb i
    · convert hwb b using 2
      norm_num [w]
    · convert hfb c using 2
      norm_num [w]
  · rintro (i|b|c)
    · simpa only [w,Sum.elim_inl,neg_mul] using high.half (hl i)
    · change exp (-12.4) ≤ 1/2
      linarith only [short_sum, exp_pos (-30)]
    · change exp (-30) ≤ 1/2
      linarith only [short_sum, exp_pos (-12.4)]
  · intro j
    have he : (fun i ↦ exp (-w i)) = Sum.elim (fun i ↦ exp (-0.00004 * len i))
        (Sum.elim (fun _ : B ↦ exp (-12.4)) (fun _ : C ↦ exp (-30))) := by
      funext i
      rcases i with i|b|c <;> simp [w]
    rw [he,load_sum,load_sum,uniform_load,uniform_load]
    have h₀ := (load_by_length high.pos U len hl j (hc j)).trans high.sum
    have h₁ : ((testsAt W j).card : ℝ) ≤ 1 := by exact_mod_cast hwc j
    have h₂ : ((testsAt F j).card : ℝ) ≤ 1080 := by exact_mod_cast hfc j
    linarith only [h₀, short_sum, mul_le_mul_of_nonneg_right h₁ (exp_pos (-12.4)).le,
      mul_le_mul_of_nonneg_right h₂ (exp_pos (-30)).le]

end

end Chvatal.V49.Sampling

end

/- Chvatal.V49.Sampling.Simultaneous -/
section

namespace Chvatal.V49.Sampling

open Finset LocalLemma Join.Sample
open scoped Classical

noncomputable section

variable {V I J B C : Type*} [Fintype V] [DecidableEq V] [Fintype I] [Fintype J]
    [Fintype B] [Fintype C] {ν p : ℝ} {m n : ℕ}

theorem simultaneous (hp : 0 < p) (hp' : p ≤ 1) (hν : Cutoff ν m)
    (S : I → Finset V) (n : I → ℕ) (bad : I → Set (V → Bool))
    (hd : ∀ i, Depends (bad i) (S i)) (hl : ∀ i, m ≤ n i)
    (hs : ∀ i, (S i).card ≤ 2 * n i)
    (hb : ∀ i, (coins V hp hp').law.prob (bad i) ≤ Real.exp (-2*ν*n i))
    (hc : ∀ x r, ((tests S n x r).card : ℝ) ≤ Real.exp (ν*r/2))
    (W : B → Finset V) (F : C → Finset V)
    (hw : ∀ i, (W i).card ≤ 340) (hf : ∀ i, (F i).card = 1080)
    (hw' : ∀ x, (testsAt W x).card ≤ 1) (hf' : ∀ x, (testsAt F x).card ≤ 1080)
    (hshort : (Nonempty B ∨ Nonempty C) → p = 0.19 ∧ ν = 0.00004 ∧ m = 10^7) :
    ∃ u : V → Bool, (∀ i, u ∉ bad i) ∧ (∀ b, u ∉ upper_short p (W b)) ∧
      (∀ c, u ∉ lower_short p (F c)) := by
  by_cases hn : Nonempty B ∨ Nonempty C
  · obtain ⟨he,rfl,rfl⟩ := hshort hn
    let events : I ⊕ B ⊕ C → Set (V → Bool) :=
      Sum.elim bad (Sum.elim (fun b ↦ upper_short p (W b)) (fun c ↦ lower_short p (F c)))
    have hd' : ∀ i, Depends (events i) (Sum.elim S (Sum.elim W F) i) := by
      rintro (i|b|c)
      · exact hd i
      · intro u v huv
        change 2*p*340 < ((selected (W b) u).card : ℝ) ↔ 2*p*340 < ((selected (W b) v).card : ℝ)
        rw [selected_eq (W b) huv]
      · intro u v huv
        change ((selected (F c) u).card : ℝ) < p*1080/3 ↔ ((selected (F c) v).card : ℝ) < p*1080/3
        rw [selected_eq (F c) huv]
    obtain ⟨_,u,hu⟩ := with_short (coins V hp hp') S W F n events hd' hl hs hw
      (fun c ↦ (hf c).le) hb (fun b ↦ reserve_bound hp hp' he _ (hw b))
      (fun c ↦ factor_bound hp hp' he _ (hf c)) hc hw' hf'
    exact ⟨u,fun i ↦ hu (.inl i),fun b ↦ hu (.inr (.inl b)),fun c ↦ hu (.inr (.inr c))⟩
  obtain ⟨_,u,hu⟩ := convention (coins V hp hp') hν bad S n hd hl hs hb hc
  exact ⟨u,hu,fun b ↦ (hn (.inl ⟨b⟩)).elim,fun c ↦ (hn (.inr ⟨c⟩)).elim⟩

end

end Chvatal.V49.Sampling

end

/- Chvatal.V49.Sampling.Expansion -/
section

/-! # Incidence of the expansion lists -/

namespace Chvatal.V49.Sampling

open Real

variable {k g j : ℕ} {ν : ℝ}

lemma Cutoff.expansion (hk : 10^7 ≤ k) (hk' : k ≤ 10^30) (hg : 10^3*k^3 ≤ g)
    (hn : 10/(k:ℝ)^3 ≤ ν) (hj : 0 < j) :
    10^4 * (g:ℝ) * (10^20 * (g:ℝ)^2)^(2*j-1) ≤ exp (ν * ↑(g*j) / 4) := by
  let η := 10/(k:ℝ)^3
  let m := 10^3*k^3
  have hp : 0 < k := by omega
  have hv : 0 < η := by unfold η; positivity
  have hm : 0 < m := by unfold m; positivity
  have hg' := hm.trans_le hg
  have hmass : η/2 * m = 5000 := by
    unfold η m
    push_cast
    field_simp
    ring
  have hc : Cutoff (η/2) m := by
    refine ⟨by positivity,by linarith only [show η ≤ 1 from (low hk hk').small],?_,?_⟩
    · linarith
    have hu : m ≤ 10^93 :=
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk' 3)).trans (by norm_num)
    have h := ten_power hm hu
    norm_num at h
    linarith
  have hbudget : 2 * Real.log (10^20 * (g:ℝ)^2) ≤ ν * g / 4 := by
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    have hgm := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hg) (show 0 ≤ η/2 by positivity)
    change η/2 * m ≤ η/2 * g at hgm
    have hv' : η * g ≤ ν * g := mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg _)
    norm_num
    linarith only [hc.linear hg,hmass,hgm,hv',log_ten]
  have hfactor : 10^4 * (g:ℝ) ≤ 10^20 * (g:ℝ)^2 := by
    have hg₁ : 1 ≤ (g:ℝ) := by exact_mod_cast hg'
    exact mul_le_mul (by norm_num) (le_self_pow₀ hg₁ (by decide)) (by positivity) (by positivity)
  refine (mul_le_mul_of_nonneg_right hfactor (by positivity : 0 ≤
    (10^20 * (g:ℝ)^2)^(2*j-1))).trans ?_
  rw [← pow_succ',Nat.sub_add_cancel (by omega),← Real.log_le_iff_le_exp (by positivity),
    Real.log_pow]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right hbudget (Nat.cast_nonneg (α := ℝ) j)]

end Chvatal.V49.Sampling

end

/- Chvatal.V49.Sampling.Draw -/
section

namespace Chvatal.V49.Sampling

open Finset LocalLemma Join.Sample
open scoped Classical

noncomputable section

variable {V I J B C : Type*} [Fintype V] [DecidableEq V] [Fintype I] [Fintype J]
    [Fintype B] [Fintype C] {ν p : ℝ} {m n : ℕ}

omit [Fintype V] in
lemma mixed_incidence {S : I → Finset V} {n : I → ℕ}
    (hν : Cutoff ν m) (h : Ordinary m S n)
    {A : J → Finset V} {a : J → ℕ}
    (hA : ∀ j, m ≤ a j)
    (hc : ∀ x r, ((tests A a x r).card : ℝ) ≤ Real.exp (ν * r / 4))
    (x : V) (r : ℕ) :
    ((tests (Sum.elim (fun i : I × Bool ↦ S i.1) A)
      (Sum.elim (fun i : I × Bool ↦ n i.1) a) x r).card : ℝ) ≤ Real.exp (ν * r / 2) := by
  let B := tests S n x r
  let D := tests A a x r
  have he : tests (Sum.elim (fun i : I × Bool ↦ S i.1) A)
      (Sum.elim (fun i : I × Bool ↦ n i.1) a) x r =
        (B ×ˢ (univ : Finset Bool)).disjSum D := by
    ext z
    cases z <;> simp [tests, testsAt, B, D]
  rw [he,card_disjSum,card_product,card_univ,Fintype.card_bool]
  by_cases hr : m ≤ r
  · have hl : (B.card : ℝ) ≤ (r : ℝ)^4 := by exact_mod_cast h.incidence x r
    have hd : (D.card : ℝ) ≤ Real.exp (ν * r / 4) := hc x r
    push_cast
    linarith only [hν.incidence hr,hl,hd,Real.exp_pos (ν*r/4)]
  have he' : B = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    exact hr ((mem_filter.mp hi).2 ▸ h.long i)
  have he'' : D = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    exact hr ((mem_filter.mp hi).2 ▸ hA i)
  rw [he',he'']
  simp only [card_empty,zero_mul,zero_add,Nat.cast_zero]
  exact (Real.exp_pos _).le

/-- First draw with ordinary rows, expansion lists and the optional
short rows used in the inner reserve. -/
theorem draw (hp : 0 < p) (hp' : p ≤ 1) (hν : Cutoff ν m) (hr : 2000 * ν ≤ p)
    (S : I → Finset V) (n : I → ℕ) (hS : Ordinary m S n)
    (A : J → Finset V) (hA : ∀ j, m ≤ (A j).card)
    (hc : ∀ x r, ((tests A (fun j ↦ (A j).card) x r).card : ℝ) ≤ Real.exp (ν*r/4))
    (W : B → Finset V) (F : C → Finset V)
    (hw : ∀ i, (W i).card ≤ 340) (hf : ∀ i, (F i).card = 1080)
    (hw' : ∀ x, (testsAt W x).card ≤ 1) (hf' : ∀ x, (testsAt F x).card ≤ 1080)
    (hshort : (Nonempty B ∨ Nonempty C) → p = 0.19 ∧ ν = 0.00004 ∧ m = 10^7) :
    ∃ P : Finset V,
      (∀ i, ((S i ∩ P).card : ℝ) ≤ 1.05*p*n i ∧
        ((S i).card = n i → 0.95*p*n i ≤ ((S i ∩ P).card : ℝ))) ∧
      (∀ j, 0.95*p*(A j).card ≤ ((A j ∩ P).card : ℝ)) ∧
      (∀ i, ((W i ∩ P).card : ℝ) ≤ 2*p*340) ∧ (∀ i, p*1080/3 ≤ ((F i ∩ P).card : ℝ)) := by
  let U := Sum.elim (fun i : I × Bool ↦ S i.1) A
  let l := Sum.elim (fun i : I × Bool ↦ n i.1) (fun j ↦ (A j).card)
  let bad := Sum.elim (fun i : I × Bool ↦ deviations p (S i.1) (n i.1) i.2)
    (fun j ↦ deviations p (A j) (A j).card false)
  have hd : ∀ i, Depends (bad i) (U i) := by
    rintro (⟨i,b⟩|j)
    · exact dev_depends (S i) b
    · exact dev_depends (A j) false
  have hl : ∀ i, m ≤ l i := by
    rintro (i|j)
    · exact hS.long i.1
    · exact hA j
  have hs : ∀ i, (U i).card ≤ 2 * l i := by
    rintro (i|j)
    · exact (hS.size i.1).trans (by change n i.1 ≤ 2*n i.1; omega)
    · change (A j).card ≤ 2 * (A j).card
      omega
  have hb : ∀ i, (coins V hp hp').law.prob (bad i) ≤ Real.exp (-2*ν*l i) := by
    rintro (i|j)
    · exact deviation hp hp' hr (S i.1) (hS.size i.1) i.2
    · exact deviation hp hp' hr (A j) le_rfl false
  obtain ⟨u,hu,hu',hv⟩ := simultaneous hp hp' hν U l bad hd hl hs hb
    (mixed_incidence hν hS hA hc) W F hw hf hw' hf' hshort
  refine ⟨selected univ u,?_,?_,?_,?_⟩
  · intro i
    rw [selected_inter]
    exact ⟨le_of_not_gt (hu (.inl (i,true))),fun h ↦ le_of_not_gt
      (fun hh ↦ hu (.inl (i,false)) ⟨h,hh⟩)⟩
  · intro j
    rw [selected_inter]
    exact le_of_not_gt (fun h ↦ hu (.inr j) ⟨rfl,h⟩)
  · intro b
    rw [selected_inter]
    exact le_of_not_gt (hu' b)
  · intro c
    rw [selected_inter]
    exact le_of_not_gt (hv c)

end

end Chvatal.V49.Sampling

end

/- Chvatal.V49.Sampling.Second -/
section

namespace Chvatal.V49.Sampling

open Finset LocalLemma Join.Sample
open scoped Classical

noncomputable section

variable {V I J B C : Type*} [Fintype V] [DecidableEq V] [Fintype I] [Fintype J]
    [Fintype B] [Fintype C] {ν p : ℝ} {m n : ℕ}

lemma lower_half {E : Type*} [Fintype E] [DecidableEq E] {Y : E → Type*}
    [∀ e, Fintype (Y e)] (D : ProductLaw Y)
    (f : ∀ j, Y j → ℝ)
    (hf : ∀ j y, 0 ≤ f j y) (hf' : ∀ j y, f j y ≤ 1) :
    D.law.prob {u | (∑ j, f j (u j)) ≤ D.mean f / 2} ≤ Real.exp (-D.mean f / 8) := by
  have hh : Real.exp (-1) ≤ 3 / 8 := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    linarith only [exp_lower]
  have hn : 0 ≤ D.mean f := Finset.sum_nonneg fun j _ ↦
    Finset.sum_nonneg fun y _ ↦ mul_nonneg (D.nonneg j y) (hf j y)
  refine (D.tilted_bound f hf hf' (-1) (-D.mean f / 2) _ ?_).trans ?_
  · intro u hu
    change (∑ j, f j (u j)) ≤ D.mean f / 2 at hu
    linarith
  · exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right hh hn])

lemma matching_bound (hp : 0 < p) (hp' : p ≤ 1) (hr : 16*ν ≤ p^2)
    {M : Finset (V × V)} (hm : Matching M) :
    (coins V hp hp').law.prob (failure p M) ≤ Real.exp (-2*ν*M.card) := by
  have hp₂ : 0 < p ^ 2 := pow_pos hp _
  have hp₂' : p ^ 2 ≤ 1 := by nlinarith
  let D := coins ↥M hp₂ hp₂'
  let X := toss (univ : Finset ↥M)
  have he := lower_half D X
    (fun _ _ ↦ by unfold X toss; split <;> norm_num)
    (fun _ _ ↦ by unfold X toss; split <;> norm_num)
  rw [← D.prob_preimage (edge_factor hp hp' hm hp₂ hp₂'), show D.mean X =
      p ^ 2 * M.card by simp [D, X, mean]] at he
  refine le_trans ((coins V hp hp').law.mono ?_) (he.trans (Real.exp_le_exp.mpr ?_))
  · intro u hu
    change (∑ e, toss univ e (edgeVec M u e)) ≤ _
    rw [total, ← retain_eq]
    change ((retain M _).card : ℝ) < _ at hu
    linarith
  · linarith only [mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α := ℝ) M.card)]

/-- The second draw. A matching edge is retained when both endpoints
are drawn. Uniting the draw with any compulsory set can only help. -/
theorem second (hp : 0 < p) (hp' : p ≤ 1) (hν : Cutoff ν m)
    (hr : 2000 * ν ≤ p) (hr' : 16*ν ≤ p^2)
    (S : I → Finset V) (n : I → ℕ) (hS : Ordinary m S n)
    (M : J → Finset (V × V)) (hm : ∀ j, Matching (M j)) (hl : ∀ j, m ≤ (M j).card)
    (hc : ∀ x r, ((tests (fun j ↦ support (M j)) (fun j ↦ (M j).card) x r).card : ℝ) ≤
      Real.exp (ν*r/4))
    (W : B → Finset V) (hw : ∀ i, (W i).card ≤ 340)
    (hw' : ∀ x, (testsAt W x).card ≤ 1)
    (hshort : Nonempty B → p = 0.19 ∧ ν = 0.00004 ∧ m = 10^7) :
    ∃ P : Finset V, (∀ i, ((S i ∩ P).card : ℝ) ≤ 1.05*p*n i) ∧
      (∀ j, p^2/2*(M j).card ≤ ((retain (M j) P).card : ℝ)) ∧
      (∀ i, ((W i ∩ P).card : ℝ) ≤ 2*p*340) := by
  let U := Sum.elim (fun i : I × Bool ↦ S i.1) (fun j ↦ support (M j))
  let l := Sum.elim (fun i : I × Bool ↦ n i.1) (fun j ↦ (M j).card)
  let bad := Sum.elim (fun i : I × Bool ↦ deviations p (S i.1) (n i.1) i.2)
    (fun j ↦ failure p (M j))
  have hd : ∀ i, Depends (bad i) (U i) := by
    rintro (⟨i,b⟩|j)
    · exact dev_depends (S i) b
    · exact failure_depends _ _
  have hlen : ∀ i, m ≤ l i := by
    rintro (i|j)
    · exact hS.long i.1
    · exact hl j
  have hs : ∀ i, (U i).card ≤ 2 * l i := by
    rintro (i|j)
    · exact (hS.size i.1).trans (by change n i.1 ≤ 2*n i.1; omega)
    · exact support_size _
  have hb : ∀ i, (coins V hp hp').law.prob (bad i) ≤ Real.exp (-2*ν*l i) := by
    rintro (i|j)
    · exact deviation hp hp' hr (S i.1) (hS.size i.1) i.2
    · exact matching_bound hp hp' hr' (hm j)
  let F := fun _ : Empty ↦ (∅ : Finset V)
  have hc' (x : V) : (testsAt F x).card ≤ 1080 := by simp [testsAt]
  obtain ⟨u,hu,hu',_⟩ := simultaneous hp hp' hν U l bad hd hlen hs hb
    (mixed_incidence hν hS hl hc) W F hw (fun i ↦ nomatch i) hw' hc'
      (fun h ↦ hshort (h.resolve_right (fun ⟨i⟩ ↦ nomatch i)))
  refine ⟨selected univ u,?_,fun j ↦ le_of_not_gt (hu (.inr j)),?_⟩
  · intro i
    rw [selected_inter]
    exact le_of_not_gt (hu (.inl (i,true)))
  · intro b
    rw [selected_inter]
    exact le_of_not_gt (hu' b)

end

end Chvatal.V49.Sampling

end

/- Chvatal.V49.Sampling.Extra -/
section

namespace Chvatal.V49.Sampling

open Finset LocalLemma Join.Sample
open scoped Classical

noncomputable section

variable {V I J K : Type*} [Fintype V] [DecidableEq V] [Fintype I] [Fintype J]
    [Fintype K] {ν p : ℝ} {m n : ℕ}

/- The extra tests used for the sparse draw with very small probability
occupy the last quarter-exponent allowance in the incidence estimate. -/
omit [Fintype V] in
lemma extra_incidence {S : I → Finset V} {n : I → ℕ}
    (hν : Cutoff ν m) (h : Ordinary m S n)
    {A : J → Finset V} {a : J → ℕ}
    (hA : ∀ j, m ≤ a j)
    (hc : ∀ x r, ((tests A a x r).card : ℝ) ≤ Real.exp (ν * r / 4))
    (X : K → Finset V) (l : K → ℕ) (hlong : ∀ i, m ≤ l i)
    (hcount : ∀ x r, ((tests X l x r).card : ℝ) ≤ Real.exp (ν*r/4))
    (x : V) (r : ℕ) :
    ((tests (Sum.elim (fun i : I × Bool ↦ S i.1) (Sum.elim A X))
      (Sum.elim (fun i : I × Bool ↦ n i.1) (Sum.elim a l)) x r).card : ℝ) ≤ Real.exp (ν * r / 2) := by
  let B := tests S n x r
  let D := tests A a x r
  let E := tests X l x r
  have he : tests (Sum.elim (fun i : I × Bool ↦ S i.1) (Sum.elim A X))
      (Sum.elim (fun i : I × Bool ↦ n i.1) (Sum.elim a l)) x r =
        (B ×ˢ (univ : Finset Bool)).disjSum (D.disjSum E) := by
    ext z
    rcases z with i|j|k <;> simp [tests, testsAt, B, D, E]
  rw [he,card_disjSum,card_disjSum,card_product,card_univ,Fintype.card_bool]
  by_cases hr : m ≤ r
  · have hl : (B.card : ℝ) ≤ (r : ℝ)^4 := by exact_mod_cast h.incidence x r
    have hd : (D.card : ℝ) ≤ Real.exp (ν * r / 4) := hc x r
    have he₀ : (E.card : ℝ) ≤ Real.exp (ν * r / 4) := hcount x r
    push_cast
    linarith only [hν.incidence hr,hl,hd,he₀]
  have he' : B = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    exact hr ((mem_filter.mp hi).2 ▸ h.long i)
  have he'' : D = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    exact hr ((mem_filter.mp hi).2 ▸ hA i)
  have he₃ : E = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    exact hr ((mem_filter.mp hi).2 ▸ hlong i)
  rw [he',he'',he₃]
  simp only [card_empty,zero_mul,zero_add,Nat.cast_zero]
  exact (Real.exp_pos _).le

theorem with_extra (hp : 0 < p) (hp' : p ≤ 1) (hν : Cutoff ν m) (hr : 2000 * ν ≤ p)
    (S : I → Finset V) (n : I → ℕ) (hS : Ordinary m S n)
    (A : J → Finset V) (a : J → ℕ) (bad : J → Set (V → Bool))
    (hA : ∀ j, m ≤ a j) (hsize : ∀ j, (A j).card ≤ 2 * a j)
    (hdep : ∀ j, Depends (bad j) (A j))
    (hpr : ∀ j, (coins V hp hp').law.prob (bad j) ≤ Real.exp (-2*ν*a j))
    (hc : ∀ x r, ((tests A a x r).card : ℝ) ≤ Real.exp (ν*r/4))
    (X : K → Finset V) (l : K → ℕ) (events : K → Set (V → Bool))
    (hd : ∀ i, Depends (events i) (X i)) (hlong : ∀ i, m ≤ l i)
    (hs : ∀ i, (X i).card ≤ 2 * l i)
    (hb : ∀ i, (coins V hp hp').law.prob (events i) ≤ Real.exp (-2*ν*l i))
    (hcount : ∀ x r, ((tests X l x r).card : ℝ) ≤ Real.exp (ν*r/4)) :
    ∃ u : V → Bool, (∀ i b, u ∉ deviations p (S i) (n i) b) ∧
      (∀ j, u ∉ bad j) ∧ ∀ i, u ∉ events i := by
  let U := Sum.elim (fun i : I × Bool ↦ S i.1) (Sum.elim A X)
  let len := Sum.elim (fun i : I × Bool ↦ n i.1) (Sum.elim a l)
  let allBad := Sum.elim (fun i : I × Bool ↦ deviations p (S i.1) (n i.1) i.2)
    (Sum.elim bad events)
  have deps : ∀ i, Depends (allBad i) (U i) := by
    rintro (⟨i,b⟩|j|k)
    · exact dev_depends (S i) b
    · exact hdep j
    · exact hd k
  have long : ∀ i, m ≤ len i := by
    rintro (i|j|k)
    · exact hS.long i.1
    · exact hA j
    · exact hlong k
  have sz : ∀ i, (U i).card ≤ 2 * len i := by
    rintro (i|j|k)
    · exact (hS.size i.1).trans (by change n i.1 ≤ 2*n i.1; omega)
    · exact hsize j
    · exact hs k
  have pr : ∀ i, (coins V hp hp').law.prob (allBad i) ≤ Real.exp (-2*ν*len i) := by
    rintro (i|j|k)
    · exact deviation hp hp' hr (S i.1) (hS.size i.1) i.2
    · exact hpr j
    · exact hb k
  obtain ⟨_,u,hu⟩ := convention (coins V hp hp') hν allBad U len deps long sz pr
    (extra_incidence hν hS hA hc X l hlong hcount)
  exact ⟨u,fun i b ↦ hu (.inl (i,b)),fun j ↦ hu (.inr (.inl j)),fun i ↦ hu (.inr (.inr i))⟩

theorem draw_extra (hp : 0 < p) (hp' : p ≤ 1) (hν : Cutoff ν m) (hr : 2000 * ν ≤ p)
    (S : I → Finset V) (n : I → ℕ) (hS : Ordinary m S n)
    (A : J → Finset V) (hA : ∀ j, m ≤ (A j).card)
    (hc : ∀ x r, ((tests A (fun j ↦ (A j).card) x r).card : ℝ) ≤ Real.exp (ν*r/4))
    (X : K → Finset V) (l : K → ℕ) (events : K → Set (V → Bool))
    (hd : ∀ i, Depends (events i) (X i)) (hlong : ∀ i, m ≤ l i)
    (hs : ∀ i, (X i).card ≤ 2 * l i)
    (hb : ∀ i, (coins V hp hp').law.prob (events i) ≤ Real.exp (-2*ν*l i))
    (hcount : ∀ x r, ((tests X l x r).card : ℝ) ≤ Real.exp (ν*r/4)) :
    ∃ u : V → Bool, let P := selected univ u;
      (∀ i, ((S i ∩ P).card : ℝ) ≤ 1.05*p*n i ∧
        ((S i).card = n i → 0.95*p*n i ≤ ((S i ∩ P).card : ℝ))) ∧
      (∀ j, 0.95*p*(A j).card ≤ ((A j ∩ P).card : ℝ)) ∧ ∀ i, u ∉ events i := by
  obtain ⟨u,hu,hv,he⟩ := with_extra hp hp' hν hr S n hS A (fun j ↦ (A j).card)
    (fun j ↦ deviations p (A j) (A j).card false) hA (fun j ↦ by omega)
    (fun j ↦ dev_depends _ _) (fun j ↦ deviation hp hp' hr _ le_rfl _) hc
    X l events hd hlong hs hb hcount
  refine ⟨u,?_,?_,he⟩
  · intro i
    rw [selected_inter]
    exact ⟨le_of_not_gt (hu i true),fun h ↦ le_of_not_gt (fun hh ↦ hu i false ⟨h,hh⟩)⟩
  · intro j
    rw [selected_inter]
    exact le_of_not_gt (fun h ↦ hv j ⟨rfl,h⟩)

theorem second_extra (hp : 0 < p) (hp' : p ≤ 1) (hν : Cutoff ν m)
    (hr : 2000 * ν ≤ p) (hr' : 16*ν ≤ p^2)
    (S : I → Finset V) (n : I → ℕ) (hS : Ordinary m S n)
    (M : J → Finset (V × V)) (hm : ∀ j, Matching (M j)) (hl : ∀ j, m ≤ (M j).card)
    (hc : ∀ x r, ((tests (fun j ↦ support (M j)) (fun j ↦ (M j).card) x r).card : ℝ) ≤
      Real.exp (ν*r/4))
    (X : K → Finset V) (l : K → ℕ) (events : K → Set (V → Bool))
    (hd : ∀ i, Depends (events i) (X i)) (hlong : ∀ i, m ≤ l i)
    (hs : ∀ i, (X i).card ≤ 2 * l i)
    (hb : ∀ i, (coins V hp hp').law.prob (events i) ≤ Real.exp (-2*ν*l i))
    (hcount : ∀ x r, ((tests X l x r).card : ℝ) ≤ Real.exp (ν*r/4)) :
    ∃ u : V → Bool, let P := selected univ u;
      (∀ i, ((S i ∩ P).card : ℝ) ≤ 1.05*p*n i) ∧
      (∀ j, p^2/2*(M j).card ≤ ((retain (M j) P).card : ℝ)) ∧ ∀ i, u ∉ events i := by
  obtain ⟨u,hu,hv,he⟩ := with_extra hp hp' hν hr S n hS (fun j ↦ support (M j))
    (fun j ↦ (M j).card) (fun j ↦ failure p (M j)) hl (fun j ↦ support_size _)
    (fun j ↦ failure_depends _ _) (fun j ↦ matching_bound hp hp' hr' (hm j)) hc
    X l events hd hlong hs hb hcount
  refine ⟨u,?_,fun j ↦ le_of_not_gt (hv j),he⟩
  intro i
  rw [selected_inter]
  exact le_of_not_gt (hu i true)

end

end Chvatal.V49.Sampling

end

/- Chvatal.V49.Sampling.Loss -/
section

/-!
# An explicit coefficient for the two leaf transfers

The same dyadic-scale argument works with D equal to the fourth
power of k. Bounding both coefficients by a multiple of k^4(c+1)
and the degree by k^2 leaves two spare powers of k.
-/

namespace Chvatal.V49.Sampling

open Cuts

lemma denominator_bound : (1:ℝ)/100 ≤ 1 - 2^(-(1/8):ℝ) := by
  suffices (2:ℝ)^(-(1/8):ℝ) ≤ 99/100 by linarith
  apply le_of_pow_le_pow_left₀ (by decide : (8:ℕ) ≠ 0) (by positivity)
  rw [← Real.rpow_mul_natCast (by norm_num),
    show (-(1/8):ℝ) * (↑(8:ℕ):ℝ) = -1 by norm_num,Real.rpow_neg_one]
  norm_num

variable {k Δ : ℕ} {p c ν : ℝ}

lemma theta_lower (hk : 10^7 ≤ k) (hp : 1/(4*(k:ℝ)) ≤ p) :
    1 ≤ 32 * (k:ℝ)^2 * (p^2/2) := by
  have h : 0 < k := by omega
  have h₁ := (div_le_iff₀ (by positivity)).mp hp
  have h₂ := pow_le_pow_left₀ (by norm_num) h₁ 2
  linarith only [h₂]

lemma loss_bound (hk : 10^7 ≤ k) (hd : Δ ≤ 3+12*k) (hc : 0 ≤ c)
    (hp : 1/(4*(k:ℝ)) ≤ p) :
    loss Δ ((k:ℝ)^4) (1/(400*(c+1))) (p^2/2) ≤ (k:ℝ)^8*(c+1) := by
  have h₀ : (10:ℝ)^7 ≤ k := by exact_mod_cast hk
  have h₁ : 1 ≤ (k:ℝ) := by linarith
  have hk' : (0:ℝ) < k := by linarith
  have hp' : 0 < p := lt_of_lt_of_le (by positivity) hp
  have hc' : 1 ≤ c+1 := by linarith
  have h₂ : (10:ℝ)^14 ≤ (k:ℝ)^2 := (by norm_num : (10:ℝ)^14 ≤ (10^7)^2).trans
    (pow_le_pow_left₀ (by norm_num) h₀ _)
  have hdeg : (Δ:ℝ) ≤ (k:ℝ)^2 := by
    have hh : (Δ:ℝ) ≤ 3+12*(k:ℝ) := by exact_mod_cast hd
    nlinarith
  let X := (k:ℝ)^4*(c+1)
  have hx : 1 ≤ X := one_le_mul_of_one_le_of_one_le (one_le_pow₀ h₁) hc'
  have hx' : 0 ≤ X := by linarith
  let h := 1/(400*(c+1))
  have hh : 0 < h := by unfold h; positivity
  have ha : 2*(k:ℝ)^4/h = 800*X := by unfold h X; field_simp; ring
  have hb : 2/(h*(p^2/2)) ≤ 25600*X := by
    have ht := theta_lower hk hp
    have ht' : 1 ≤ 32*(k:ℝ)^4*(p^2/2) :=
      ht.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h₁ (by decide)) (by norm_num))
        (by positivity))
    rw [div_le_iff₀ (by positivity)]
    unfold X h
    field_simp
    linarith only [ht']
  have hb' : 1 + 2/(h*(p^2/2)) ≤ 25601*X := by linarith
  have he : coefficient Δ 1 (2*(k:ℝ)^4/h) (2/(h*(p^2/2))) ≤ 200000*X*(k:ℝ)^2 := by
    unfold coefficient
    rw [ha,Nat.cast_one,div_one]
    have h₃ := mul_le_mul hb' (mul_le_mul_of_nonneg_left hdeg (by norm_num : (0:ℝ) ≤ 4))
      (by positivity) (by positivity)
    linarith only [h₃, hb, mul_le_mul_of_nonneg_left hdeg hx',
      mul_le_mul_of_nonneg_left h₂ hx',hx']
  unfold loss
  rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) denominator_bound)]
  refine he.trans ?_
  have hh₂ : (200000:ℝ) ≤ (1/100)*(k:ℝ)^2 := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left denominator_bound (by positivity))
  unfold X
  linarith only [mul_le_mul_of_nonneg_right hh₂
    (by positivity : 0 ≤ (k:ℝ)^6 * (c+1))]

lemma log_budget (hk : 10^7 ≤ k) (hk' : k ≤ 10^30) (hn : 10/(k:ℝ)^3 ≤ ν) :
    Real.log (Cuts.factor (768*k^2)) + 40 ≤ ν/4 * (k:ℝ)^4 := by
  have h₀ : 0 < k := by omega
  have h₁ : (k:ℝ) ≤ 10^30 := by exact_mod_cast hk'
  have h₂ : (10:ℝ)^7 ≤ k := by exact_mod_cast hk
  have he : Cuts.factor (768*k^2) ≤ (10:ℝ)^100 := by
    unfold Cuts.factor
    push_cast
    refine le_trans ?_ (by norm_num : 64*(768*((10:ℝ)^30)^2)*(10^16)^2 ≤ 10^100)
    gcongr
  have hh := Real.log_le_log (by unfold Cuts.factor; positivity) he
  rw [Real.log_pow] at hh
  have hh' : 10 * (k:ℝ) ≤ ν * (k:ℝ)^4 := by
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mp hn)
      (Nat.cast_nonneg (α := ℝ) k)]
  norm_num at hh
  linarith only [hh,log_ten,h₂,hh']

end Chvatal.V49.Sampling

end

/- Chvatal.V49.Sampling.Transfer -/
section

/-!
# Preserving components under the two numerical draws

The matchings are fixed before the choice of the vertex set A.
It suffices to retain the nonleaves of the tree and a prescribed
fraction of each matching. All constants are uniform in the graph.
-/

namespace Chvatal.V49.Sampling

open Finset Join.Sample Cuts

variable {V : Type*} [Finite V] [DecidableEq V] {G T : SimpleGraph V}
    {k Δ : ℕ} {p c ν d : ℝ}

theorem transfer (hk : 10^7 ≤ k) (hk' : k ≤ 10^30) (hn : 10/(k:ℝ)^3 ≤ ν)
    (hp : 1/(4*(k:ℝ)) ≤ p) (hp' : p ≤ 1) (hc : 0 ≤ c)
    (hd : d = 3/4 ∨ d = 1/2) (hg : Power G d c)
    (hle : T ≤ G) (ht : T.IsTree) (hdeg : ∀ v, (T.neighborSet v).ncard ≤ 3+12*k) :
    ∃ H : Finset (Finset (V × V)), Bundle (k^4) (ν/4) H ∧
      ∀ A : Finset V, (∀ v ∉ A, (T.neighborSet v).ncard = 1) →
        (∀ M ∈ H, p^2/2 * M.card ≤ ((retain M A).card : ℝ)) →
        Power (G.induce (↑A : Set V)) (d-1/4) ((k:ℝ)^8 * (c+1)) := by
  let h := 1/(400*(c+1))
  have hh : 0 < h := by unfold h; positivity
  have hh' : 200*h*(1+2*|c|) ≤ 1 := by
    rw [abs_of_nonneg hc]
    unfold h
    field_simp
    linarith
  have h₀ : 0 < k := by omega
  have hv : 0 < ν := lt_of_lt_of_le (by positivity) hn
  have hp₀ : 0 < p := lt_of_lt_of_le (by positivity) hp
  have hd₀ : 1/4 ≤ d := by rcases hd with h|h <;> linarith
  have hd₁ : d ≤ 1 := by rcases hd with h|h <;> linarith
  have hL : 2/(p^2/2)*12 ≤ (↑(768*k^2:ℕ):ℝ) := by
    push_cast
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [theta_lower hk hp]
  have hD : 1 ≤ (k:ℝ)^4 := one_le_pow₀ (by exact_mod_cast h₀)
  obtain ⟨W,hw,_,hw'⟩ := all_scales ht.connected hdeg hg hd₀ hd₁
    (by positivity : 0 < p^2/2) (by nlinarith) (by positivity : 0 < ν/4)
    hh hh' (by positivity : 0 < 768*k^2) hL hD
    (by simp : (↑(k^4:ℕ):ℝ) ≤ (k:ℝ)^4) (log_budget hk hk' hn)
  refine ⟨W,hw,?_⟩
  intro A ha hs
  have he := hw' A (overlay T G A) (fun _ _ e ↦ .inl e)
    (fun _ hx _ hy e ↦ .inr ⟨hx,hy,e⟩) hs
  apply Power.enlarge _ (loss_bound hk (le_refl (3+12*k)) hc hp)
  apply he.restrict (by linarith)
  · intro x hx y hy
    exact ⟨fun e ↦ .inr ⟨hx,hy,e⟩,fun e ↦ e.elim (fun f ↦ hle f) (fun f ↦ f.2.2)⟩
  · intro x hx y hy z hz
    exact (Set.ncard_le_one_iff_subsingleton.mp (ha x hx).le)
      (Or.resolve_right hy (fun e ↦ hx e.1)) (Or.resolve_right hz (fun e ↦ hx e.1))

end Chvatal.V49.Sampling

end

/- Chvatal.V49.Sampling.Screen -/
section

/-!
# The mandatory vertices of the second draw

Attach omitted vertices as leaves to the chosen set. A proportion
p/3 in every factor neighborhood permits at most 12k new leaves
per old vertex. Thus the same numerical transfer works in each part.
-/

namespace Chvatal.V49.Sampling

open Finset SimpleGraph Join.Sample
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {G F : SimpleGraph V}
    {k Q f : ℕ} {ν p d c : ℝ}

theorem screen (hk : 10^7 ≤ k) (hk' : k ≤ 10^30) (hn : 10/(k:ℝ)^3 ≤ ν)
    (hp : 1/(4*(k:ℝ)) ≤ p) (hp' : p ≤ 1) (hc : 0 ≤ c)
    (hq : 1 ≤ Q) (hf : 0 < f)
    {Y : Finset V} (hne : Y.Nonempty) (ht : Tough (G.induce (↑Y : Set V)) Q)
    (hs : F ≤ G) (hdeg : ∀ x, (F.neighborSet x).ncard = f)
    (hin : ∀ x, p / 3 * f ≤ ((F.neighborSet x ∩ (↑Y : Set V)).ncard : ℝ))
    (hd : d = 3/4 ∨ d = 1/2) (hpow : Power G d c) :
    ∃ H : Finset (Finset (V × V)), Bundle (k^4) (ν/4) H ∧
      ∀ A : Finset V, Y ⊆ A → (∀ M ∈ H, p^2 / 2 * M.card ≤ ((retain M A).card : ℝ)) →
        Power (G.induce (↑A : Set V)) (d - 1/4) ((k:ℝ)^8*(c+1)) := by
  let a := 12*k
  have hk₀ : 0 < k := by omega
  have ha : 1 ≤ p / 3 * a := by
    unfold a
    push_cast
    linarith only [(div_le_iff₀ (by positivity)).mp hp]
  have hmin : ∀ v ∉ (↑Y : Set V), f ≤ (F.neighborSet v ∩ (↑Y : Set V)).ncard * a := by
    intro v _
    have hc : (f : ℝ) ≤ ((F.neighborSet v ∩ (↑Y : Set V)).ncard : ℝ) * a := by
      linarith only [mul_le_mul_of_nonneg_right (hin v) (Nat.cast_nonneg a),
        mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg f)]
    exact_mod_cast hc
  obtain ⟨T, hT, htree, _, _, hlow, hleaf⟩ :=
    ht.extend_by_leaves hq hne hf hs (fun v ↦ (hdeg v).le) hmin
  have hout : ∀ v ∉ Y, (T.neighborSet v).ncard = 1 := by
    intro v hv
    obtain ⟨x, _, he⟩ := hleaf v hv
    rw [he, Set.ncard_singleton]
  have hb : ∀ v, (T.neighborSet v).ncard ≤ 3 + a := by
    intro v
    by_cases hv : v ∈ Y
    · exact hlow v hv
    · rw [hout v hv]
      omega
  obtain ⟨H, hh, h⟩ := transfer hk hk' hn hp hp' hc hd hpow hT htree hb
  exact ⟨H, hh, fun A hA ↦ h A (fun v hv ↦ hout v (fun hy ↦ hv (hA hy)))⟩

end Chvatal.V49.Sampling

end
