import Chvatal.ShortTrees.Partitions

/-!
# Counting the surviving labels

A family of pairs connects a set of labels if every Boolean function
equal on each pair is constant on the set. Contracting a pair gives
the bound of one plus the number of pairs. We apply it after splitting
pieces, repairing the lost child arcs and restoring damaged paths.
-/

namespace Chvatal.ShortTrees

open Finset
open scoped Classical

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P B S U : Finset V}
    {s m a R : ℕ} {F : Finset (Finset V)}

def Joins (A : Finset V) (E : Finset (V × V)) : Prop :=
  ∀ c : V → Bool, (∀ e ∈ E, c e.1 = c e.2) →
    ∀ x ∈ A, ∀ y ∈ A, c x = c y

lemma Joins.bound {A : Finset V} {E : Finset (V × V)} (h : Joins A E) :
    A.card ≤ E.card + 1 := by
  generalize he : E.card = n
  induction n using Nat.strong_induction_on generalizing A E with
  | h n ih =>
    by_cases hn : E.Nonempty
    case neg =>
      rw [not_nonempty_iff_eq_empty.mp hn] at h
      have hh : A.card ≤ 1 := by
        apply card_le_one.mpr
        intro x hx y hy
        have := h (fun z ↦ decide (x = z)) (by simp) x hx y hy
        simpa using this
      omega
    obtain ⟨⟨u, v⟩, huv⟩ := hn
    let g (x : V) := if x = v then u else x
    let D := (E.erase (u, v)).image (fun p ↦ (g p.1, g p.2))
    have hj : Joins (A.image g) D := by
      intro c hc x hx y hy
      obtain ⟨x, hx', rfl⟩ := mem_image.mp hx
      obtain ⟨y, hy', rfl⟩ := mem_image.mp hy
      refine h (fun z ↦ c (g z)) ?_ x hx' y hy'
      intro p hp
      by_cases heq : p = (u, v)
      · subst p
        simp [g]
      · exact hc _ (mem_image_of_mem _ (mem_erase.mpr ⟨heq, hp⟩))
    have hlt : D.card < n := (card_image_le.trans_lt (card_erase_lt_of_mem huv)).trans_eq he
    have hc := ih _ hlt hj rfl
    have hsub : A.erase v ⊆ A.image g := by
      intro z hz
      obtain ⟨hne, hz⟩ := mem_erase.mp hz
      exact mem_image.mpr ⟨z, hz, by simp [g, hne]⟩
    have hh := (card_le_card hsub).trans hc
    by_cases hv : v ∈ A
    · rw [card_erase_of_mem hv] at hh
      omega
    · rw [erase_eq_of_notMem hv] at hh
      omega

/-- A route is specified by its endpoints and its internal vertex set. -/
structure Route (V : Type*) where
  start : V
  stop : V
  inside : Finset V
  deriving DecidableEq

def Route.used (p : Route V) := insert p.start (insert p.stop p.inside)

def Route.Valid (p : Route V) (G : SimpleGraph V) (P : Finset V) : Prop :=
  p.start ∈ P ∧ p.stop ∈ P ∧ ∀ c : V → V, ConstantOnEdges G p.used c →
    c p.start = c p.stop

/-- Spanning connections on the nodes of a partition. Cycles in
the connections do not affect the component estimate. -/
structure Links (G : SimpleGraph V) (P : Finset V) (b : V → V)
    (K : Finset (Route V)) : Prop where
  valid : ∀ p ∈ K, p.Valid G P
  joins : ∀ c : V → Bool,
    (∀ x ∈ P, ∀ y ∈ P, b x = b y → c x = c y) →
    (∀ p ∈ K, c p.start = c p.stop) → ∀ x ∈ P, ∀ y ∈ P, c x = c y

lemma Packing.piece_subset (pack : Packing G m a P F B) {D} (hd : D ∈ F) : D ⊆ P := by
  intro x hx
  rw [← pack.cover]
  exact mem_union_right _ (mem_biUnion.mpr ⟨D, hd, hx⟩)

lemma Packing.piece_out (pack : Packing G m a P F B) {D x} (hd : D ∈ F) (hx : x ∈ D) :
    x ∉ B := fun hb ↦ disjoint_left.mp pack.disj hb (mem_biUnion.mpr ⟨D, hd, hx⟩)

lemma Packing.bare_subset (pack : Packing G m a P F B) : B ⊆ P := by
  rw [← pack.cover]
  exact subset_union_left

/-- Assign labels also to deleted vertices in pieces. One pair for
each surviving label other than a chosen first label makes the piece
monochromatic. A completely deleted piece needs no pair. -/
lemma Packing.repair [Nonempty V] (pack : Packing G m a P F B)
    {c : V → V} (hc : ConstantOnEdges G (P \ S) c) :
    ∃ (d : V → V) (E : Finset (V × V)),
      (∀ x ∉ S, d x = c x) ∧ a * E.card ≤ S.card ∧
      ∀ b : V → Bool, (∀ e ∈ E, b e.1 = b e.2) →
        ∀ D ∈ F, ∀ x ∈ D, ∀ y ∈ D, b (d x) = b (d y) := by
  let L (D : Finset V) := (D \ S).image c
  have hr : ∀ D, ∃ v, (L D).Nonempty → v ∈ L D := by
    intro D
    by_cases h : (L D).Nonempty
    · obtain ⟨v, hv⟩ := h
      exact ⟨v, fun _ ↦ hv⟩
    · exact ⟨Classical.choice ‹Nonempty V›, fun hn ↦ (h hn).elim⟩
  choose r hr using hr
  let A (D : Finset V) := ((L D).erase (r D)).image (fun x ↦ (x, r D))
  have hcost : ∀ D ∈ F, a * (A D).card ≤ (D ∩ S).card := by
    intro D hd
    apply le_trans (Nat.mul_le_mul_left a (show (A D).card ≤ ((L D).erase (r D)).card
      from card_image_le))
    by_cases hl : (L D).Nonempty
    · have hp := (pack.good _ hd).2 (D ∩ S) inter_subset_left c
      have he : D \ (D ∩ S) = D \ S := sdiff_inter_self_left _ _
      rw [he] at hp
      have hbound : a * (L D).card ≤ (D ∩ S).card + a :=
        hp (fun _ hx _ hy ↦ hc _ (mem_sdiff.mpr
            ⟨pack.piece_subset hd (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩)
          _ (mem_sdiff.mpr ⟨pack.piece_subset hd (mem_sdiff.mp hy).1, (mem_sdiff.mp hy).2⟩))
      rw [← card_erase_add_one (hr _ hl), Nat.mul_add, Nat.mul_one] at hbound
      omega
    · simp [not_nonempty_iff_eq_empty.mp hl]
  have htotal : a * (F.biUnion A).card ≤ S.card := by
    have hdis : (↑F : Set (Finset V)).PairwiseDisjoint (fun D ↦ D ∩ S) :=
      fun _ hx _ hy hn ↦ (pack.apart hx hy hn).mono inter_subset_left inter_subset_left
    have hle : F.biUnion (fun D ↦ D ∩ S) ⊆ S := biUnion_subset.mpr fun _ _ ↦ inter_subset_right
    refine le_trans (Nat.mul_le_mul_left a card_biUnion_le) ?_
    rw [mul_sum]
    exact (sum_le_sum hcost).trans ((card_biUnion hdis).ge.trans (card_le_card hle))
  have hd : ∀ x, ∃ v, (x ∉ S → v = c x) ∧ (x ∈ S → ∀ D ∈ F, x ∈ D → v = r D) := by
    intro x
    by_cases hx : x ∈ S
    · by_cases hh : ∃ D ∈ F, x ∈ D
      · obtain ⟨D, hD, hxd⟩ := hh
        refine ⟨r D, fun h ↦ (h hx).elim, fun _ U hu hxu ↦ congrArg r ?_⟩
        by_contra hn
        exact disjoint_left.mp (pack.apart hD hu hn) hxd hxu
      · exact ⟨c x, fun _ ↦ rfl, fun _ U hu hxu ↦ (hh ⟨U, hu, hxu⟩).elim⟩
    · exact ⟨c x, fun _ ↦ rfl, fun h ↦ (hx h).elim⟩
  choose d hd using hd
  refine ⟨d, _, fun x ↦ (hd x).1, htotal, ?_⟩
  intro b hb D hD x hx y hy
  have hcolor : ∀ v ∈ D, b (d v) = b (r D) := by
    intro v hv
    by_cases hs : v ∈ S
    · rw [(hd v).2 hs _ hD hv]
    rw [(hd v).1 hs]
    by_cases he : c v = r D
    · rw [he]
    have hm : c v ∈ (L D).erase (r D) :=
      mem_erase.mpr ⟨he, mem_image_of_mem c (mem_sdiff.mpr ⟨hv, hs⟩)⟩
    exact hb (c v, r D) (mem_biUnion.mpr ⟨D, hD, mem_image_of_mem _ hm⟩)
  exact (hcolor _ hx).trans (hcolor _ hy).symm

def lostArcs (B S : Finset V) (f : V → V) := B.filter (fun x ↦ f x ∈ S)

noncomputable def lostRoutes (K : Finset (Route V)) (S : Finset V) :=
  K.filter (fun p ↦ ¬ Disjoint p.used S)

omit [DecidableEq V] in
lemma ConstantOnEdges.mono {c : V → V} (h : ConstantOnEdges G U c) (hs : P ⊆ U) :
    ConstantOnEdges G P c :=
  fun _ hx _ hy ↦ h _ (hs hx) _ (hs hy)

/-- Fill a deleted singleton with the label of its child, continuing
until a surviving vertex or a piece is reached. The only child arcs
requiring repair have a deleted target. -/
lemma count_index [Nonempty V] (pack : Packing G m a P F B) (C : Children G P B s)
    {i : Fin s} {b : V → V} {K : Finset (Route V)}
    (hpart : Contracts B P F b (C.child i)) (hk : Links G P b K)
    (hu : P ⊆ U) (hin : ∀ p ∈ K, p.used ⊆ U)
    {c : V → V} (hc : ConstantOnEdges G (U \ S) c) :
    ∃ n : ℕ, a * n ≤ S.card ∧ ((P \ S).image c).card ≤
      1 + n + (lostArcs B S (C.child i)).card + (lostRoutes K S).card := by
  have hp : P \ S ⊆ U \ S := fun _ h ↦
    mem_sdiff.mpr ⟨hu (mem_sdiff.mp h).1, (mem_sdiff.mp h).2⟩
  obtain ⟨d, E, hagree, hsize, hfix⟩ := pack.repair (hc.mono hp)
  let f := C.child i
  have hr : ∀ x ∈ B ∩ S, f x ∈ B ∩ S → C.rank (f x) < C.rank x :=
    fun x hx hy ↦ C.down i x (mem_inter.mp hx).1 (mem_inter.mp hy).1
  let t (x : V) := d (follow (B ∩ S) f C.rank hr x)
  have heq : ∀ x ∉ S, t x = c x := by
    intro x hx
    unfold t
    rw [(follow_law hr x).2 (fun h ↦ hx (mem_inter.mp h).2)]
    exact hagree x hx
  let D := (lostArcs B S f).image (fun x ↦ (t x, t (f x)))
  let H := (lostRoutes K S).image (fun p ↦ (t p.start, t p.stop))
  have hj : Joins ((P \ S).image c) (E ∪ D ∪ H) := by
    intro w hw x hx y hy
    obtain ⟨u, hu', rfl⟩ := mem_image.mp hx
    obtain ⟨v, hv', rfl⟩ := mem_image.mp hy
    obtain ⟨hup, hus⟩ := mem_sdiff.mp hu'
    obtain ⟨hvp, hvs⟩ := mem_sdiff.mp hv'
    rw [← heq _ hus, ← heq _ hvs]
    refine hk.joins (fun z ↦ w (t z)) (hpart _ ?_ ?_) ?_ u hup v hvp
    · intro Z hZ u₀ hu₀ v₀ hv₀
      change w (d (follow _ _ _ _ u₀)) = w (d (follow _ _ _ _ v₀))
      rw [(follow_law hr u₀).2 (fun h ↦ pack.piece_out hZ hu₀ (mem_inter.mp h).1),
        (follow_law hr v₀).2 (fun h ↦ pack.piece_out hZ hv₀ (mem_inter.mp h).1)]
      exact hfix w (fun e he ↦ hw e (mem_union_left _ (mem_union_left _ he))) Z hZ _ hu₀ _ hv₀
    · intro z hz
      change w (t z) = w (t (f z))
      by_cases hzs : z ∈ S
      · exact congrArg (w ∘ d) ((follow_law hr z).1 (mem_inter.mpr ⟨hz, hzs⟩))
      by_cases hfs : f z ∈ S
      · have hm : z ∈ lostArcs B S f := mem_filter.mpr ⟨hz, hfs⟩
        exact hw (t z, t (f z)) (mem_union_left _
          (mem_union_right _ (mem_image_of_mem _ hm)))
      rw [heq z hzs, heq _ hfs]
      obtain ⟨ha, hf⟩ := C.good i z hz
      exact congrArg w (hc z (mem_sdiff.mpr ⟨hu (pack.bare_subset hz), hzs⟩)
        (f z) (mem_sdiff.mpr ⟨hu hf, hfs⟩) ha)
    · intro p hpk
      by_cases hd : Disjoint p.used S
      · have hsub : p.used ⊆ U \ S := fun _ h ↦
          mem_sdiff.mpr ⟨hin p hpk h, disjoint_left.mp hd h⟩
        have h₁ : p.start ∈ p.used := mem_insert_self _ _
        have h₂ : p.stop ∈ p.used := mem_insert_of_mem (mem_insert_self _ _)
        rw [heq _ (disjoint_left.mp hd h₁), heq _ (disjoint_left.mp hd h₂)]
        exact congrArg w ((hk.valid p hpk).2.2 c (hc.mono hsub))
      · have hm : p ∈ lostRoutes K S := mem_filter.mpr ⟨hpk, hd⟩
        exact hw (t p.start, t p.stop) (mem_union_right _ (mem_image_of_mem _ hm))
  refine ⟨E.card, hsize, ?_⟩
  have h₁ := hj.bound
  have h₂ := card_union_le E D
  have h₃ := card_union_le (E ∪ D) H
  have h₄ : D.card ≤ (lostArcs B S (C.child i)).card := card_image_le
  have h₅ : H.card ≤ (lostRoutes K S).card := card_image_le
  omega

end Chvatal.ShortTrees
