import Chvatal.Access.Parents
import Chvatal.Access.Patches

/-!
# An offer at each leaf

A route follows strictly decreasing parent edges until a patch is
reached. Its part outside the first reserve has at most one vertex per
level. A reverse search from a vertex and from the patch starts using it
bounds the number of offers through that vertex.
-/

namespace Chvatal.Access

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {rank : V → ℕ} {S T A : Set V}
    {d l : ℕ} {H : ℕ → ℕ} {x y : V}

def Starts.targets (F : Starts G S rank A d H) (z : V) :=
  insert z (Subtype.val '' {x | z ∈ (F.choice x).support})

lemma Starts.targets_bound [Finite V] (F : Starts G S rank A d H) (z : V) :
    (F.targets z).ncard ≤ loadBound d (H (rank z)) + 1 := by
  refine (Set.ncard_insert_le _ _).trans (Nat.succ_le_succ ?_)
  exact (Set.ncard_image_le (Set.toFinite _)).trans (F.cap z)

def low (rank : V → ℕ) (i : ℕ) : Set V := {z | rank z ≤ i}

structure Route (F : Starts G S rank A d H) (P : Parents G rank l S T A d) (x : V) where
  item : AccessedSwitch G x
  inside : item.switch.vertices ⊆ S
  rest : item.vertices \ {x} ⊆ S ∪ T
  below : item.vertices ⊆ low rank (rank x)
  thin : Set.InjOn rank (item.vertices \ S)
  small : ∀ i, (item.vertices ∩ S ∩ low rank i).ncard ≤ sizeBound d (H i)
  trace : ∀ z ∈ item.vertices, x ∈ P.back (rank x) (F.targets z)

namespace Route

variable {F : Starts G S rank A d H} {P : Parents G rank l S T A d}

lemma at_patch [Finite V] (F : Starts G S rank A d H) (P : Parents G rank l S T A d)
    (mono : Monotone H) (hx : x ∉ S) (ha : x ∈ A) :
    Nonempty (Route F P x) := by
  let a : A := ⟨x, ha⟩
  let c := F.choice a
  have uniq (z) (hz : z ∈ c.item.vertices \ S) : z = x := by
    by_contra hn
    exact hz.2 (c.subset ⟨hz.1, hn⟩)
  refine ⟨⟨c.item, c.inside, (fun _ hz ↦ .inl (c.subset hz)), ?_, ?_, ?_, ?_⟩⟩
  · intro z hz
    by_cases h : z = x
    · exact h.symm ▸ (show x ∈ low rank (rank x) from Nat.le_refl (rank x))
    exact (F.level a z ⟨hz, h⟩).le
  · exact fun z hz w hw _ ↦ (uniq z hz).trans (uniq w hw).symm
  · intro i
    have hs : c.item.vertices ∩ S ∩ low rank i ⊆ c.support :=
      fun z hz ↦ ⟨hz.1.1, fun h ↦ hx ((show z = x from h) ▸ hz.1.2)⟩
    rcases (c.item.vertices ∩ S ∩ low rank i).eq_empty_or_nonempty with h | ⟨z, hz⟩
    · change (c.item.vertices ∩ S ∩ low rank i).ncard ≤ _
      rw [h, Set.ncard_empty]; exact Nat.zero_le _
    have hl : rank a ≤ i := (F.level a z (hs hz)).symm.le.trans hz.2
    exact (Set.ncard_le_ncard hs).trans (c.small.trans (size_mono d (mono hl)))
  · intro z hz
    apply P.start
    by_cases he : z = x
    · exact .inl he.symm
    exact .inr ⟨a, ⟨hz, he⟩, rfl⟩

lemma extend [Finite V] (U : Route F P y)
    (hx : x ∉ S) (hy : y ∈ T) (lt : rank y < rank x)
    (child : P.edge x y) (e : G.Adj x y) :
    Nonempty (Route F P x) := by
  have fresh : x ∉ U.item.vertices := fun h ↦ lt.not_ge (U.below h)
  have hd (z) (hz : z ∈ e.toWalk.support) (ht : z ∈ U.item.vertices) : z = y := by
    rw [Adj.support_toWalk, List.mem_cons, List.mem_singleton] at hz
    exact hz.resolve_left (fun h ↦ fresh (h ▸ ht))
  let C := U.item.prepend e.toWalk e.isPath_toWalk hd
  have he : C.vertices = insert x U.item.vertices := by
    unfold C
    rw [AccessedSwitch.prepend_vertices]
    ext z
    rw [Set.mem_union, Set.mem_ofPred_eq, Adj.support_toWalk, List.mem_cons,
      List.mem_singleton, Set.mem_insert_iff]
    constructor
    · rintro ((h | h) | h)
      · exact .inl h
      · exact .inr (h.symm ▸ U.item.start_mem)
      · exact .inr h
    · exact fun h ↦ h.imp_left Or.inl
  refine ⟨⟨C, U.inside, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [he]
    rintro z ⟨hz, hn⟩
    by_cases h : z = y
    · exact .inr (h.symm ▸ hy)
    exact U.rest ⟨(Set.mem_insert_iff.mp hz).resolve_left hn, h⟩
  · rw [he]
    rintro z (rfl | hz)
    · exact Nat.le_refl (rank z)
    · exact le_trans (U.below hz) lt.le
  · rw [he]
    rintro z ⟨rfl | hz, hn⟩ w ⟨rfl | hw, hm⟩ eq
    · rfl
    · exact (lt.not_ge (eq.symm ▸ U.below hw)).elim
    · exact (lt.not_ge (eq ▸ U.below hz)).elim
    · exact U.thin ⟨hz, hn⟩ ⟨hw, hm⟩ eq
  · intro i
    rw [he]
    refine le_trans (Set.ncard_le_ncard ?_) (U.small i)
    rintro z ⟨⟨hz, hs⟩, hl⟩
    exact ⟨⟨(Set.mem_insert_iff.mp hz).resolve_left (fun h ↦ hx (h ▸ hs)), hs⟩, hl⟩
  · rw [he]
    rintro z (rfl | hz)
    · exact P.start (Set.mem_insert _ _)
    · exact P.advance child lt (U.trace z hz)

theorem exists_route [Finite V] (F : Starts G S rank A d H) (P : Parents G rank l S T A d)
    (mono : Monotone H) (st : Disjoint S T)
    (x : V) (hx : x ∉ S) (hl : rank x < l) : Nonempty (Route F P x) := by
  by_cases ha : x ∈ A
  · exact at_patch F P mono hx ha
  obtain ⟨y, hp, e, hy, lt⟩ := P.step x ⟨hl, hx, ha⟩
  obtain ⟨U⟩ := exists_route F P mono st y (Set.disjoint_right.mp st hy) (lt.trans hl)
  exact U.extend hx hy lt hp e
termination_by rank x

def support (U : Route F P x) := U.item.vertices \ {x}

lemma support_low [Finite V] (U : Route F P x) (i : ℕ) :
    (U.support ∩ low rank i).ncard ≤ i + 1 + sizeBound d (H i) := by
  let Y := (U.item.vertices \ S) ∩ low rank i
  have he : Y.ncard ≤ i + 1 := by
    have hi : Set.InjOn rank Y := U.thin.mono Set.inter_subset_left
    have hs : rank '' Y ⊆ (↑(Finset.range (i+1)) : Set ℕ) := by
      rintro j ⟨z, hz, rfl⟩
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le hz.2)
    rw [← hi.ncard_image]
    exact (Set.ncard_le_ncard hs).trans_eq (by rw [Set.ncard_coe_finset, Finset.card_range])
  have hs : U.support ∩ low rank i ⊆ Y ∪ U.item.vertices ∩ S ∩ low rank i := by
    rintro z ⟨hz, hl⟩
    by_cases h : z ∈ S
    · exact .inr ⟨⟨hz.1, h⟩, hl⟩
    · exact .inl ⟨⟨hz.1, h⟩, hl⟩
  exact (Set.ncard_le_ncard hs).trans ((Set.ncard_union_le _ _).trans
    (Nat.add_le_add he (U.small i)))

end Route

end Chvatal.Access
