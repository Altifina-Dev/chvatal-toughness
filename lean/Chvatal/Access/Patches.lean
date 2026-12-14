import Chvatal.Access.Patch

/-!
# Using the patch choices in the host graph

The level of a patch is determined by any of its vertices. Its graph can
omit host edges. The degree and size hypotheses apply to that patch graph.
-/

namespace Chvatal.Access

open SimpleGraph MakeSwitch
open scoped Classical

variable {V J : Type*} {G : SimpleGraph V} {S : Set V} {H : ℕ → ℕ}
    {d f : ℕ}

/-- The vertex set S is the first reserve. The degree lower bound
counts only the neighbors belonging to it. -/
structure Patches (G : SimpleGraph V) (S : Set V) (rank : V → ℕ)
    (J : Type*) (d f : ℕ) (H : ℕ → ℕ) where
  vertices : J → Set V
  graph : ∀ j, SimpleGraph (vertices j)
  edges : ∀ j (x y : vertices j), (graph j).Adj x y → G.Adj x.val y.val
  separate : Pairwise fun i j ↦ Disjoint (vertices i) (vertices j)
  level : ∀ j, ∀ x ∈ vertices j, ∀ y ∈ vertices j, rank x = rank y
  order : ∀ j, ∀ x ∈ vertices j, (vertices j).ncard ≤ H (rank x)
  lower : ∀ j (x : vertices j),
    f ≤ d * ((graph j).neighborSet x ∩ {y | y.val ∈ S}).ncard
  upper : ∀ j (x : vertices j), ((graph j).neighborSet x).ncard ≤ f

variable {rank : V → ℕ} {A : Set V}

structure Starts (G : SimpleGraph V) (S : Set V) (rank : V → ℕ)
    (A : Set V) (d : ℕ) (H : ℕ → ℕ) where
  choice : ∀ x : A, PatchChoice G S (sizeBound d (H (rank x))) x.val
  level : ∀ x, ∀ z ∈ (choice x).support, rank z = rank x
  cap : ∀ z, {x | z ∈ (choice x).support}.ncard ≤ loadBound d (H (rank z))

namespace Patches

variable (P : Patches G S rank J d f H)

def starts : Set V := {x | x ∉ S ∧ ∃ j, x ∈ P.vertices j}

def reserve (j : J) : Set (P.vertices j) := {y | y.val ∈ S}

noncomputable def index (x : P.starts) : J := Classical.choose x.property.2

lemma index_mem (x : P.starts) : x.val ∈ P.vertices (P.index x) :=
  Classical.choose_spec x.property.2

noncomputable def request (x : P.starts) : ↥((P.reserve (P.index x))ᶜ) :=
  ⟨⟨x.val, P.index_mem x⟩, x.property.1⟩

def hom (j : J) : P.graph j →g G := ⟨Subtype.val, fun {x y} h ↦ P.edges j x y h⟩

lemma hom_injective (j : J) : Function.Injective (P.hom j) := Subtype.val_injective

variable [Fintype V]

/-- The selected options for the patch graph itself. -/
abbrev Local (j : J) :=
  ∀ x, Request (P.graph j) (P.reserve j) (sizeBound d (Fintype.card (P.vertices j))) x

noncomputable def transfer (T : ∀ j, P.Local j) (x : P.starts) :
    PatchChoice G S (sizeBound d (H (rank x))) x.val := by
  let j := P.index x
  let c := T j (P.request x)
  let Y := c.item.map (P.hom j) (P.hom_injective j)
  have he : Y.vertices \ {x.val} ⊆ P.hom j '' c.support := by
    unfold Y
    rw [AccessedSwitch.map_vertices]
    rintro z ⟨⟨u, hu, rfl⟩, hn⟩
    exact ⟨u, ⟨hu, fun h ↦ hn (congrArg (P.hom j) h)⟩, rfl⟩
  refine ⟨Y, ?_, ?_, ?_⟩
  · rintro z ⟨u, hu, rfl⟩
    exact c.inside hu
  · intro z hz
    obtain ⟨u, hu, rfl⟩ := he hz
    exact c.subset hu
  · have hb : Fintype.card (P.vertices j) ≤ H (rank x) := by
      rw [Set.fintypeCard_eq_ncard]
      exact P.order j _ (P.index_mem x)
    exact (Set.ncard_le_ncard he).trans ((Set.ncard_image_le (Set.toFinite _)).trans
      (c.small.trans (size_mono d hb)))

lemma transfer_mem (T : ∀ j, P.Local j) (x : P.starts) {z : V}
    (hz : z ∈ (P.transfer T x).support) :
    ∃ u ∈ (T (P.index x) (P.request x)).support, u.val = z := by
  have he : z ∈ ((T (P.index x) (P.request x)).item.map (P.hom (P.index x))
      (P.hom_injective _)).vertices := hz.1
  rw [AccessedSwitch.map_vertices] at he
  obtain ⟨u, hu, rfl⟩ := he
  exact ⟨u, ⟨hu, fun h ↦ hz.2 (congrArg (P.hom _) h)⟩, rfl⟩

theorem prepare (hd : 0 < d) (ht : threshold (4 * d) ≤ f) :
    Nonempty (Starts G S rank P.starts d H) := by
  choose T hT using fun j ↦ patch hd ht (P.lower j) (P.upper j)
  refine ⟨⟨P.transfer T, ?_, ?_⟩⟩
  · intro x z hz
    obtain ⟨u, _, rfl⟩ := P.transfer_mem T x hz
    exact P.level _ _ u.property _ (P.index_mem x)
  intro z
  let U := {x | z ∈ (P.transfer T x).support}
  change U.ncard ≤ loadBound d (H (rank z))
  rcases U.eq_empty_or_nonempty with h | ⟨a, ha⟩
  · rw [h, Set.ncard_empty]; exact Nat.zero_le _
  obtain ⟨w, _, hw⟩ := P.transfer_mem T a ha
  let j := P.index a
  have hz : z ∈ P.vertices j := hw ▸ w.property
  have hb : Fintype.card (P.vertices j) ≤ H (rank z) := by
    rw [Set.fintypeCard_eq_ncard]
    exact P.order _ _ hz
  let L := {y | w ∈ (T j y).support}
  have hs : Subtype.val '' U ⊆ (fun y : ↥((P.reserve j)ᶜ) ↦ y.val.val) '' L := by
    rintro v ⟨x, hx, rfl⟩
    obtain ⟨u, hu, he⟩ := P.transfer_mem T x hx
    have hij : P.index x = j := by
      by_contra hn
      exact Set.disjoint_left.mp (P.separate hn) (he ▸ u.property) hz
    change ∃ y : ↥((P.reserve j)ᶜ), w ∈ (T j y).support ∧ y.val.val = x.val
    subst z
    have aux (i) (y : ↥((P.reserve i)ᶜ)) (v : P.vertices i) (h : v ∈ (T i y).support)
        (eq : v.val = w.val) (eq' : i = j) :
        ∃ y' : ↥((P.reserve j)ᶜ), w ∈ (T j y').support ∧ y'.val.val = y.val.val := by
      subst i
      exact ⟨y, Subtype.ext eq ▸ h, rfl⟩
    exact aux _ _ _ hu he hij
  rw [← Set.ncard_image_of_injective U Subtype.val_injective]
  exact (Set.ncard_le_ncard hs).trans ((Set.ncard_image_le (Set.toFinite _)).trans
    ((hT j w).trans (load_mono d hb)))

end Patches

end Chvatal.Access
