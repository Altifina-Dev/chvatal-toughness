import Chvatal.Thinning.Weights

/-!
# Connected witnesses in a multigraph

Edges have their own indices, so parallel edges remain distinct. A minimal
violating vertex set admits a spanning set of fewer edges than vertices
from each possible root. Its incident-edge restriction determines both the
vertex set and the spanning edges uniquely once the root is fixed.
-/

namespace Chvatal.Thinning

open Finset

/-- An edge index has two endpoints. -/
structure Frame (E V : Type*) where
  left : E → V
  right : E → V

namespace Frame

variable {E V : Type*} [Fintype E] [DecidableEq V] (F : Frame E V)

def incident (v : V) : Finset E := univ.filter fun e => F.left e = v ∨ F.right e = v

def inside (X : Finset V) : Finset E := univ.filter fun e => F.left e ∈ X ∧ F.right e ∈ X

def touches (X : Finset V) : Finset E := univ.filter fun e => F.left e ∈ X ∨ F.right e ∈ X

@[simp] theorem mem_incident {v : V} {e : E} :
    e ∈ F.incident v ↔ F.left e = v ∨ F.right e = v := by simp [incident]

@[simp] theorem mem_inside {X : Finset V} {e : E} :
    e ∈ F.inside X ↔ F.left e ∈ X ∧ F.right e ∈ X := by simp [inside]

@[simp] theorem mem_touches {X : Finset V} {e : E} :
    e ∈ F.touches X ↔ F.left e ∈ X ∨ F.right e ∈ X := by simp [touches]

theorem inside_subset_touches (X : Finset V) : F.inside X ⊆ F.touches X :=
  fun _ h => F.mem_touches.mpr (Or.inl (F.mem_inside.mp h).1)

theorem inside_mono {X Y : Finset V} (h : X ⊆ Y) : F.inside X ⊆ F.inside Y :=
  fun _ he => F.mem_inside.mpr (And.imp (fun x => h x) (fun x => h x) (F.mem_inside.mp he))

/-- The selected edges stay inside X. Closing the root under these edges
reaches all of X. The size bound is the only tree property used later. -/
structure Spans (r : V) (X : Finset V) (T : Finset E) : Prop where
  root : r ∈ X
  internal : T ⊆ F.inside X
  small : T.card < X.card
  reach : ∀ Y : Finset V, r ∈ Y →
    (∀ e ∈ T, e ∈ F.touches Y → e ∈ F.inside Y) → X ⊆ Y

variable [DecidableEq E]

/-- Under a common edge selection the full component of the root is unique. -/
theorem unique_block {r : V} {X Y : Finset V} {T U W : Finset E}
    (ht : F.Spans r X T) (hu : F.Spans r Y U)
    (hx : W ∈ block (F.touches X) T) (hy : W ∈ block (F.touches Y) U) :
    X = Y ∧ T = U := by
  rw [mem_block] at hx hy
  have sub {X Y : Finset V} {T U : Finset E} (ht : F.Spans r X T) (hu : F.Spans r Y U)
      (hx : W ∩ F.touches X = T) (hy : W ∩ F.touches Y = U) : X ⊆ Y := by
    refine ht.reach Y hu.root ?_
    intro e he hm
    have hw : e ∈ W := (mem_inter.mp (hx.symm ▸ he)).1
    exact hu.internal (hy ▸ mem_inter.mpr ⟨hw, hm⟩)
  have he := Subset.antisymm (sub ht hu hx hy) (sub hu ht hy hx)
  subst Y
  exact ⟨rfl, hx.symm.trans hy⟩

private theorem extend {r : V} {Y : Finset V} {T : Finset E}
    (ht : F.Spans r Y T) {e : E} (he : e ∈ F.touches Y) (hn : e ∉ F.inside Y) :
    F.Spans r (insert (F.left e) (insert (F.right e) Y)) (insert e T) := by
  let Z := insert (F.left e) (insert (F.right e) Y)
  have hy : Y ⊆ Z := (subset_insert _ _).trans (subset_insert _ _)
  have hi : e ∈ F.inside Z := by simp [Z]
  have hlt : Y ⊂ Z := ⟨hy, fun h => hn (F.inside_mono h hi)⟩
  refine ⟨hy ht.root, insert_subset hi (ht.internal.trans (F.inside_mono hy)), ?_, ?_⟩
  · have := card_lt_card hlt
    change (insert e T).card < Z.card
    exact (card_insert_le _ _).trans_lt ((Nat.succ_le_of_lt ht.small).trans_lt this)
  · intro W hw hclosed
    have hs := ht.reach W hw (fun i h => hclosed i (mem_insert_of_mem h))
    have htouch : e ∈ F.touches W :=
      F.mem_touches.mpr ((F.mem_touches.mp he).imp (fun h => hs h) (fun h => hs h))
    have hc := F.mem_inside.mp (hclosed e (mem_insert_self _ _) htouch)
    exact insert_subset hc.1 (insert_subset hc.2 hs)

/-- Grow a spanning edge set by repeatedly leaving a reached subset.
The hypothesis is the absence of a nontrivial closed subset of X. -/
theorem exists_spans {X : Finset V} {W : Finset E} (hi : W ⊆ F.inside X)
    (hc : ∀ Y ⊂ X, Y.Nonempty → ∃ e ∈ W, e ∈ F.touches Y ∧ e ∉ F.inside Y)
    (r : V) (hr : r ∈ X) :
    ∃ T ⊆ W, F.Spans r X T := by
  classical
  let P (Y : Finset V) := ∃ T ⊆ W, F.Spans r Y T
  have hstart : P {r} := by
    refine ⟨∅, empty_subset _, mem_singleton_self _, empty_subset _, by simp, ?_⟩
    exact fun Y h _ => singleton_subset_iff.mpr h
  have hne : (X.powerset.filter P).Nonempty :=
    ⟨{r}, mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hr), hstart⟩⟩
  obtain ⟨Y, hY, hmax⟩ := exists_max_image _ card hne
  obtain ⟨hy, T, ht, hspan⟩ := mem_filter.mp hY
  have hsub := mem_powerset.mp hy
  by_cases he : Y = X
  · exact ⟨T, ht, he ▸ hspan⟩
  obtain ⟨e, he', hy', hn⟩ := hc Y ⟨hsub, fun h => he (Subset.antisymm hsub h)⟩ ⟨r, hspan.root⟩
  let Z := insert (F.left e) (insert (F.right e) Y)
  have hZ : Z ⊆ X := by
    have hx := F.mem_inside.mp (hi he')
    exact insert_subset hx.1 (insert_subset hx.2 hsub)
  have hp : P Z := ⟨insert e T, insert_subset he' ht, F.extend hspan hy' hn⟩
  have hm := hmax Z (mem_filter.mpr ⟨mem_powerset.mpr hZ, hp⟩)
  have hlt : Y ⊂ Z := ⟨(subset_insert _ _).trans (subset_insert _ _),
    fun h => hn (F.inside_mono h (by simp [Z]))⟩
  exact (not_lt_of_ge hm (card_lt_card hlt)).elim

/-- The dense specifications to be excluded. They contain more than twice
as many edges as vertices and admit a small spanning witness. -/
def Dense (M : ℕ) (W : Finset E) : Prop :=
  ∃ X : Finset V, X.card ≤ M ∧ X.Nonempty ∧ W ⊆ F.inside X ∧
    2 * X.card < W.card ∧ ∀ r ∈ X, ∃ T ⊆ W, F.Spans r X T

/-- A smallest violating vertex set has a crossing edge for every cut.
Keep precisely the selected edges internal to this set. -/
theorem extract_dense (U : Finset E) {M : ℕ} (X : Finset V) (hm : X.card ≤ M)
    (hbad : 2 * X.card < (U ∩ F.inside X).card) :
    ∃ W ⊆ U, F.Dense M W := by
  let P (Y : Finset V) := 2 * Y.card < (U ∩ F.inside Y).card
  have hne : (X.powerset.filter P).Nonempty :=
    ⟨X, mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), hbad⟩⟩
  obtain ⟨Y, hY, hmin⟩ := exists_min_image _ card hne
  obtain ⟨hy, hbad'⟩ := mem_filter.mp hY
  have hsub := mem_powerset.mp hy
  let W := U ∩ F.inside Y
  change 2 * Y.card < W.card at hbad'
  have hn : Y.Nonempty := by
    obtain ⟨e, he⟩ := card_pos.mp ((Nat.zero_le _).trans_lt hbad')
    exact ⟨F.left e, (F.mem_inside.mp (mem_inter.mp he).2).1⟩
  have hsmall (Z : Finset V) (hz : Z ⊂ Y) :
      (U ∩ F.inside Z).card ≤ 2 * Z.card := by
    by_contra! h
    exact (not_lt_of_ge (hmin Z
      (mem_filter.mpr ⟨mem_powerset.mpr (hz.1.trans hsub), h⟩))) (card_lt_card hz)
  refine ⟨W, inter_subset_left, Y, (card_le_card hsub).trans hm, hn,
    inter_subset_right, hbad', F.exists_spans inter_subset_right ?_⟩
  intro Z hz hz'
  by_contra! hc
  have hs : W ⊆ (U ∩ F.inside Z) ∪ (U ∩ F.inside (Y \ Z)) := by
    intro e he
    have hu := (mem_inter.mp he).1
    by_cases h : e ∈ F.touches Z
    · exact mem_union_left _ (mem_inter.mpr ⟨hu, hc e he h⟩)
    · have hxy := F.mem_inside.mp (mem_inter.mp he).2
      rw [mem_touches, not_or] at h
      exact mem_union_right _ (mem_inter.mpr ⟨hu, F.mem_inside.mpr
        ⟨mem_sdiff.mpr ⟨hxy.1, h.1⟩, mem_sdiff.mpr ⟨hxy.2, h.2⟩⟩⟩)
  have hdiff : Y \ Z ⊂ Y := by
    obtain ⟨v, hv⟩ := hz'
    exact ⟨sdiff_subset, fun h => (mem_sdiff.mp (h (hz.1 hv))).2 hv⟩
  have hu := (card_le_card hs).trans (card_union_le _ _)
  have h₁ := hsmall Z hz
  have h₂ := hsmall (Y \ Z) hdiff
  have h₃ := card_sdiff_add_card_eq_card hz.1
  omega

end Frame

end Chvatal.Thinning
