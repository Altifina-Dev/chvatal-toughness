import Chvatal.Conflict

/-!
# Changing a spanning choice away from marked vertices

The marked vertices freeze their incident edges. The remaining edges may be
changed within each unmarked component, keeping exactly the same connectivity
and respecting a fixed capacity at each vertex. Choices on different
components can be made independently. This file proves the independence
needed to obtain slack at both ends of a proposed new edge in Lemma 2.4.
-/

namespace Chvatal.Conflict.Multigraph

open Finset
open scoped Classical

variable {V E : Type*} (L : Multigraph V E)

/-- Incidence counts edge labels. -/
def Touch (v : V) (e : E) : Prop := L.src e = v ∨ L.dst e = v

noncomputable def deg (A : Finset E) (v : V) : ℕ := (A.filter (L.Touch v)).card

/-- Neither endpoint of this edge is marked. -/
def Off (S : Finset V) (e : E) : Prop := L.src e ∉ S ∧ L.dst e ∉ S

/-- The subgraph after deleting every edge incident to a mark.
Marked vertices are retained as isolates. -/
noncomputable def away (A : Finset E) (S : Finset V) : Finset E :=
  A.filter (L.Off S)

/-- Equality of the connectivity relations, including isolated vertices. -/
def EquivConn (A B : Finset E) : Prop := ∀ x y, L.Linked A x y ↔ L.Linked B x y

/-- An admissible replacement for the reference edge set T at a set S of marks. -/
structure Choice (d : V → ℕ) (T : Finset E) (S : Finset V) (A : Finset E) : Prop where
  bound : ∀ x, L.deg A x ≤ d x
  fixed : ∀ e, ¬ L.Off S e → (e ∈ A ↔ e ∈ T)
  conn : L.EquivConn (L.away A S) (L.away T S)

variable {L} {d : V → ℕ} {S R : Finset V} {T A B : Finset E} {x y : V} {e : E}

@[simp] lemma mem_away : e ∈ L.away A S ↔ e ∈ A ∧ L.Off S e := mem_filter

lemma away_subset : L.away A S ⊆ A := filter_subset _ _

lemma deg_mono (L : Multigraph V E) (hab : A ⊆ B) (x : V) :
    L.deg A x ≤ L.deg B x :=
  card_le_card (filter_subset_filter _ hab)

lemma deg_congr (h : ∀ e, L.Touch x e → (e ∈ A ↔ e ∈ B)) :
    L.deg A x = L.deg B x := by
  unfold deg
  congr 1
  ext e
  simp only [mem_filter]
  exact ⟨fun ⟨ha, he⟩ ↦ ⟨(h e he).mp ha, he⟩,
    fun ⟨hb, he⟩ ↦ ⟨(h e he).mpr hb, he⟩⟩

lemma Touch.not_off (ht : L.Touch x e) (hx : x ∈ S) : ¬ L.Off S e := by
  intro h
  rcases ht with h' | h'
  · exact h.1 (h' ▸ hx)
  · exact h.2 (h' ▸ hx)

lemma Off.mono (he : L.Off S e) (h : R ⊆ S) : L.Off R e :=
  ⟨fun hm ↦ he.1 (h hm), fun hm ↦ he.2 (h hm)⟩

lemma away_mono (h : R ⊆ S) : L.away A S ⊆ L.away A R := by
  intro e he
  obtain ⟨ha, h'⟩ := mem_away.mp he
  exact mem_away.mpr ⟨ha, h'.mono h⟩

lemma Choice.self (h : ∀ x, L.deg T x ≤ d x) : L.Choice d T S T :=
  ⟨h, fun _ _ ↦ Iff.rfl, fun _ _ ↦ Iff.rfl⟩

lemma Choice.relax (ha : L.Choice d T S A) (h : R ⊆ S) : L.Choice d T R A := by
  refine ⟨ha.bound, fun e he ↦ ha.fixed e (fun h' ↦ he (h'.mono h)), ?_⟩
  intro u v
  constructor
  · intro hxy
    apply hxy.lift
    intro e he
    obtain ⟨h₁, h₂⟩ := mem_away.mp he
    by_cases hz : L.Off S e
    · exact ((ha.conn _ _).mp (.edge (mem_away.mpr ⟨h₁, hz⟩))).mono (away_mono h)
    · exact .edge (mem_away.mpr ⟨(ha.fixed _ hz).mp h₁, h₂⟩)
  · intro hxy
    apply hxy.lift
    intro e he
    obtain ⟨h₁, h₂⟩ := mem_away.mp he
    by_cases hz : L.Off S e
    · exact ((ha.conn _ _).mpr (.edge (mem_away.mpr ⟨h₁, hz⟩))).mono (away_mono h)
    · exact .edge (mem_away.mpr ⟨(ha.fixed _ hz).mpr h₁, h₂⟩)

@[simp] lemma away_empty (L : Multigraph V E) (A : Finset E) : L.away A ∅ = A :=
  filter_eq_self.mpr (by simp [Off])

lemma Choice.all_conn (ha : L.Choice d T S A) : L.EquivConn A T := by
  have hh := (ha.relax (empty_subset _)).conn
  simpa only [away_empty] using hh

/-- A walk uses only edges of the component of its starting point. -/
lemma Linked.restrict (h : L.Linked A x y)
    (hs : ∀ e ∈ A, L.Linked A x (L.src e) → e ∈ B) : L.Linked B x y := by
  suffices hh : ∀ u v, L.Linked A u v → L.Linked A x u → L.Linked B u v from
    hh _ _ h (.refl _)
  intro u v huv
  induction huv with
  | refl => exact fun _ ↦ .refl _
  | edge he => exact fun hu ↦ .edge (hs _ he hu)
  | symm h ih => exact fun hu ↦ (ih (hu.trans h.symm)).symm
  | trans h _ ih ih' => exact fun hu ↦ (ih hu).trans (ih' (hu.trans h))

/-- Splice the first choice on the component of x with the second
choice everywhere else. In particular we may realize any two available
degrees at vertices of distinct components. -/
lemma Choice.splice [Fintype E] (ha : L.Choice d T S A) (hb : L.Choice d T S B)
    (hxy : ¬ L.Linked (L.away T S) x y) :
    ∃ D, L.Choice d T S D ∧ L.deg D x = L.deg A x ∧ L.deg D y = L.deg B y := by
  let P (v : V) := L.Linked (L.away T S) x v
  let F (v : V) := if P v then A else B
  have hc : ∀ v, L.Choice d T S (F v) := by
    intro v
    unfold F
    split
    · exact ha
    · exact hb
  have hF : ∀ u v, L.Linked (L.away T S) u v → F u = F v := by
    intro u v h
    have hh : P u ↔ P v := ⟨fun hu ↦ hu.trans h, fun hv ↦ hv.trans h.symm⟩
    simp only [F, hh]
  let D := univ.filter (fun e ↦ e ∈ F (L.src e))
  have hm : ∀ e, e ∈ D ↔ e ∈ F (L.src e) := by simp [D]
  have hlocal : ∀ v, L.deg D v = L.deg (F v) v := by
    intro v
    apply deg_congr
    intro e he
    rw [hm]
    by_cases hoff : L.Off S e
    · have hEq : ∀ z, e ∈ F z → F (L.src e) = F v := by
        intro z hz
        rcases he with he | he
        · rw [he]
        · rw [← he]
          exact hF _ _ (((hc z).conn _ _).mp (.edge (mem_away.mpr ⟨hz, hoff⟩)))
      exact ⟨fun h ↦ (hEq _ h) ▸ h, fun h ↦ (hEq _ h).symm ▸ h⟩
    · exact ((hc _).fixed _ hoff).trans ((hc _).fixed _ hoff).symm
  have hconn : L.EquivConn (L.away D S) (L.away T S) := by
    intro u v
    constructor
    · intro huv
      apply huv.lift
      intro e he
      obtain ⟨hed, hoff⟩ := mem_away.mp he
      exact ((hc _).conn _ _).mp (.edge (mem_away.mpr ⟨(hm e).mp hed, hoff⟩))
    · intro huv
      apply (((hc u).conn _ _).mpr huv).restrict
      intro e he hs
      have hh := hF _ _ (((hc u).conn _ _).mp hs)
      obtain ⟨he', hoff⟩ := mem_away.mp he
      exact mem_away.mpr ⟨(hm e).mpr (hh ▸ he'), hoff⟩
  have hD : L.Choice d T S D :=
    ⟨fun v ↦ (hlocal v).le.trans ((hc v).bound v),
     fun e he ↦ (hm e).trans ((hc _).fixed e he), hconn⟩
  have hx : P x := .refl _
  have hy : ¬ P y := hxy
  exact ⟨D, hD, by simpa [F, hx] using hlocal x, by simpa [F, hy] using hlocal y⟩

lemma Choice.trans (ha : L.Choice d T S A) (hb : L.Choice d A S B) :
    L.Choice d T S B :=
  ⟨hb.bound, fun e he ↦ (hb.fixed e he).trans (ha.fixed e he),
    fun u v ↦ (hb.conn u v).trans (ha.conn u v)⟩

lemma Choice.degree_eq (ha : L.Choice d T S A) (hx : x ∈ S) :
    L.deg A x = L.deg T x :=
  deg_congr (fun e he ↦ ha.fixed e (he.not_off hx))

end Chvatal.Conflict.Multigraph
