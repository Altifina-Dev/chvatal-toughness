import Chvatal.Switches

/-!
# Joining pairs of vertices on an even cycle

Keep the access terminal a fixed and move in both directions around the
cycle. Join the two current neighbors of a in the reduced alternating cycle.
After each join we have two paths from a to the new pair of neighbors.
Their vertex sets agree except for their last vertices. The two paths are
used in different states. The vertex opposite a completes both states.
-/

namespace Chvatal

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {a d v : V}

/-- An access ends at the distinguished terminal a and may have length zero. -/
structure AccessedSwitch (G : SimpleGraph V) (v : V) where
  switch : CycleSwitch G
  access : G.Walk v switch.a
  simple : access.IsPath
  meets : ∀ x, x ∈ access.support → x ∈ switch.vertices → x = switch.a

def AccessedSwitch.vertices (S : AccessedSwitch G v) : Set V :=
  S.switch.vertices ∪ {x | x ∈ S.access.support}

namespace MakeSwitch

lemma ncard_support_le {u v : V} (p : G.Walk u v) :
    {x | x ∈ p.support}.ncard ≤ p.length + 1 := by
  classical
  have he : {x | x ∈ p.support} = (p.support.toFinset : Set V) := by ext; simp
  rw [he, Set.ncard_coe_finset, ← p.length_support]
  exact p.support.toFinset_card_le

lemma append_path {u v w : V} {p : G.Walk u v} {q : G.Walk v w}
    (hp : p.IsPath) (hq : q.IsPath) (h : ∀ x, x ∈ p.support → x ∈ q.support → x = v) :
    (p.append q).IsPath := by
  have hn : (v :: q.support.tail).Nodup := by rw [q.cons_tail_support]; exact hq.support_nodup
  obtain ⟨hv, ht⟩ := List.nodup_cons.mp hn
  rw [Walk.isPath_def, Walk.support_append, List.nodup_append']
  refine ⟨hp.support_nodup, ht, List.disjoint_left.mpr fun x hx hx' ↦ ?_⟩
  exact hv (h x hx (List.mem_of_mem_tail hx') ▸ hx')

/-- Starting at a, either b is reachable by a simple path using exactly U
together with that b. -/
def Front (G : SimpleGraph V) (a : V) (b : Bool → V) (U : Set V) : Prop :=
  ∀ t, ∃ p : G.Walk a (b t), p.IsPath ∧ ∀ x, x ∈ p.support ↔ x ∈ U ∨ x = b t

namespace Front

variable {b c : Bool → V} {U : Set V}

lemma start (e : ∀ t, G.Adj a (b t)) : Front G a b {a} := by
  intro t
  exact ⟨(e t).toWalk, (e t).isPath_toWalk, fun x ↦ by simp⟩

/-- Cross the joining path in opposite directions and take one new cycle
edge at each end. The whole joining path enters the common set. -/
lemma advance (h : Front G a b U) (p : G.Walk (b false) (b true)) (hp : p.IsPath)
    (hu : ∀ x ∈ p.support, x ∉ U) (e : ∀ t, G.Adj (b t) (c t))
    (fresh : ∀ t, c t ∉ U ∧ c t ∉ p.support) :
    Front G a c (U ∪ {x | x ∈ p.support}) := by
  intro t
  obtain ⟨r, hr, hvr⟩ := h (!t)
  have orient : ∃ q : G.Walk (b (!t)) (b t),
      q.IsPath ∧ ∀ x, x ∈ q.support ↔ x ∈ p.support := by
    cases t
    · exact ⟨p.reverse, hp.reverse, fun _ ↦ by simp⟩
    · exact ⟨p, hp, fun _ ↦ Iff.rfl⟩
  obtain ⟨q, hq, hvq⟩ := orient
  have hrq := append_path hr hq fun x hx hy ↦
    ((hvr x).mp hx).resolve_left (hu x ((hvq x).mp hy))
  have hs (x) : x ∈ (r.append q).support ↔ x ∈ U ∨ x ∈ p.support := by
    rw [Walk.mem_support_append_iff, hvr, hvq]
    have hb := (hvq _).mp q.start_mem_support
    constructor
    · rintro ((hx | rfl) | hx)
      · exact .inl hx
      · exact .inr hb
      · exact .inr hx
    · exact fun hx ↦ hx.imp_left Or.inl
  have hn : c t ∉ (r.append q).support :=
    fun hx ↦ (hs _).mp hx |>.elim (fresh t).1 (fresh t).2
  refine ⟨(r.append q).concat (e t), hrq.concat hn _, fun x ↦ ?_⟩
  rw [Walk.support_concat, List.mem_append, List.mem_singleton, hs]
  rfl

/-- The two last edges to d complete the switch. -/
lemma finish (h : Front G a b U) (hb : b false ≠ b true) (hu : ∀ t, b t ∉ U)
    (hd : d ∉ U) (ha : a ∈ U) (e : ∀ t, G.Adj (b t) d) :
    ∃ W : CycleSwitch G, W.a = a ∧ W.vertices = insert d (insert (b false) (insert (b true) U)) := by
  choose p hp hv using h
  refine ⟨{
    a := a
    b := b
    d := d
    vertices := insert d (insert (b false) (insert (b true) U))
    left := p
    right := fun t ↦ (e t).toWalk
    leftPath := hp
    rightPath := fun t ↦ (e t).isPath_toWalk
    leftNe := fun t he ↦ hu t (he ▸ ha)
    rightNe := fun t ↦ (e t).ne
    spans := ?_
    separate := ?_
  }, rfl, rfl⟩
  · intro t x
    cases t <;> simp [hv] <;> tauto
  · intro t x hx hy
    rw [Adj.support_toWalk, List.mem_cons, List.mem_singleton] at hy
    have hne : b (!t) ≠ b t := by cases t; exact hb.symm; exact hb
    rcases (hv t x).mp hx with hx | rfl
    · rcases hy with rfl | rfl
      · exact hu _ hx
      · exact hd hx
    · exact hy.elim hne.symm (e t).ne

end Front

/-- A four-cycle needs no joins. -/
theorem of_four_edges (b : Bool → V) (hb : b false ≠ b true) (had : a ≠ d)
    (h₁ : ∀ t, G.Adj a (b t)) (h₂ : ∀ t, G.Adj (b t) d) :
    ∃ W : CycleSwitch G, W.a = a ∧ W.vertices = {d, b false, b true, a} :=
  (Front.start h₁).finish hb (fun t ↦ (h₁ t).ne.symm) had.symm rfl h₂

end MakeSwitch

end Chvatal
