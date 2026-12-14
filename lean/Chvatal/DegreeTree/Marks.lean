import Chvatal.DegreeTree.Choices

/-!
# Marking vertices whose degree is forced

At each stage an edge with two slack endpoints outside the marks stays
in one unmarked component. Suppose a newly marked vertex breaks this
property. Inside its former component an offending edge can replace
an edge incident to this vertex. This makes its degree smaller than
its capacity, contradicting the reason for marking it.
-/

namespace Chvatal.Conflict.Multigraph

open Finset
open scoped Classical

variable {V E : Type*} {L : Multigraph V E} {d : V → ℕ}
  {S R : Finset V} {T A B : Finset E} {e f : E} {z : V}

def Slack (L : Multigraph V E) (d : V → ℕ) (A : Finset E) (e : E) : Prop :=
  ∀ v, L.Touch v e → L.deg A v < d v

/-- An edge with slack at each end cannot cross two unmarked components. -/
def Stable (L : Multigraph V E) (d : V → ℕ) (T : Finset E) (S : Finset V) : Prop :=
  ∀ A, L.Choice d T S A → ∀ e, L.Off S e → L.Slack d A e →
    L.Linked (L.away T S) (L.src e) (L.dst e)

variable [DecidableEq E]

lemma Slack.swap_bound (h : L.Slack d A e) (hb : ∀ x, L.deg A x ≤ d x)
    (f : E) : ∀ x, L.deg (insert e (A.erase f)) x ≤ d x := by
  intro x
  have hm := L.deg_mono (erase_subset f A) x
  by_cases he : L.Touch x e
  · have hs := h x he
    have hc := card_insert_le e ((A.erase f).filter (L.Touch x))
    unfold deg at *
    rw [filter_insert, ite_eq_left he]
    omega
  · unfold deg
    rw [filter_insert, ite_eq_right he]
    exact hm.trans (hb x)

lemma deg_swap_lt (hf : f ∈ A) (hz : L.Touch z f) (hn : ¬ L.Touch z e) :
    L.deg (insert e (A.erase f)) z < L.deg A z := by
  have hmem : f ∈ A.filter (L.Touch z) := mem_filter.mpr ⟨hf, hz⟩
  unfold deg
  rw [filter_insert, ite_eq_right hn, filter_erase]
  exact card_erase_lt_of_mem hmem

variable [Fintype V]

lemma linked_iff_count_insert (L : Multigraph V E) :
    L.Linked A (L.src e) (L.dst e) ↔ L.count (insert e A) = L.count A :=
  ⟨L.count_insert_of_linked, fun h ↦ L.linked_of_count_eq (subset_insert _ _)
    h.symm (.edge (mem_insert_self _ _))⟩

lemma equivConn_of_same (h : L.componentCount.Same A B) : L.EquivConn A B := by
  have hh : ∀ e, L.count (insert e A) = L.count (insert e B) := by
    intro e
    simpa only [componentCount, union_singleton] using h {e}
  have hc : L.count A = L.count B := h.count
  intro u v
  constructor
  · intro huv
    apply huv.lift
    intro e he
    rw [linked_iff_count_insert, ← hh, ← hc, insert_eq_of_mem he]
  · intro huv
    apply huv.lift
    intro e he
    rw [linked_iff_count_insert, hh, hc, insert_eq_of_mem he]

/-- A slack edge crossing components for S but internal for R can
replace one edge touching S and avoiding R. This gives another choice
for R, with a strict degree decrease at some vertex of S outside R. -/
lemma Choice.replace (ha : L.Choice d T R A) (hr : R ⊆ S)
    (he : L.Off S e) (hs : L.Slack d A e)
    (hl : L.Linked (L.away A R) (L.src e) (L.dst e))
    (hn : ¬ L.Linked (L.away A S) (L.src e) (L.dst e)) :
    ∃ B z, z ∈ S ∧ z ∉ R ∧ L.Choice d T R B ∧ L.deg B z < L.deg A z := by
  let I := L.away A S
  let J := L.away A R
  have hij : I ⊆ J := away_mono hr
  have hunion : I ∪ J \ I = J := by
    rw [union_comm, sdiff_union_of_subset hij]
  have hlt : L.count (insert e I) < L.count I :=
    lt_of_le_of_ne (L.count_mono (subset_insert _ _))
      (fun heq ↦ hn (L.linked_iff_count_insert.mpr heq))
  have heq : L.count (insert e (I ∪ J \ I)) = L.count (I ∪ J \ I) := by
    rw [hunion]
    exact L.count_insert_of_linked hl
  obtain ⟨f, hf, hsame⟩ := L.componentCount.exchange disjoint_sdiff hlt heq
  rw [hunion] at hsame
  obtain ⟨hfJ, hfI⟩ := mem_sdiff.mp hf
  obtain ⟨hfA, hfR⟩ := mem_away.mp hfJ
  have hz : ∃ z ∈ S, L.Touch z f := by
    by_contra h
    exact hfI (mem_away.mpr ⟨hfA, fun h₁ ↦ h ⟨_, h₁, .inl rfl⟩,
      fun h₂ ↦ h ⟨_, h₂, .inr rfl⟩⟩)
  obtain ⟨z, hz, htouch⟩ := hz
  have heR := he.mono hr
  have hnew : L.Choice d A R (insert e (A.erase f)) := by
    refine ⟨hs.swap_bound ha.bound f, ?_, ?_⟩
    · intro a h
      have h₁ : a ≠ e := fun h' ↦ h (h' ▸ heR)
      have h₂ : a ≠ f := fun h' ↦ h (h' ▸ hfR)
      simp [h₁, h₂]
    · have haway : L.away (insert e (A.erase f)) R = insert e (J.erase f) := by
        unfold J away
        rw [filter_insert, ite_eq_left heR, filter_erase]
      rw [haway]
      exact fun _ _ ↦ (equivConn_of_same hsame _ _).symm
  exact ⟨_, z, hz, fun h ↦ htouch.not_off h hfR, ha.trans hnew,
    deg_swap_lt hfA htouch (fun h ↦ h.not_off hz he)⟩

variable [DecidableEq V]

lemma Stable.mark (h : L.Stable d T S) (htight : ∀ A, L.Choice d T S A → d z ≤ L.deg A z) :
    L.Stable d T (insert z S) := by
  intro A ha e he hs
  have hr := subset_insert z S
  have ha' := ha.relax hr
  have hlink := (ha'.conn _ _).mpr (h A ha' e (he.mono hr) hs)
  apply (ha.conn _ _).mp
  by_contra hn
  obtain ⟨B, w, hw, hnot, hb, hlt⟩ := ha'.replace hr he hs hlink hn
  have hwz := (mem_insert.mp hw).resolve_right hnot
  subst w
  exact hlt.not_ge ((ha.bound z).trans (htight B hb))

/-- Continue marking until every unmarked vertex can be given slack.
The choices witnessing slack may differ from one vertex to the next. -/
lemma Stable.extend (h : L.Stable d T S) (ht : ∀ x, L.deg T x ≤ d x)
    (htight : ∀ z ∈ S, d z ≤ L.deg T z) :
    ∃ R, S ⊆ R ∧ L.Stable d T R ∧ (∀ z ∈ R, d z ≤ L.deg T z) ∧
      ∀ z ∉ R, ∃ A, L.Choice d T R A ∧ L.deg A z < d z := by
  let P (n : ℕ) := ∃ R, S ⊆ R ∧ L.Stable d T R ∧ (∀ z ∈ R, d z ≤ L.deg T z) ∧
    Fintype.card V - R.card = n
  have hex : ∃ n, P n := ⟨_, S, Subset.refl _, h, htight, rfl⟩
  obtain ⟨R, hsr, hstable, hhigh, hsize⟩ := Nat.find_spec hex
  refine ⟨R, hsr, hstable, hhigh, ?_⟩
  intro z hz
  by_contra hn
  have hforce : ∀ A, L.Choice d T R A → d z ≤ L.deg A z :=
    fun A ha ↦ Nat.le_of_not_gt (fun h ↦ hn ⟨A, ha, h⟩)
  have hhigh' : ∀ x ∈ insert z R, d x ≤ L.deg T x := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact hforce _ (Choice.self ht)
    · exact hhigh x hx
  have hmin : Nat.find hex ≤ Fintype.card V - (insert z R).card :=
    Nat.find_min' hex ⟨_, Subset.trans hsr (subset_insert _ _),
      hstable.mark hforce, hhigh', rfl⟩
  have hcard := card_le_univ (insert z R)
  rw [card_insert_of_notMem hz] at hcard hmin
  omega

omit [DecidableEq E] [DecidableEq V] [Fintype V] in
/-- At termination every edge outside the marks is already internal
to an unmarked component. -/
lemma Stable.exhausted [Fintype E] (h : L.Stable d T S)
    (hs : ∀ z ∉ S, ∃ A, L.Choice d T S A ∧ L.deg A z < d z) :
    L.EquivConn (L.away univ S) (L.away T S) := by
  intro x y
  constructor
  · intro hxy
    apply hxy.lift
    intro e he
    have hoff := (mem_away.mp he).2
    by_contra hn
    obtain ⟨A, ha, hx⟩ := hs _ hoff.1
    obtain ⟨B, hb, hy⟩ := hs _ hoff.2
    obtain ⟨D, hd, hx', hy'⟩ := ha.splice hb hn
    apply hn
    apply h D hd e hoff
    intro v hv
    rcases hv with hv | hv
    · subst v
      exact hx'.trans_lt hx
    · subst v
      exact hy'.trans_lt hy
  · intro hxy
    exact hxy.mono (filter_subset_filter _ (subset_univ _))

end Chvatal.Conflict.Multigraph
