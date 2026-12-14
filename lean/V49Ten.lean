import Chvatal.Access.Doubling
import Chvatal.Access.Groups
import Chvatal.Access.Links
import Chvatal.Access.Prepared
import Chvatal.Cells.Assignment
import Chvatal.Conflict
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Ring.Parity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Data.Setoid.Basic
import V49Fast

/- Chvatal.V49.Ten.Network -/
section

/-!
# The terminal network for the exit trees

Edges have labels, so parallel edges are distinct. Contraction keeps the
labels of the surviving edges. A solution specifies the selected edges.
Even degree at every nonterminal describes disjoint paths once the
terminal vertices are split back into the designated leaves.

After deleting the prescribed terminal, the remaining terminals and the
other ends of the prescribed edges must still have a common color under
every coloring constant along the remaining selected edges. This version
of connectivity allows solutions on opposite sides of a cut to be joined.
-/

namespace Chvatal.V49.Ten

variable {V E : Type*}

structure Network (V E : Type*) where
  active : Set E
  ends : E → Set V
  term : Set V

namespace Network

open scoped Classical

variable (N : Network V E)

def inc (x : V) := {e | e ∈ N.active ∧ x ∈ N.ends e}

def touches (A : Set V) := {e | e ∈ N.active ∧ ∃ x ∈ N.ends e, x ∈ A}

def cut (A : Set V) := N.touches A ∩ N.touches Aᶜ

def split (A : Set V) := (N.term ∩ A).Nonempty ∧ (N.term \ A).Nonempty

def internal (e : E) := ∀ x ∈ N.ends e, x ∉ N.term

structure Regular : Prop where
  pair : ∀ e ∈ N.active, ∃ x y, x ≠ y ∧ N.ends e = {x, y}
  large : ∀ x ∈ N.term, (N.inc x).ncard = 10
  small : ∀ x, x ∉ N.term → (N.inc x).ncard ≤ 3
  cuts : ∀ A, N.split A → 10 ≤ (N.cut A).ncard

structure Prescription (y : V) (B : Set E) : Prop where
  terminal : y ∈ N.term
  other : ∃ z ∈ N.term, z ≠ y
  allowed : B ⊆ N.inc y
  some : B.Nonempty
  cap : B.ncard ≤ 9

def targets (y : V) (B : Set E) :=
  {x | x ≠ y ∧ (x ∈ N.term ∨ ∃ e ∈ B, x ∈ N.ends e)}

def Same (c : V → Bool) (A : Set V) := ∀ x ∈ A, ∀ y ∈ A, c x = c y

def Respects (S : Set E) (y : V) (c : V → Bool) :=
  ∀ e ∈ S, y ∉ N.ends e → Same c (N.ends e)

structure Solution (y : V) (B S : Set E) : Prop where
  sub : S ⊆ N.active
  prescribed : S ∩ N.inc y = B
  cap : ∀ x ∈ N.term, (S ∩ N.inc x).ncard ≤ 9
  even : ∀ x, x ∉ N.term → Even (S ∩ N.inc x).ncard
  connected : ∀ c, N.Respects S y c → Same c (N.targets y B)

variable {N} {A : Set V} {x y z : V} {B S : Set E} {e : E}

lemma split.compl (h : N.split A) : N.split Aᶜ := by
  obtain ⟨⟨x, hx, hx'⟩, ⟨y, hy, hy'⟩⟩ := h
  exact ⟨⟨y, hy, hy'⟩, ⟨x, hx, fun hn ↦ hn hx'⟩⟩

lemma cut_compl (N : Network V E) (A : Set V) : N.cut Aᶜ = N.cut A := by
  rw [cut, compl_compl, Set.inter_comm, cut]

lemma Regular.mate (h : N.Regular) (he : e ∈ N.inc x) :
    ∃ z, x ≠ z ∧ N.ends e = {x, z} := by
  obtain ⟨a, b, hn, eq⟩ := h.pair e he.1
  have hx := he.2
  rw [eq] at hx
  rcases hx with rfl | rfl
  · exact ⟨b, hn, eq⟩
  · exact ⟨a, hn.symm, by rw [eq, Set.pair_comm]⟩

lemma Solution.uses (sol : N.Solution y B S) (reg : N.Regular)
    (pre : N.Prescription y B) (hz : z ∈ N.term) (hne : z ≠ y) :
    (S ∩ N.inc z).Nonempty := by
  by_contra hn
  let c (u : V) := decide (u = z)
  have he (e) (he : e ∈ S) (x) (hx : x ∈ N.ends e) : x ≠ z := by
    intro eq
    exact hn ⟨e, he, sol.sub he, eq ▸ hx⟩
  have hc : N.Respects S y c := by
    intro e he' _ u hu v hv
    simp [c, he e he' u hu, he e he' v hv]
  obtain ⟨e, hb⟩ := pre.some
  obtain ⟨x, hx, hx'⟩ := reg.mate (pre.allowed hb)
  have hx'' : x ∈ N.ends e := by rw [hx']; exact .inr rfl
  have hsel : e ∈ S ∩ N.inc y := sol.prescribed.symm ▸ hb
  have h := sol.connected c hc z ⟨hne, .inl hz⟩ x ⟨hx.symm, .inr ⟨e, hb, hx''⟩⟩
  simp [c, he e hsel.1 x hx''] at h

end Network

end Chvatal.V49.Ten

/-!
# Contracting the far side of a tight cut

Keeping one side and replacing its complement by z preserves each
incidence on the kept side. The incidences at z are exactly the cut.
Inactive vertices outside the kept side have degree zero.
-/

namespace Chvatal.V49.Ten.Network

open scoped Classical

variable {V E : Type*} (N : Network V E) (A : Set V) (z : V)

noncomputable def collapse (A : Set V) (z x : V) := if x ∈ A then x else z

noncomputable def side : Network V E where
  active := N.touches A
  ends e := collapse A z '' N.ends e
  term := insert z (N.term ∩ A)

variable {N A z} {y x : V} {e : E} {B : Set E}

lemma side_mem (hz : z ∉ A) (hx : x ∈ A) :
    x ∈ (N.side A z).ends e ↔ x ∈ N.ends e := by
  constructor
  · rintro ⟨w, hw, he⟩
    unfold collapse at he
    split at he
    · exact he ▸ hw
    · exact (hz (he.symm ▸ hx)).elim
  · exact fun h ↦ ⟨x, h, by simp [collapse, hx]⟩

lemma side_inc (N : Network V E) (hz : z ∉ A) (hx : x ∈ A) :
    (N.side A z).inc x = N.inc x := by
  ext e
  exact ⟨fun h ↦ ⟨h.1.1, (side_mem hz hx).mp h.2⟩,
    fun h ↦ ⟨⟨h.1, x, h.2, hx⟩, (side_mem hz hx).mpr h.2⟩⟩

lemma side_term (N : Network V E) (hz : z ∉ A) (hx : x ∈ A) :
    x ∈ (N.side A z).term ↔ x ∈ N.term := by
  have hn : x ≠ z := fun e ↦ hz (e ▸ hx)
  simp [side, hn, hx]

lemma side_dead (N : Network V E) (hx : x ∉ A) (hn : x ≠ z) :
    (N.side A z).inc x = ∅ := by
  refine Set.eq_empty_of_forall_notMem ?_
  rintro e ⟨_, w, _, he⟩
  unfold collapse at he
  split at he
  · rename_i h; exact hx (he ▸ h)
  · exact hn he.symm

lemma side_cut (N : Network V E) (hz : z ∉ A) :
    (N.side A z).inc z = N.cut A := by
  ext e
  constructor
  · rintro ⟨ha, u, hu, he⟩
    refine ⟨ha, ha.1, u, hu, ?_⟩
    intro h
    exact hz ((show u = z by simpa [collapse, h] using he) ▸ h)
  · rintro ⟨ha, _, u, hu, hn⟩
    exact ⟨ha, u, hu, by simp [collapse, show u ∉ A from hn]⟩

lemma side_pre (hz : z ∉ A) (hy : y ∈ A) (pre : N.Prescription y B) :
    (N.side A z).Prescription y B := by
  refine ⟨(N.side_term hz hy).mpr pre.terminal, ⟨z, .inl rfl, fun e ↦ hz (e.symm ▸ hy)⟩,
    ?_, pre.some, pre.cap⟩
  rw [N.side_inc hz hy]
  exact pre.allowed

lemma lift_split (hz : z ∈ N.term) (hz' : z ∉ A) {U : Set V} (hs : (N.side A z).split U) :
    N.split (collapse A z ⁻¹' U) := by
  have same (x) (hx : x ∈ (N.side A z).term) : x ∈ N.term ∧ collapse A z x = x := by
    rcases hx with rfl | ⟨hm, ha⟩
    · exact ⟨hz, by simp [collapse, hz']⟩
    · exact ⟨hm, by simp [collapse, ha]⟩
  obtain ⟨⟨a, ha, ha'⟩, ⟨b, hb, hb'⟩⟩ := hs
  exact ⟨⟨a, (same a ha).1, by change collapse A z a ∈ U; rw [(same a ha).2]; exact ha'⟩,
    ⟨b, (same b hb).1, by change collapse A z b ∉ U; rw [(same b hb).2]; exact hb'⟩⟩

lemma lift_cut (N : Network V E) (A : Set V) (z : V) (U : Set V) :
    N.cut (collapse A z ⁻¹' U) ⊆ (N.side A z).cut U := by
  rintro e ⟨⟨he, a, ha, ha'⟩, _, b, hb, hb'⟩
  have ht : e ∈ N.touches A := by
    by_cases h : a ∈ A
    · exact ⟨he, a, ha, h⟩
    by_cases h' : b ∈ A
    · exact ⟨he, b, hb, h'⟩
    change collapse A z a ∈ U at ha'
    change collapse A z b ∉ U at hb'
    simp [collapse, h, h'] at ha' hb'
    exact (hb' ha').elim
  exact ⟨⟨ht, _, ⟨a, ha, rfl⟩, ha'⟩, ht, _, ⟨b, hb, rfl⟩, hb'⟩

variable [Finite E]

lemma Regular.side (reg : N.Regular) (hz : z ∈ N.term) (hz' : z ∉ A)
    (tight : (N.cut A).ncard = 10) : (N.side A z).Regular := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro e ⟨he, x, hx, ha⟩
    obtain ⟨w, hn, eq⟩ := reg.mate (x := x) (e := e) ⟨he, hx⟩
    refine ⟨x, collapse A z w, ?_, ?_⟩
    · unfold collapse
      split
      · exact hn
      · exact fun e ↦ hz' (e ▸ ha)
    · change collapse A z '' N.ends e = _
      rw [eq, Set.image_insert_eq, Set.image_singleton]
      simp only [collapse, ha, ite_true]
  · rintro x (rfl | ⟨hx, ha⟩)
    · rw [N.side_cut hz', tight]
    · rw [N.side_inc hz' ha, reg.large x hx]
  · intro x hn
    by_cases hx : x ∈ A
    · rw [N.side_inc hz' hx]
      exact reg.small x fun h ↦ hn (.inr ⟨h, hx⟩)
    rw [N.side_dead hx (show x ≠ z from fun he ↦ hn (.inl he)), Set.ncard_empty]
    decide
  · intro U hs
    exact (reg.cuts _ (lift_split hz hz' hs)).trans (Set.ncard_le_ncard (N.lift_cut A z U))

/-- The nonterminal edge consumes a place on the cut in addition
to the incidences of the terminal z. At least one edge at z therefore
remains entirely on the far side and disappears on contraction. -/
lemma Regular.smaller (reg : N.Regular) (hz : z ∈ N.term) (hz' : z ∉ A)
    (tight : (N.cut A).ncard = 10) (he : e ∈ N.cut A) (hn : N.internal e) :
    (N.side A z).active.ncard < N.active.ncard := by
  have hs : N.touches A ⊆ N.active := fun _ h ↦ h.1
  by_contra! h
  have eq := Set.eq_of_subset_of_ncard_le hs h
  have sub : N.inc z ⊆ N.cut A := by
    intro a ha
    exact ⟨eq.symm ▸ ha.1, ha.1, z, ha.2, hz'⟩
  have same := Set.eq_of_subset_of_ncard_le sub (by rw [tight, reg.large _ hz])
  exact hn z (show e ∈ N.inc z from same.symm ▸ he).2 hz

end Chvatal.V49.Ten.Network

/-!
# Gluing across a tight cut

The selected edges at the contracted terminal of the first solution
are prescribed in the second solution. On deleting the original
prescribed terminal, all selected ends on the far side still have
a common color. We may therefore use this color at the contracted
terminal when applying connectivity on the near side.
-/

namespace Chvatal.V49.Ten.Network

open scoped Classical

variable {V E : Type*} {N : Network V E} {A : Set V} {y z : V} {B S T : Set E}

lemma selected_inc (hz : z ∉ A)
    (ht : T ⊆ N.touches Aᶜ) (eq : S ∩ N.cut A = T ∩ N.cut A)
    (x : V) (hx : x ∈ A) :
    (S ∪ T) ∩ N.inc x = S ∩ (N.side A z).inc x := by
  rw [N.side_inc hz hx]
  ext e
  constructor
  · rintro ⟨he | he, hi⟩
    · exact ⟨he, hi⟩
    have hc : e ∈ T ∩ N.cut A := ⟨he, ⟨hi.1, x, hi.2, hx⟩, ht he⟩
    rw [← eq] at hc
    exact ⟨hc.1, hi⟩
  · exact fun h ↦ ⟨.inl h.1, h.2⟩

lemma trace_cut (hz : z ∉ A) (hs : S ⊆ N.touches A)
    {e : E} (he : e ∈ S) {x : V} (hx : x ∈ N.ends e) (ha : x ∉ A) :
    e ∈ S ∩ (N.side A z).inc z := by
  rw [N.side_cut hz]
  exact ⟨he, hs he, (hs he).1, x, hx, ha⟩

lemma glued_colors (hy : y ∈ A) (hz : z ∉ A) (hzt : z ∈ N.term)
    (h : (N.side A z).Solution y B S)
    (g : (N.side Aᶜ y).Solution y (S ∩ (N.side A z).inc z) T)
    (c : V → Bool) (hc : N.Respects (S ∪ T) y c) :
    Same c (N.targets y B) := by
  let L := N.side A z
  let R := N.side Aᶜ y
  let D := S ∩ L.inc z
  have hy' : y ∉ Aᶜ := fun e ↦ e hy
  have hne : z ≠ y := fun eq ↦ hz (eq.symm ▸ hy)
  have hcR : R.Respects T y c := by
    intro e he hn u hu v hv
    have old (x) (hx : x ∈ R.ends e) : x ∈ N.ends e := by
      obtain ⟨w, hw, rfl⟩ := hx
      by_cases hw' : w ∈ Aᶜ
      · simpa [collapse, hw'] using hw
      · exact (hn ⟨w, hw, by simp [collapse, hw']⟩).elim
    have no : y ∉ N.ends e := fun a ↦ hn ⟨y, a, by simp [collapse, hy']⟩
    exact hc e (.inr he) no _ (old _ hu) _ (old _ hv)
  have hR (x) (hx : x ∈ R.targets y D) : c x = c z :=
    g.connected c hcR _ hx _ ⟨hne, .inl (.inr ⟨hzt, hz⟩)⟩
  let d (u) := if u ∈ A then c u else c z
  have agree (e) (he : e ∈ S) (x) (hx : x ∈ N.ends e) :
      d (collapse A z x) = c x := by
    by_cases ha : x ∈ A
    · simp [collapse, ha, d]
    have hn : x ≠ y := fun eq ↦ ha (eq.symm ▸ hy)
    have ht : x ∈ R.targets y D :=
      ⟨hn, .inr ⟨e, trace_cut hz h.sub he hx ha, (side_mem hy' (show x ∈ Aᶜ from ha)).mpr hx⟩⟩
    simpa [collapse, d, ha, hz] using (hR x ht).symm
  have hcL : L.Respects S y d := by
    rintro e he hn u ⟨a, ha, rfl⟩ v ⟨b, hb, rfl⟩
    rw [agree e he a ha, agree e he b hb]
    exact hc e (.inl he) (fun h ↦ hn ((side_mem hz hy).mpr h)) a ha b hb
  have same (x) (hx : x ∈ N.targets y B) : c x = c z := by
    by_cases ha : x ∈ A
    · have ht : x ∈ L.targets y B := by
        refine ⟨hx.1, hx.2.imp (fun h ↦ .inr ⟨h, ha⟩) ?_⟩
        rintro ⟨e, he, hu⟩
        exact ⟨e, he, (side_mem hz ha).mpr hu⟩
      have h' := h.connected d hcL _ ht z ⟨hne, .inl (.inl rfl)⟩
      simpa [d, ha, hz] using h'
    have ht : x ∈ R.targets y D := by
      refine ⟨hx.1, hx.2.imp (fun h ↦ .inr ⟨h, ha⟩) ?_⟩
      rintro ⟨e, he, hu⟩
      have he' : e ∈ S ∩ L.inc y := h.prescribed.symm ▸ he
      exact ⟨e, trace_cut hz h.sub he'.1 hu ha, (side_mem hy' (show x ∈ Aᶜ from ha)).mpr hu⟩
    exact hR _ ht
  exact fun a ha b hb ↦ (same a ha).trans (same b hb).symm

theorem glue (hy : y ∈ A) (hz : z ∉ A) (hzt : z ∈ N.term)
    (h : (N.side A z).Solution y B S)
    (g : (N.side Aᶜ y).Solution y (S ∩ (N.side A z).inc z) T) :
    N.Solution y B (S ∪ T) := by
  have hy' : y ∉ Aᶜ := fun e ↦ e hy
  have he := g.prescribed
  rw [N.side_cut hy', N.cut_compl, N.side_cut hz] at he
  have hl := selected_inc hz g.sub he.symm
  have hs : S ⊆ N.touches Aᶜᶜ := by rw [compl_compl]; exact h.sub
  have he' : T ∩ N.cut Aᶜ = S ∩ N.cut Aᶜ := by rw [N.cut_compl]; exact he
  have hr (x) (hx : x ∈ Aᶜ) : (S ∪ T) ∩ N.inc x = T ∩ (N.side Aᶜ y).inc x := by
    rw [Set.union_comm]
    exact selected_inc hy' hs he' x hx
  refine ⟨?_, (hl y hy).trans h.prescribed, ?_, ?_, glued_colors hy hz hzt h g⟩
  · exact Set.union_subset (fun _ hm ↦ (h.sub hm).1) (fun _ hm ↦ (g.sub hm).1)
  · intro x hx
    by_cases ha : x ∈ A
    · rw [hl _ ha]; exact h.cap x (.inr ⟨hx, ha⟩)
    rw [hr x ha]; exact g.cap x (.inr ⟨hx, ha⟩)
  · intro x hx
    by_cases ha : x ∈ A
    · rw [hl _ ha]; exact h.even x (mt (N.side_term hz ha).mp hx)
    rw [hr x ha]; exact g.even x (mt (N.side_term hy' ha).mp hx)

end Chvatal.V49.Ten.Network

/-!
# Reduction to independent nonterminals

If removal of an edge between nonterminals spoils a cut, this edge
crosses a tight cut. Contract the two sides in turn and transfer the
chosen incidences from the first contraction to the second. The number
of active edges strictly decreases in both contractions. This leaves
vertices of degree two in place for the independent case, where they
represent a choice of a pair.
-/

namespace Chvatal.V49.Ten.Network

variable {V E : Type*} {N : Network V E} {A : Set V} {y z : V} {B S : Set E} {e : E}

def drop (N : Network V E) (e : E) : Network V E :=
  {N with active := N.active \ {e}}

lemma drop_inc (N : Network V E) (e : E) (x : V) :
    (N.drop e).inc x = N.inc x \ {e} := by
  ext a
  exact ⟨fun h ↦ ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h ↦ ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩

lemma drop_cut (N : Network V E) (e : E) (A : Set V) :
    (N.drop e).cut A = N.cut A \ {e} := by
  ext a
  constructor
  · rintro ⟨⟨⟨h, hn⟩, hu⟩, _, hv⟩
    exact ⟨⟨⟨h, hu⟩, h, hv⟩, hn⟩
  · rintro ⟨⟨⟨h, hu⟩, _, hv⟩, hn⟩
    exact ⟨⟨⟨h, hn⟩, hu⟩, ⟨h, hn⟩, hv⟩

lemma drop_terminal (hn : N.internal e) (hx : z ∈ N.term) :
    (N.drop e).inc z = N.inc z := by
  rw [drop_inc]
  exact Set.Subset.antisymm Set.sdiff_subset (fun a h ↦
    ⟨h, fun eq ↦ hn z ((show a = e from eq) ▸ h.2) hx⟩)

lemma Prescription.drop (p : N.Prescription y B) (hn : N.internal e) :
    (N.drop e).Prescription y B :=
  ⟨p.terminal, p.other, by rw [drop_terminal hn p.terminal]; exact p.allowed, p.some, p.cap⟩

lemma Solution.restore (h : (N.drop e).Solution y B S) : N.Solution y B S := by
  have he (x) : S ∩ N.inc x = S ∩ (N.drop e).inc x := by
    rw [drop_inc]
    exact Set.Subset.antisymm (fun _ hm ↦ ⟨hm.1, hm.2, (h.sub hm.1).2⟩)
      (fun _ hm ↦ ⟨hm.1, hm.2.1⟩)
  refine ⟨fun _ h' ↦ (h.sub h').1, (he y).trans h.prescribed,
    fun x hx ↦ ?_, fun x hx ↦ ?_, h.connected⟩
  · rw [he]; exact h.cap x hx
  · rw [he]; exact h.even x hx

def Independent (N : Network V E) := ∀ e ∈ N.active, ¬N.internal e

variable [Finite E]

lemma Regular.deletion (reg : N.Regular) (hn : N.internal e)
    (loose : ¬∃ A, N.split A ∧ e ∈ N.cut A ∧ (N.cut A).ncard = 10) :
    (N.drop e).Regular := by
  refine ⟨fun a h ↦ reg.pair a h.1, ?_, ?_, ?_⟩
  · intro x hx
    rw [drop_terminal hn hx]; exact reg.large x hx
  · intro x hx
    rw [drop_inc]; exact (Set.ncard_le_ncard Set.sdiff_subset).trans (reg.small x hx)
  · intro A hs
    rw [drop_cut]
    have h := reg.cuts A hs
    by_cases he : e ∈ N.cut A
    · have h' : (N.cut A).ncard ≠ 10 := fun eq ↦ loose ⟨A, hs, he, eq⟩
      have := Set.ncard_sdiff_singleton_add_one he
      omega
    · exact h.trans (Set.ncard_le_ncard (fun a ha ↦ ⟨ha, fun eq ↦ he ((show a = e from eq) ▸ ha)⟩))

omit [Finite E] in
lemma orient_cut (hs : N.split A) (he : e ∈ N.cut A) (tight : (N.cut A).ncard = 10)
    (y : V) : ∃ U, y ∈ U ∧ N.split U ∧ e ∈ N.cut U ∧ (N.cut U).ncard = 10 := by
  by_cases hy : y ∈ A
  · exact ⟨A, hy, hs, he, tight⟩
  · exact ⟨Aᶜ, hy, hs.compl, by rw [cut_compl]; exact he, by rw [cut_compl]; exact tight⟩

theorem reduce (base : ∀ M : Network V E, M.Regular → M.Independent →
    ∀ x D, M.Prescription x D → ∃ T, M.Solution x D T)
    (N : Network V E) (reg : N.Regular) (y : V) (B : Set E) (pre : N.Prescription y B) :
    ∃ S, N.Solution y B S := by
  by_cases hi : N.Independent
  · exact base N reg hi _ _ pre
  unfold Independent at hi
  push Not at hi
  obtain ⟨e, he, hn⟩ := hi
  by_cases hc : ∃ A, N.split A ∧ e ∈ N.cut A ∧ (N.cut A).ncard = 10
  · obtain ⟨U, hs, hu, ht⟩ := hc
    obtain ⟨A, hy, hs, hcut, tight⟩ := orient_cut hs hu ht y
    obtain ⟨z, hz, hz'⟩ := hs.2
    have hne : z ≠ y := fun eq ↦ hz' (eq.symm ▸ hy)
    have regL := reg.side hz hz' tight
    have preL := side_pre hz' hy pre
    have hL := reg.smaller hz hz' tight hcut hn
    obtain ⟨S, h⟩ := reduce base _ regL y B preL
    let D := S ∩ (N.side A z).inc z
    have hy' : y ∉ Aᶜ := fun h ↦ h hy
    have tight' : (N.cut Aᶜ).ncard = 10 := by rw [cut_compl, tight]
    have hcut' : e ∈ N.cut Aᶜ := by rw [cut_compl]; exact hcut
    have preR : (N.side Aᶜ y).Prescription y D := by
      refine ⟨.inl rfl, ⟨z, .inr ⟨hz, hz'⟩, hne⟩, ?_, h.uses regL preL (.inl rfl) hne,
        h.cap z (.inl rfl)⟩
      unfold D
      rw [N.side_cut hz', N.side_cut hy', cut_compl]
      exact Set.inter_subset_right
    have hR := reg.smaller pre.terminal hy' tight' hcut' hn
    obtain ⟨T, g⟩ := reduce base _ (reg.side pre.terminal hy' tight') y D preR
    exact ⟨S ∪ T, glue hy hz' hz h g⟩
  · have hlt : (N.drop e).active.ncard < N.active.ncard := by
      have h := Set.ncard_sdiff_singleton_add_one he
      change (N.active \ {e}).ncard < _
      omega
    obtain ⟨S, h⟩ := reduce base _ (reg.deletion hn hc) y B (pre.drop hn)
    exact ⟨S, h.restore⟩
termination_by N.active.ncard

end Chvatal.V49.Ten.Network

/-!
# Pairs and triples in a network with independent nonterminals

One unit represents the star of a nonterminal or one edge with both
ends terminal. Distinct edges at a fixed terminal belong to distinct
units. The cut around a terminal and a nonterminal proves this even
in the presence of parallel edges.
-/

namespace Chvatal.V49.Ten.Network

open scoped Classical

variable {V E K : Type*} {N : Network V E} {x y z : V} {e : E} {B : Set E}

/-- A label belongs to every unit in its list. -/
structure Family (V K : Type*) where
  labels : Set V
  list : V → Set K

namespace Family

variable (M : Family V K)

def members (k : K) := {x | x ∈ M.labels ∧ k ∈ M.list x}

def across (A : Set V) := {k | (M.members k ∩ A).Nonempty ∧ (M.members k \ A).Nonempty}

structure Valid : Prop where
  degree : ∀ x ∈ M.labels, (M.list x).ncard = 10
  size : ∀ k, (M.members k).ncard ≤ 3
  cuts : ∀ A, (M.labels ∩ A).Nonempty → (M.labels \ A).Nonempty →
    10 ≤ (M.across A).ncard

structure Chosen (y : V) (P : Set K) (C : K → Set V) : Prop where
  sub : ∀ k, C k ⊆ M.members k
  pair : ∀ k, C k = ∅ ∨ (C k).ncard = 2
  prescribed : ∀ k, y ∈ C k ↔ k ∈ P
  bound : ∀ x ∈ M.labels, {k | x ∈ C k}.ncard ≤ 9
  connected : ∀ c, (∀ k, y ∉ C k → Same c (C k)) → Same c (M.labels \ {y})

end Family

noncomputable def unitOf (N : Network V E) (e : E) : V ⊕ E :=
  if h : ∃ v ∈ N.ends e, v ∉ N.term then .inl (Classical.choose h) else .inr e

noncomputable def units (N : Network V E) : Family V (V ⊕ E) :=
  ⟨N.term, fun x ↦ N.unitOf '' N.inc x⟩

lemma Independent.unique (hi : N.Independent) (reg : N.Regular) (he : e ∈ N.active)
    (hx : x ∈ N.ends e) (hy : y ∈ N.ends e) (hx' : x ∉ N.term) (hy' : y ∉ N.term) :
    x = y := by
  obtain ⟨a, b, _, eq⟩ := reg.pair e he
  rw [eq] at hx hy
  by_contra hn
  apply hi e he
  unfold internal
  rw [eq]
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact (hn rfl).elim
  · rintro _ (rfl | rfl) <;> assumption
  · rintro _ (rfl | rfl) <;> assumption
  · exact (hn rfl).elim

lemma unit_left (hi : N.Independent) (reg : N.Regular) (he : e ∈ N.active) :
    N.unitOf e = .inl z ↔ z ∈ N.ends e ∧ z ∉ N.term := by
  unfold unitOf
  split
  · rename_i h
    obtain ⟨hm, hn⟩ := Classical.choose_spec h
    rw [Sum.inl.injEq]
    exact ⟨fun h ↦ h ▸ And.intro hm hn,
      fun h ↦ hi.unique reg he hm h.1 hn h.2⟩
  · rename_i h
    exact iff_of_false (by simp) (fun he ↦ h ⟨_, he⟩)

lemma unit_right {a : E} (h : N.unitOf e = .inr a) : e = a ∧ N.ends e ⊆ N.term := by
  unfold unitOf at h
  split at h
  · contradiction
  · rename_i hn
    exact ⟨Sum.inr.inj h, fun x hx ↦ Classical.byContradiction fun ht ↦ hn ⟨x, hx, ht⟩⟩

lemma Prescription.another (p : N.Prescription y B) (x : V) :
    ∃ z ∈ N.term, z ≠ x := by
  by_cases h : x = y
  · subst x; exact p.other
  exact ⟨y, p.terminal, Ne.symm h⟩

variable [Finite E]

lemma terminal_star (reg : N.Regular) (p : N.Prescription y B)
    (hx : x ∈ N.term) (hz : z ∉ N.term) :
    2 * (N.inc x ∩ N.inc z).ncard ≤ (N.inc z).ncard := by
  obtain ⟨u, hu, hn⟩ := p.another x
  have hs : N.split {x,z} := by
    refine ⟨⟨x, hx, .inl rfl⟩, ⟨u, hu, ?_⟩⟩
    rintro (he | he)
    · exact hn he
    · exact hz ((show u = z from he) ▸ hu)
  have sub : N.cut {x,z} ⊆ (N.inc x \ N.inc z) ∪ (N.inc z \ N.inc x) := by
    rintro a ⟨⟨he, v, hv, h⟩, _, w, hw, hw'⟩
    have no : ¬(x ∈ N.ends a ∧ z ∈ N.ends a) := by
      rintro ⟨hx', hz'⟩
      obtain ⟨b, _, eq⟩ := reg.mate (x := x) (e := a) ⟨he, hx'⟩
      rw [eq] at hz' hw
      have hb : z = b := (Set.mem_insert_iff.mp hz').resolve_left (fun h ↦ hz (h.symm ▸ hx))
      rw [← hb] at hw
      exact hw' hw
    rcases h with rfl | rfl
    · exact .inl ⟨⟨he, hv⟩, fun h ↦ no ⟨hv, h.2⟩⟩
    · exact .inr ⟨⟨he, hv⟩, fun h ↦ no ⟨h.2, hv⟩⟩
  have h := (reg.cuts _ hs).trans ((Set.ncard_le_ncard sub).trans (Set.ncard_union_le _ _))
  have h₁ := Set.ncard_sdiff_add_ncard (N.inc x) (N.inc z)
  have h₂ := Set.ncard_sdiff_add_ncard (N.inc z) (N.inc x)
  rw [Set.union_comm] at h₂
  have h₃ := Set.ncard_union_add_ncard_inter (N.inc x) (N.inc z)
  have h₄ := reg.large x hx
  omega

lemma unit_inj (hi : N.Independent) (reg : N.Regular) (p : N.Prescription y B)
    (hx : x ∈ N.term) : Set.InjOn N.unitOf (N.inc x) := by
  intro e he a ha eq
  cases h : N.unitOf a with
  | inl z =>
    obtain ⟨hm, hn⟩ := (unit_left hi reg ha.1).mp h
    have ht := terminal_star reg p hx hn
    have hs := reg.small z hn
    have le : (N.inc x ∩ N.inc z).ncard ≤ 1 := by omega
    exact Set.ncard_le_one_iff_subsingleton.mp le
      ⟨he, he.1, ((unit_left hi reg he.1).mp (eq.trans h)).1⟩ ⟨ha, ha.1, hm⟩
  | inr b => exact (unit_right (eq.trans h)).1.trans (unit_right h).1.symm

end Chvatal.V49.Ten.Network

/-!
# Incidences at the center of a star
-/

namespace Chvatal.V49.Ten.Network

variable {V E : Type*} {N : Network V E} {x y z : V} {e : E} {B : Set E}

lemma star_mate (hi : N.Independent) (reg : N.Regular) (hz : z ∉ N.term)
    (he : e ∈ N.inc z) : ∃ x ∈ N.term, N.ends e = {z, x} := by
  obtain ⟨x, hn, hx⟩ := reg.mate he
  refine ⟨x, ?_, hx⟩
  by_contra ht
  apply hi e he.1
  unfold internal
  rw [hx]
  rintro _ (rfl | rfl) <;> assumption

noncomputable def mate (hi : N.Independent) (reg : N.Regular) (hz : z ∉ N.term)
    (a : N.inc z) : V := Classical.choose (star_mate hi reg hz a.property)

section

variable (hi : N.Independent) (reg : N.Regular) (hz : z ∉ N.term)

lemma mate_term (a : N.inc z) : mate hi reg hz a ∈ N.term :=
  (Classical.choose_spec (star_mate hi reg hz a.property)).1

lemma mate_ends (a : N.inc z) : N.ends a.val = {z, mate hi reg hz a} :=
  (Classical.choose_spec (star_mate hi reg hz a.property)).2

lemma mate_inc (a : N.inc z) : a.val ∈ N.inc (mate hi reg hz a) :=
  ⟨a.property.1, by rw [mate_ends hi reg hz]; exact .inr rfl⟩

include hi reg hz in
lemma mate_unit (a : N.inc z) : N.unitOf a.val = .inl z :=
  (unit_left hi reg a.property.1).mpr ⟨a.property.2, hz⟩

lemma mate_eq (a : N.inc z) (hx : x ∈ N.term) (he : x ∈ N.ends a.val) :
    mate hi reg hz a = x := by
  rw [mate_ends hi reg hz] at he
  exact ((Set.mem_insert_iff.mp he).resolve_left (fun h ↦ hz (h ▸ hx)) : x = mate hi reg hz a).symm

lemma mate_range : Set.range (mate hi reg hz) = N.units.members (.inl z) := by
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨mate_term hi reg hz a, a.val, mate_inc hi reg hz a, mate_unit hi reg hz a⟩
  · rintro ⟨hx, e, he, hu⟩
    have h := (unit_left hi reg he.1).mp hu
    exact ⟨⟨e, he.1, h.1⟩, mate_eq hi reg hz _ hx he.2⟩

variable [Finite E]

lemma mate_inj (p : N.Prescription y B) : Function.Injective (mate hi reg hz) := by
  intro a b eq
  have he : b.val ∈ N.inc (mate hi reg hz a) := eq.symm ▸ mate_inc hi reg hz b
  exact Subtype.ext (unit_inj hi reg p (mate_term hi reg hz a) (mate_inc hi reg hz a) he
    ((mate_unit hi reg hz a).trans (mate_unit hi reg hz b).symm))

include hi reg hz in
lemma star_count (p : N.Prescription y B) :
    (N.units.members (.inl z)).ncard = (N.inc z).ncard := by
  rw [← mate_range hi reg hz, Set.ncard_range_of_injective (mate_inj hi reg hz p),
    Nat.card_coe_set_eq]

end

lemma star_lower [Finite E] (hi : N.Independent) (reg : N.Regular) (p : N.Prescription y B)
    (hz : z ∉ N.term) (he : e ∈ N.inc z) : 2 ≤ (N.units.members (.inl z)).ncard := by
  let a : N.inc z := ⟨e, he⟩
  let x := mate hi reg hz a
  have hp : 0 < (N.inc x ∩ N.inc z).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨e, mate_inc hi reg hz a, he⟩
  have h := terminal_star reg p (mate_term hi reg hz a) hz
  rw [star_count hi reg hz p]
  unfold x at hp
  omega

lemma unit_size [Finite E] (hi : N.Independent) (reg : N.Regular) (p : N.Prescription y B)
    (u : V ⊕ E) : (N.units.members u).ncard ≤ 3 := by
  rcases u with z | a
  · by_cases hz : z ∈ N.term
    · have h : N.units.members (.inl z) = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        rintro x ⟨_, e, he, hu⟩
        exact ((unit_left hi reg he.1).mp hu).2 hz
      rw [h, Set.ncard_empty]; decide
    rw [star_count hi reg hz p]
    exact reg.small _ hz
  · rcases (N.units.members (.inr a)).eq_empty_or_nonempty with h | ⟨x, _, e, he, hu⟩
    · rw [h, Set.ncard_empty]; decide
    have eq := (unit_right hu).1
    obtain ⟨u, v, _, hv⟩ := reg.pair a (eq ▸ he.1)
    have sub : N.units.members (.inr a) ⊆ ({u,v} : Set V) := by
      rintro w ⟨_, b, hb, h⟩
      rw [← hv, ← (unit_right h).1]
      exact hb.2
    exact (Set.ncard_le_ncard sub).trans ((Set.ncard_insert_le _ _).trans (by simp))

end Chvatal.V49.Ten.Network

/-!
# Lifting a cut by the majority at each nonterminal

Each crossing edge of the network projects to a crossing unit.
The minority in a pair or triple contains at most one label,
so the projection is injective on the cut.
-/

namespace Chvatal.V49.Ten.Network

variable {V E : Type*} {N : Network V E} {x y z : V} {e : E} {B : Set E} {A : Set V}

def majority (N : Network V E) (A : Set V) :=
  {z | (z ∈ N.term ∧ z ∈ A) ∨ (z ∉ N.term ∧ 2 ≤ (N.units.members (.inl z) ∩ A).ncard)}

lemma terminal_majority (A : Set V) (hx : x ∈ N.term) :
    x ∈ N.majority A ↔ x ∈ A := by simp [majority, hx]

lemma crosses_pair (h : e ∈ N.cut A) (he : N.ends e = {x, y}) :
    (x ∈ A ∧ y ∉ A) ∨ (y ∈ A ∧ x ∉ A) := by
  obtain ⟨⟨_, a, ha, ha'⟩, _, b, hb, hb'⟩ := h
  rw [he] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact (hb' ha').elim
  · exact .inl ⟨ha', hb'⟩
  · exact .inr ⟨ha', hb'⟩
  · exact (hb' ha').elim

lemma mate_cross (hi : N.Independent) (reg : N.Regular) (hz : z ∉ N.term)
    (a : N.inc z) (h : a.val ∈ N.cut (N.majority A)) :
    mate hi reg hz a ∈ A ↔ z ∉ N.majority A := by
  have hh := crosses_pair h (mate_ends hi reg hz a)
  simp only [terminal_majority A (mate_term hi reg hz a)] at hh
  tauto

variable [Finite V] [Finite E]

lemma minority (hi : N.Independent) (reg : N.Regular) (p : N.Prescription y B)
    (z : V) (A : Set V) :
    {x | x ∈ N.units.members (.inl z) ∧ (x ∈ A ↔ z ∉ N.majority A)}.Subsingleton := by
  let M := N.units.members (.inl z)
  by_cases hz : z ∈ N.term
  · rintro a ⟨⟨_, e, he, hu⟩, _⟩
    exact (((unit_left hi reg he.1).mp hu).2 hz).elim
  by_cases h : z ∈ N.majority A
  · have hm : 2 ≤ (M ∩ A).ncard := (h.resolve_left (fun t ↦ hz t.1)).2
    have hs : M.ncard ≤ 3 := unit_size hi reg p _
    have hc : (M \ (M ∩ A)).ncard ≤ 1 := by
      have := Set.ncard_sdiff_add_ncard_of_subset (show M ∩ A ⊆ M from Set.inter_subset_left)
      omega
    intro a ha b hb
    exact Set.ncard_le_one_iff_subsingleton.mp hc
      ⟨ha.1, fun ht ↦ ha.2.mp ht.2 h⟩ ⟨hb.1, fun ht ↦ hb.2.mp ht.2 h⟩
  · have hm : (M ∩ A).ncard ≤ 1 := Nat.le_of_not_gt fun h' ↦ h (.inr ⟨hz, h'⟩)
    intro a ha b hb
    exact Set.ncard_le_one_iff_subsingleton.mp hm ⟨ha.1, ha.2.mpr h⟩ ⟨hb.1, hb.2.mpr h⟩

lemma cross_inj (hi : N.Independent) (reg : N.Regular) (p : N.Prescription y B)
    (A : Set V) : Set.InjOn N.unitOf (N.cut (N.majority A)) := by
  intro e he a ha eq
  cases h : N.unitOf a with
  | inl z =>
    obtain ⟨hm, hz⟩ := (unit_left hi reg ha.1.1).mp h
    let u : N.inc z := ⟨e, he.1.1, ((unit_left hi reg he.1.1).mp (eq.trans h)).1⟩
    let v : N.inc z := ⟨a, ha.1.1, hm⟩
    have mem (w : N.inc z) : mate hi reg hz w ∈ N.units.members (.inl z) :=
      (mate_range hi reg hz).le ⟨w, rfl⟩
    have hm' := minority hi reg p z A
      ⟨mem u, mate_cross hi reg hz u he⟩ ⟨mem v, mate_cross hi reg hz v ha⟩
    exact congrArg Subtype.val (mate_inj hi reg hz p hm')
  | inr b => exact (unit_right (eq.trans h)).1.trans (unit_right h).1.symm

lemma across_of_edge (hi : N.Independent) (reg : N.Regular) (p : N.Prescription y B)
    (he : e ∈ N.cut (N.majority A)) : N.unitOf e ∈ N.units.across A := by
  cases h : N.unitOf e with
  | inr b =>
    obtain ⟨⟨he', x, hx, hx'⟩, _, z, hz, hz'⟩ := he
    have hxt := (unit_right h).2 hx
    have hzt := (unit_right h).2 hz
    exact ⟨⟨x, ⟨hxt, e, ⟨he', hx⟩, h⟩, (terminal_majority A hxt).mp hx'⟩,
      ⟨z, ⟨hzt, e, ⟨he', hz⟩, h⟩, fun h ↦ hz' ((terminal_majority A hzt).mpr h)⟩⟩
  | inl z =>
    obtain ⟨hm, hz⟩ := (unit_left hi reg he.1.1).mp h
    let a : N.inc z := ⟨e, he.1.1, hm⟩
    let M := N.units.members (.inl z)
    have mem : mate hi reg hz a ∈ M := (mate_range hi reg hz).le ⟨a, rfl⟩
    have heq := mate_cross hi reg hz a he
    by_cases h' : z ∈ N.majority A
    · have h₁ : 2 ≤ (M ∩ A).ncard := (h'.resolve_left (fun t ↦ hz t.1)).2
      exact ⟨(Set.ncard_pos (Set.toFinite _)).mp (lt_of_lt_of_le (by decide : 0 < 2) h₁),
        _, mem, fun h ↦ heq.mp h h'⟩
    · refine ⟨⟨_, mem, heq.mpr h'⟩, ?_⟩
      by_contra hn
      have hs : M ⊆ M ∩ A := fun x hx ↦ ⟨hx, Classical.byContradiction fun h ↦ hn ⟨x, hx, h⟩⟩
      exact h' (.inr ⟨hz, (star_lower hi reg p hz a.property).trans (Set.ncard_le_ncard hs)⟩)

theorem units_valid (hi : N.Independent) (reg : N.Regular) (p : N.Prescription y B) :
    N.units.Valid := by
  refine ⟨fun x hx ↦ ((unit_inj hi reg p hx).ncard_image).trans (reg.large _ hx),
    unit_size hi reg p, ?_⟩
  rintro A ⟨x, hx, ha⟩ ⟨z, hz, hb⟩
  have hs : N.split (N.majority A) :=
    ⟨⟨x, hx, (terminal_majority A hx).mpr ha⟩, ⟨z, hz, mt (terminal_majority A hz).mp hb⟩⟩
  exact (reg.cuts _ hs).trans (Set.ncard_le_ncard_of_injOn _
    (fun _ he ↦ across_of_edge hi reg p he) (cross_inj hi reg p A))

end Chvatal.V49.Ten.Network

/-!
# Realizing the chosen pairs in the network

An edge of a star is used when its terminal is chosen. A unit that
represents a single edge either chooses both its terminals or neither.
These rules leave degree zero or two at the center of each star.
-/

namespace Chvatal.V49.Ten.Network

variable {V E : Type*} {N : Network V E} {x y z : V} {e : E} {B : Set E}
    {C : V ⊕ E → Set V}

def picked (N : Network V E) (C : V ⊕ E → Set V) :=
  {e | e ∈ N.active ∧ ∃ x ∈ N.term, x ∈ N.ends e ∧ x ∈ C (N.unitOf e)}

namespace Family.Chosen

variable (q : N.units.Chosen y (N.unitOf '' B) C)
    (hi : N.Independent) (reg : N.Regular) (p : N.Prescription y B)
include q

lemma direct (e : E) : C (.inr e) ⊆ N.ends e := by
  intro x hx
  obtain ⟨_, a, ha, he⟩ := q.sub _ hx
  exact (unit_right he).1 ▸ ha.2

include hi reg

lemma picked_at (hx : x ∈ N.term) (he : e ∈ N.inc x) :
    e ∈ N.picked C ↔ x ∈ C (N.unitOf e) := by
  refine ⟨?_, fun h ↦ ⟨he.1, x, hx, he.2, h⟩⟩
  rintro ⟨_, a, ha, ha', hac⟩
  cases h : N.unitOf e with
  | inl z =>
    obtain ⟨hm, hz⟩ := (unit_left hi reg he.1).mp h
    let u : N.inc z := ⟨e, he.1, hm⟩
    have eq := (mate_eq hi reg hz u ha ha').symm.trans (mate_eq hi reg hz u hx he.2)
    rw [h] at hac
    exact eq ▸ hac
  | inr b =>
    have eq := (unit_right h).1
    rw [h] at hac
    subst b
    have hc : (C (.inr e)).ncard = 2 := (q.pair _).resolve_left
      (fun he ↦ Set.notMem_empty a (he ▸ hac))
    obtain ⟨u, v, _, hu⟩ := reg.pair e he.1
    have ht : (N.ends e).ncard ≤ (C (.inr e)).ncard := by
      rw [hu, hc]
      exact (Set.ncard_insert_le _ _).trans (by simp)
    rw [Set.eq_of_subset_of_ncard_le (q.direct e) ht (by rw [hu]; simp)]
    exact he.2

variable [Finite E]

include p in
lemma prescribed_edges : N.picked C ∩ N.inc y = B := by
  ext e
  constructor
  · rintro ⟨hs, he⟩
    obtain ⟨a, ha, eq⟩ := (q.prescribed _).mp ((q.picked_at hi reg p.terminal he).mp hs)
    exact unit_inj hi reg p p.terminal (p.allowed ha) he eq ▸ ha
  · intro he
    exact ⟨(q.picked_at hi reg p.terminal (p.allowed he)).mpr
      ((q.prescribed _).mpr ⟨e, he, rfl⟩), p.allowed he⟩

include p in
lemma cap [Finite V] (hx : x ∈ N.term) : (N.picked C ∩ N.inc x).ncard ≤ 9 := by
  refine le_trans (Set.ncard_le_ncard_of_injOn N.unitOf ?_
    ((unit_inj hi reg p hx).mono Set.inter_subset_right)) (q.bound x hx)
  exact fun _ h ↦ (q.picked_at hi reg hx h.2).mp h.1

include p in
lemma even (hz : z ∉ N.term) : Even (N.picked C ∩ N.inc z).ncard := by
  let L : Set (N.inc z) := {a | a.val ∈ N.picked C}
  have he : Subtype.val '' L = N.picked C ∩ N.inc z := by
    ext e
    exact ⟨by rintro ⟨a, h, rfl⟩; exact ⟨h, a.property⟩,
      fun h ↦ ⟨⟨e, h.2⟩, h.1, rfl⟩⟩
  have hm : mate hi reg hz '' L = C (.inl z) := by
    ext x
    constructor
    · rintro ⟨a, ha, rfl⟩
      have h := (q.picked_at hi reg (mate_term hi reg hz a) (mate_inc hi reg hz a)).mp ha
      rw [mate_unit hi reg hz a] at h
      exact h
    · intro hx
      obtain ⟨a, rfl⟩ := (mate_range hi reg hz).ge (q.sub _ hx)
      refine ⟨a, (q.picked_at hi reg (mate_term hi reg hz a) (mate_inc hi reg hz a)).mpr ?_, rfl⟩
      rw [mate_unit hi reg hz a]
      exact hx
  rw [← he, Set.ncard_image_of_injective _ Subtype.val_injective,
    ← Set.ncard_image_of_injective _ (mate_inj hi reg hz p), hm]
  rcases q.pair (.inl z) with h | h <;> simp [h]

omit [Finite E] in
lemma spoke {c : V → Bool} (hc : N.Respects (N.picked C) y c)
    (hz : z ∉ N.term) (hx : x ∈ C (.inl z)) (hne : x ≠ y) (hy : y ∈ N.term) :
    c x = c z := by
  obtain ⟨ht, a, ha, he⟩ := q.sub _ hx
  have hz' := ((unit_left hi reg ha.1).mp he).1
  let u : N.inc z := ⟨a, ha.1, hz'⟩
  have hp := (q.picked_at hi reg ht ha).mpr (he.symm ▸ hx)
  have no : y ∉ N.ends a := fun hm ↦ hne
    ((mate_eq hi reg hz u ht ha.2).symm.trans (mate_eq hi reg hz u hy hm))
  exact hc a hp no _ ha.2 _ hz'

omit [Finite E] in
include p in
lemma connected_picked [Finite V] (c : V → Bool) (hc : N.Respects (N.picked C) y c) :
    Same c (N.targets y B) := by
  have ht : Same c (N.term \ {y}) := by
    apply q.connected
    rintro (z | a) hn u hu v hv
    · have hnot : z ∉ N.term := by
        obtain ⟨_, b, hb, he⟩ := q.sub _ hu
        exact ((unit_left hi reg hb.1).mp he).2
      have h (x) (hx : x ∈ C (.inl z)) :=
        q.spoke hi reg hc hnot hx (fun eq ↦ hn (eq ▸ hx)) p.terminal
      exact (h u hu).trans (h v hv).symm
    · obtain ⟨hu', e, he, he'⟩ := q.sub _ hu
      have eq := (unit_right he').1
      subst a
      have hp := (q.picked_at hi reg hu' he).mpr (he'.symm ▸ hu)
      have no : y ∉ N.ends e := by
        intro hy
        exact hn (he' ▸ (q.picked_at hi reg p.terminal ⟨he.1, hy⟩).mp hp)
      exact hc e hp no _ (q.direct _ hu) _ (q.direct _ hv)
  have lift (z) (hz : z ∈ N.targets y B) : ∃ w ∈ N.term \ {y}, c z = c w := by
    by_cases h : z ∈ N.term
    · exact ⟨z, ⟨h, hz.1⟩, rfl⟩
    obtain ⟨a, ha, hm⟩ := hz.2.resolve_left h
    have he := (unit_left hi reg (p.allowed ha).1).mpr ⟨hm, h⟩
    have hy := (q.prescribed _).mpr (Set.mem_image_of_mem N.unitOf ha)
    rw [he] at hy
    have hcard := (q.pair (.inl z)).resolve_left (fun eq ↦ Set.notMem_empty _ (eq ▸ hy))
    obtain ⟨w, hw, hne⟩ := Set.exists_ne_of_one_lt_ncard
      (show 1 < (C (.inl z)).ncard by omega) y
    exact ⟨w, ⟨(q.sub _ hw).1, hne⟩, (q.spoke hi reg hc h hw hne p.terminal).symm⟩
  intro x hx z hz
  obtain ⟨u, hu, he⟩ := lift x hx
  obtain ⟨v, hv, he'⟩ := lift z hz
  exact he.trans ((ht _ hu _ hv).trans he'.symm)

include p in
theorem realize [Finite V] : N.Solution y B (N.picked C) :=
  ⟨fun _ h ↦ h.1, q.prescribed_edges hi reg p, fun _ ↦ q.cap hi reg p,
    fun _ ↦ q.even hi reg p, q.connected_picked hi reg p⟩

end Family.Chosen

end Chvatal.V49.Ten.Network

namespace Chvatal.V49.Ten.Network.Family

variable {V K : Type*} {M : Family V K} {y x : V} {P : Set K}

structure Request (M : Family V K) (y : V) (P : Set K) : Prop where
  terminal : y ∈ M.labels
  other : (M.labels \ {y}).Nonempty
  allowed : P ⊆ M.list y
  cap : P.ncard ≤ 9

variable [Finite K]

lemma Request.candidate (p : M.Request y P) (h : M.Valid) (k : P) :
    (M.members k.val \ {y}).Nonempty := by
  have hc := h.cuts {y} ⟨y, p.terminal, rfl⟩ p.other
  have sub : M.across {y} ⊆ M.list y := by
    rintro u ⟨⟨a, ha, he⟩, _⟩
    exact (show a = y from he) ▸ ha.2
  have he := Set.eq_of_subset_of_ncard_le sub ((h.degree _ p.terminal).trans_le hc)
  exact (show k.val ∈ M.across {y} from he.symm ▸ p.allowed k.property).2

end Chvatal.V49.Ten.Network.Family

end

/- Chvatal.V49.Ten.RequestsBase -/
section

/-!
# The projected units at a distinguished terminal

The sets P and U index the prescribed and residual units. Y records
all units incident with the removed terminal, including the prescribed
ones. A residual singleton can be kept because it crosses no partition.
In the cut around W, a unit of Y is counted as soon as it meets W.
Other units must meet W and its complement.
-/

namespace Chvatal.V49.Ten

open Finset
open scoped Classical

noncomputable section

variable {X I : Type*}

def incident (U : Finset I) (E : I → Finset X) (x : X) := U.filter fun i ↦ x ∈ E i

def meets (S W : Finset X) := ∃ x ∈ S, x ∈ W

def straddles (S W : Finset X) := meets S W ∧ ∃ x ∈ S, x ∉ W

def confined (P : Finset I) (E : I → Finset X) (W : Finset X) :=
  P.filter fun i ↦ E i ⊆ W

def triples (P : Finset I) (E : I → Finset X) := P.filter fun i ↦ (E i).card = 2

def assigned {P : Finset I} (a : ↥P → X) (x : X) :=
  (univ.filter fun i ↦ a i = x).card

structure Projected (P U Y : Finset I) (E : I → Finset X) : Prop where
  disjoint : Disjoint P U
  small : P.card ≤ 9
  prescribed : P ⊆ Y
  all : Y ⊆ P ∪ U
  ten : Y.card = 10
  choices : ∀ i ∈ P, 1 ≤ (E i).card ∧ (E i).card ≤ 2
  size : ∀ i ∈ U, (E i).card ≤ 3
  incidence : ∀ x, (incident P E x).card + (incident U E x).card ≤ 10
  cut : ∀ W : Finset X, W.Nonempty →
    10 ≤ (Y.filter fun i ↦ meets (E i) W).card +
      ((U \ Y).filter fun i ↦ straddles (E i) W).card

variable {P U Y : Finset I} {E : I → Finset X}

lemma incident_count (T : Finset I) (E : I → Finset X) (W : Finset X) :
    ∑ x ∈ W, (incident T E x).card = ∑ i ∈ T, (E i ∩ W).card := by
  have he (i : I) : E i ∩ W = W.filter fun x ↦ x ∈ E i := by
    ext x; simp [and_comm]
  simp only [incident,he,card_filter]
  rw [sum_comm]

lemma assigned_le {a : ↥P → X} (ha : ∀ i, a i ∈ E i.val) (x : X) :
    assigned a x ≤ (incident P E x).card := by
  apply card_le_card_of_injOn Subtype.val
  · intro i hi
    exact mem_filter.mpr ⟨i.property,(mem_filter.mp hi).2 ▸ ha i⟩
  · exact Subtype.val_injective.injOn

namespace Projected

variable (d : Projected P U Y E)

include d in
lemma triple_bound : (triples P E).card ≤ 9 :=
  (card_le_card (filter_subset _ _)).trans d.small

include d in
lemma counts (W : Finset X) :
    (∑ i ∈ P, (E i ∩ W).card) + (∑ i ∈ U, (E i ∩ W).card) ≤ 10*W.card := by
  rw [← incident_count,← incident_count,← sum_add_distrib]
  exact (sum_le_sum (fun x _ ↦ d.incidence x)).trans_eq (by simp [mul_comm])

include d in
lemma request_budget [Fintype X] (W : Finset X) (hw : W.card < Fintype.card X) :
    ∑ i ∈ confined P E W, ((E i).card + 1) ≤ 10*W.card := by
  let B := confined P E W
  let A := Y.filter fun i ↦ meets (E i) Wᶜ
  let C := (U \ Y).filter fun i ↦ straddles (E i) Wᶜ
  have hn : (Wᶜ).Nonempty := by
    rw [← card_pos,card_compl]
    omega
  have hcut : 10 ≤ A.card + C.card := d.cut _ hn
  have hd : Disjoint B A := by
    refine disjoint_left.mpr ?_
    intro i hi hj
    obtain ⟨x,hx,hx'⟩ := (mem_filter.mp hj).2
    exact mem_compl.mp hx' ((mem_filter.mp hi).2 hx)
  have hc : B.card + A.card ≤ 10 := by
    rw [← card_union_of_disjoint hd,← d.ten]
    exact card_le_card (union_subset ((filter_subset _ _).trans d.prescribed) (filter_subset _ _))
  have hb : ∑ i ∈ B, (E i).card ≤ ∑ i ∈ P, (E i ∩ W).card := by
    have hh : ∑ i ∈ B, (E i).card = ∑ i ∈ B, (E i ∩ W).card := by
      exact sum_congr rfl fun i hi ↦ by rw [inter_eq_left.mpr (mem_filter.mp hi).2]
    rw [hh]
    exact sum_le_sum_of_subset (filter_subset _ _)
  have hu : C.card ≤ ∑ i ∈ U, (E i ∩ W).card := by
    have hh : ∑ _ ∈ C, 1 ≤ ∑ i ∈ C, (E i ∩ W).card := by
      refine sum_le_sum ?_
      intro i hi
      obtain ⟨x,hx,hx'⟩ := (mem_filter.mp hi).2.2
      exact card_pos.mpr ⟨x,mem_inter.mpr ⟨hx,by simpa using hx'⟩⟩
    simpa using hh.trans (sum_le_sum_of_subset (show C ⊆ U from
      (filter_subset _ _).trans sdiff_subset))
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one]
  exact (Nat.add_le_add hb ((show B.card ≤ C.card by omega).trans hu)).trans (d.counts W)

end Projected

end

end Chvatal.V49.Ten

end

/- Chvatal.V49.Ten.Projection -/
section

/-!
# Removing the distinguished terminal

Use the other labels as a subtype. A unit containing the removed
terminal crosses a cut around a set of these labels if it meets the
set. Every other crossing unit must straddle the cut within the subtype.
-/

namespace Chvatal.V49.Ten.Network.Family

open Finset
open scoped Classical

noncomputable section

variable {V K : Type*} [Fintype V] [Fintype K] {M : Family V K} {y : V} {P : Set K}

abbrev Remaining (M : Family V K) (y : V) := ↥(M.labels \ {y})

def options (M : Family V K) (y : V) (k : K) : Finset (M.Remaining y) :=
  univ.filter fun x ↦ k ∈ M.list x.val

omit [Fintype K] in
lemma option_iff {k : K} {x : M.Remaining y} :
    x ∈ M.options y k ↔ k ∈ M.list x.val := by simp [options]

omit [Fintype K] in
lemma size_options (k : K) : (M.options y k).card ≤ (M.members k \ {y}).ncard := by
  rw [← Set.ncard_coe_finset]
  apply Set.ncard_le_ncard_of_injOn Subtype.val _ Subtype.val_injective.injOn
  intro x hx
  exact ⟨⟨x.property.1,option_iff.mp hx⟩,x.property.2⟩

lemma incident_iff {X I : Type*} {U : Finset I} {E : I → Finset X} {x : X} {i : I} :
    i ∈ incident U E x ↔ i ∈ U ∧ x ∈ E i := mem_filter

lemma Request.project (p : M.Request y P) (h : M.Valid) :
    Projected P.toFinset (univ \ P.toFinset) (M.list y).toFinset (M.options y) := by
  have hp (k) : k ∈ P.toFinset ↔ k ∈ P := Set.mem_toFinset
  have hy (k) : k ∈ (M.list y).toFinset ↔ k ∈ M.list y := Set.mem_toFinset
  refine ⟨disjoint_left.mpr (fun _ hk h' ↦ (mem_sdiff.mp h').2 hk),?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [← Set.ncard_coe_finset,Set.coe_toFinset]; exact p.cap
  · exact fun k hk ↦ (hy k).mpr (p.allowed ((hp k).mp hk))
  · intro k _
    by_cases hk : k ∈ P.toFinset
    · exact mem_union_left _ hk
    · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_univ _,hk⟩)
  · rw [← Set.ncard_coe_finset,Set.coe_toFinset]; exact h.degree _ p.terminal
  · intro k hk
    have hk' := (hp k).mp hk
    obtain ⟨x,hx,hn⟩ := p.candidate h ⟨k,hk'⟩
    refine ⟨card_pos.mpr ⟨⟨x,hx.1,hn⟩,option_iff.mpr hx.2⟩,?_⟩
    have hs : ({y} : Set V) ⊆ M.members k := Set.singleton_subset_iff.mpr
      ⟨p.terminal,p.allowed hk'⟩
    have he := Set.ncard_sdiff_add_ncard_of_subset hs
    rw [Set.ncard_singleton] at he
    exact (size_options k).trans (by have := h.size k; omega)
  · intro k _
    exact (size_options k).trans ((Set.ncard_le_ncard Set.sdiff_subset).trans (h.size k))
  · intro x
    have hd : Disjoint (incident P.toFinset (M.options y) x)
        (incident (univ \ P.toFinset) (M.options y) x) :=
      disjoint_left.mpr fun _ h₁ h₂ ↦ (mem_sdiff.mp (incident_iff.mp h₂).1).2 (incident_iff.mp h₁).1
    rw [← card_union_of_disjoint hd,← h.degree _ x.property.1,← Set.coe_toFinset (M.list x.val),Set.ncard_coe_finset]
    refine card_le_card ?_
    intro k hk
    apply Set.mem_toFinset.mpr
    rcases mem_union.mp hk with h₁|h₂
    · exact option_iff.mp (incident_iff.mp h₁).2
    · exact option_iff.mp (incident_iff.mp h₂).2
  · intro W hw
    let A : Set V := Subtype.val '' (↑W : Set (M.Remaining y))
    obtain ⟨z,hz⟩ := hw
    have hn : y ∉ A := by
      rintro ⟨x,_,hx⟩
      exact x.property.2 hx
    refine (h.cuts A ⟨z.val,z.property.1,z,hz,rfl⟩ ⟨y,p.terminal,hn⟩).trans ?_
    rw [← Set.coe_toFinset (M.across A),Set.ncard_coe_finset]
    refine le_trans (card_le_card ?_) (card_union_le _ _)
    intro k hk
    obtain ⟨⟨_,hx,⟨x,hxW,rfl⟩⟩,u,hu,hu'⟩ := Set.mem_toFinset.mp hk
    have hit : meets (M.options y k) W := ⟨x,option_iff.mpr hx.2,hxW⟩
    by_cases hky : k ∈ M.list y
    · exact mem_union_left _ (mem_filter.mpr ⟨(hy k).mpr hky,hit⟩)
    have hne : u ≠ y := fun he ↦ hky (he ▸ hu.2)
    have hres : k ∈ univ \ P.toFinset :=
      mem_sdiff.mpr ⟨mem_univ _,fun hh ↦ hky (p.allowed ((hp k).mp hh))⟩
    let b : M.Remaining y := ⟨u,hu.1,hne⟩
    exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hres,mt (hy k).mp hky⟩,
      hit,b,option_iff.mpr hu.2,fun hb ↦ hu' ⟨b,hb,rfl⟩⟩)

end

end Chvatal.V49.Ten.Network.Family

end

/- Chvatal.V49.Ten.Partitions -/
section

/-!
# Partition constraints for the ten-tree connector

A finer partition is a smaller setoid. Intersections of parts are
therefore represented by the infimum. The indices distinguish units
with identical terminal sets.
-/

namespace Chvatal.V49.Ten

open Finset
open scoped Classical

noncomputable section

variable {X I : Type*} {R S : Setoid X} {U : Finset I} {E : I → Finset X} {i : I}

def parts (R : Setoid X) : ℕ := Nat.card (Quotient R)

def cross (E : I → Finset X) (i : I) (R : Setoid X) :=
  ∃ x ∈ E i, ∃ y ∈ E i, ¬ R.r x y

def delta (U : Finset I) (E : I → Finset X) (R : Setoid X) :=
  U.filter fun i ↦ cross E i R

def weight (U : Finset I) (E : I → Finset X) (w : I → ℝ) (R : Setoid X) :=
  ∑ i ∈ delta U E R, w i

def Valid (U : Finset I) (E : I → Finset X) (w : I → ℝ) :=
  ∀ R, (parts R : ℝ) - 1 ≤ weight U E w R

def Tight (U : Finset I) (E : I → Finset X) (w : I → ℝ) (R : Setoid X) :=
  weight U E w R = (parts R : ℝ) - 1

lemma mem_delta : i ∈ delta U E R ↔ i ∈ U ∧ cross E i R := mem_filter

lemma cross_anti (h : R ≤ S) (hs : cross E i S) : cross E i R := by
  obtain ⟨x,hx,y,hy,hn⟩ := hs
  exact ⟨x,hx,y,hy,fun hh ↦ hn (h hh)⟩

lemma delta_anti (h : R ≤ S) : delta U E S ⊆ delta U E R := by
  intro i hi
  exact mem_delta.mpr ((mem_delta.mp hi).imp_right (cross_anti h))

lemma cross_inf : cross E i (R ⊓ S) ↔ cross E i R ∨ cross E i S := by
  constructor
  · rintro ⟨x,hx,y,hy,hn⟩
    by_cases h : R.r x y
    · exact .inr ⟨x,hx,y,hy,fun hh ↦ hn ⟨h,hh⟩⟩
    · exact .inl ⟨x,hx,y,hy,h⟩
  · exact fun h ↦ h.elim (cross_anti inf_le_left) (cross_anti inf_le_right)

lemma delta_top (U : Finset I) (E : I → Finset X) : delta U E ⊤ = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro i hi
  obtain ⟨_,x,_,y,_,hn⟩ := mem_delta.mp hi
  exact hn trivial

variable [Fintype X]

lemma parts_card (R : Setoid X) : parts R = Fintype.card (Quotient R) :=
  Nat.card_eq_fintype_card

lemma parts_anti (h : R ≤ S) : parts S ≤ parts R := by
  rw [parts_card,parts_card]
  apply Fintype.card_le_of_surjective (Setoid.map_of_le h)
  intro q
  obtain ⟨x,rfl⟩ := Quotient.exists_rep q
  exact ⟨Quotient.mk R x,rfl⟩

lemma parts_strict (h : R < S) : parts S < parts R := by
  refine lt_of_le_of_ne (parts_anti h.le) ?_
  intro he
  rw [parts_card,parts_card] at he
  have hs : Function.Surjective (Setoid.map_of_le h.le) := by
    intro q
    obtain ⟨x,rfl⟩ := Quotient.exists_rep q
    exact ⟨Quotient.mk R x,rfl⟩
  have hi := ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨hs,he.symm⟩).1
  apply h.not_ge
  intro x y he'
  exact Quotient.eq.mp (hi (Quotient.eq.mpr he'))

variable [Nonempty X]

lemma parts_pos (R : Setoid X) : 0 < parts R := by
  rw [parts_card]
  exact Fintype.card_pos_iff.mpr ⟨Quotient.mk R (Classical.arbitrary X)⟩

lemma parts_top : parts (⊤ : Setoid X) = 1 := by
  rw [parts_card,Fintype.card_eq_one_iff]
  refine ⟨Quotient.mk _ (Classical.arbitrary X),?_⟩
  intro q
  obtain ⟨x,rfl⟩ := Quotient.exists_rep q
  exact Quotient.sound trivial

lemma tight_top (U : Finset I) (E : I → Finset X) (w : I → ℝ) : Tight U E w ⊤ := by
  simp [Tight,weight,delta_top,parts_top]

end

end Chvatal.V49.Ten

end

/- Chvatal.V49.Ten.Pairs -/
section

/-!
# Choosing at most one pair in each retained unit

Make all pairs of distinct members of each unit available. Two different
pairs conflict exactly when their units agree. After deleting the pairs
in any collection of conflicts and their neighbors, each unit crossing
the partition into components was lost to one of those conflicts.
The partition inequality therefore gives the required deletion bound.
-/

namespace Chvatal.V49.Ten

open Finset
open scoped Classical

noncomputable section

namespace Pairs

variable {X I : Type*}

abbrev Edge (J : Finset I) (E : I → Finset X) :=
  {e : I × X × X // e.1 ∈ J ∧ e.2.1 ∈ E e.1 ∧ e.2.2 ∈ E e.1 ∧ e.2.1 ≠ e.2.2}

def graph (J : Finset I) (E : I → Finset X) : Conflict.Multigraph X (Edge J E) :=
  ⟨fun e ↦ e.val.2.1,fun e ↦ e.val.2.2⟩

def conflicts (J : Finset I) (E : I → Finset X) : Conflict.Conflicts (Edge J E) where
  rel e f := e ≠ f ∧ e.val.1 = f.val.1
  symm := fun h ↦ ⟨h.1.symm,h.2.symm⟩
  irrefl := fun _ h ↦ h.1 rfl

variable {J : Finset I} {E : I → Finset X} [Fintype X] [Fintype I]

omit [Fintype I] in
lemma count (bound : ∀ R, parts R ≤ (delta J E R).card + 1)
    (A : Finset (Edge J E)) (D : Finset I)
    (keep : ∀ e : Edge J E, e.val.1 ∉ D → e ∈ A) :
    (graph J E).count A ≤ D.card + 1 := by
  let R := (graph J E).connected A
  have sub : delta J E R ⊆ D := by
    intro i hi
    obtain ⟨h,x,hx,y,hy,hn⟩ := mem_delta.mp hi
    let e : Edge J E := ⟨(i,x,y),h,hx,hy,fun eq : x = y ↦ hn (eq ▸ R.refl x)⟩
    by_contra hd
    exact hn (Conflict.Multigraph.Linked.edge (keep e hd))
  have he : (graph J E).count A = parts R := by
    unfold parts
    rw [Nat.card_eq_fintype_card]
    rfl
  rw [he]
  exact (bound R).trans (Nat.add_le_add_right (card_le_card sub) 1)

lemma forest [Nonempty X] (bound : ∀ R, parts R ≤ (delta J E R).card + 1) :
    ∃ B, (graph J E).IsSpanningForest B ∧ (conflicts J E).Free B := by
  apply (graph J E).exists_conflict_free_spanning_forest
  intro H hH
  let D := H.image fun p ↦ p.1.val.1
  have keep (e : Edge J E) (he : e.val.1 ∉ D) : e ∈ (conflicts J E).remaining H := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro p hp
    have ne : e.val.1 ≠ p.1.val.1 := fun eq ↦ he (mem_image.mpr ⟨p,hp,eq.symm⟩)
    have ne' : e.val.1 ≠ p.2.val.1 := fun eq ↦ ne (eq.trans (hH p hp).1.2.symm)
    exact ⟨fun eq ↦ ne (congrArg (fun z ↦ z.val.1) eq),fun h ↦ ne h.2,
      fun eq ↦ ne' (congrArg (fun z ↦ z.val.1) eq),fun h ↦ ne' h.2⟩
  have hc := count bound _ D keep
  have hd : D.card ≤ H.card := card_image_le
  have hp : 0 < (graph J E).count univ :=
    Fintype.card_pos_iff.mpr ⟨(graph J E).comp univ (Classical.arbitrary X)⟩
  omega

lemma linked (bound : ∀ R, parts R ≤ (delta J E R).card + 1) (x y : X) :
    (graph J E).Linked univ x y := by
  have hc : (graph J E).count univ ≤ 1 := count bound _ ∅ (fun e _ ↦ mem_univ e)
  have : Subsingleton ((graph J E).Components univ) :=
    Fintype.card_le_one_iff_subsingleton.mp hc
  exact (graph J E).comp_eq.mp (Subsingleton.elim _ _)

end Pairs

open Pairs

variable {X I : Type*} [Fintype X] [Fintype I] [Nonempty X] {J : Finset I} {E : I → Finset X}

theorem pairs (bound : ∀ R, parts R ≤ (delta J E R).card + 1) :
    ∃ C : I → Set X, (∀ i, ∀ x ∈ C i, i ∈ J ∧ x ∈ E i) ∧
      (∀ i, C i = ∅ ∨ (C i).ncard = 2) ∧
      ∀ c : X → Bool, (∀ i, ∀ x ∈ C i, ∀ y ∈ C i, c x = c y) → ∀ x y, c x = c y := by
  obtain ⟨B,hB,hfree⟩ := forest bound
  let C (i : I) := {x | ∃ e ∈ B, e.val.1 = i ∧ x ∈ ({e.val.2.1,e.val.2.2} : Set X)}
  refine ⟨C,?_,?_,?_⟩
  · rintro i x ⟨e,_,rfl,hx⟩
    exact ⟨e.property.1,(show ({e.val.2.1,e.val.2.2} : Set X) ⊆ ↑(E e.val.1) by
      rintro _ (rfl|rfl)
      · exact e.property.2.1
      · exact e.property.2.2.1) hx⟩
  · intro i
    rcases (C i).eq_empty_or_nonempty with h|⟨x,e,he,rfl,_⟩
    · exact .inl h
    have eq : C e.val.1 = {e.val.2.1,e.val.2.2} := by
      ext z
      refine ⟨?_,fun hz ↦ ⟨e,he,rfl,hz⟩⟩
      rintro ⟨f,hf,hk,hz⟩
      have hh : f = e := Classical.byContradiction fun hn ↦ hfree _ hf _ he ⟨hn,hk⟩
      exact hh ▸ hz
    exact .inr (eq.symm ▸ Set.ncard_pair e.property.2.2.2)
  · intro c hc x y
    exact (hB.spans (linked bound x y)).map_eq c (fun e he ↦
      hc e.val.1 _ ⟨e,he,rfl,.inl rfl⟩ _ ⟨e,he,rfl,.inr rfl⟩)

end

end Chvatal.V49.Ten

end

/- Chvatal.V49.Ten.Lift -/
section

/-!
# Restoring the distinguished terminal

Use one prescribed pair for each of the requests, and a connected
choice from the remaining units. A label pays for its assigned pairs
and at most one pair from each retained unit incident with it.
-/

namespace Chvatal.V49.Ten

open Finset
open scoped Classical

noncomputable section

variable {X I : Type*}

def Allocated (P U : Finset I) (E : I → Finset X) : Prop :=
  ∃ (a : ↥P → X) (J : Finset I), (∀ i, a i ∈ E i.val) ∧ J ⊆ U ∧
    (∀ R, parts R ≤ (delta J E R).card + 1) ∧
    ∀ x, (incident J E x).card + assigned a x ≤ 9

lemma assigned_count {P : Finset I} (a : ↥P → X) (x : X) :
    {i | a i = x}.ncard = assigned a x := by
  unfold assigned
  rw [← Set.ncard_coe_finset]
  congr 1
  ext i
  simp

namespace Network.Family

variable {V K : Type*} [Fintype V] [Fintype K] {M : Family V K} {y : V} {P : Set K}

theorem Request.lift (p : M.Request y P)
    (sel : Allocated P.toFinset (univ \ P.toFinset) (M.options y)) :
    ∃ D, M.Chosen y P D := by
  have : Nonempty (M.Remaining y) := p.other.to_subtype
  obtain ⟨a,J,ha,hJ,hbound,hd⟩ := sel
  obtain ⟨C,hC,hpair,hconn⟩ := pairs hbound
  let D (k : K) := if hk : k ∈ P.toFinset then ({y,(a ⟨k,hk⟩).val} : Set V)
    else Subtype.val '' C k
  have hp (k) : k ∈ P.toFinset ↔ k ∈ P := Set.mem_toFinset
  have use (k : K) : y ∈ D k ↔ k ∈ P := by
    by_cases hk : k ∈ P.toFinset
    · simp [D,(hp k).mp hk]
    rw [show D k = Subtype.val '' C k from dite_eq_right hk,← hp k]
    exact iff_of_false (by rintro ⟨x,_,he⟩; exact x.property.2 he) hk
  refine ⟨D,?_,?_,use,?_,?_⟩
  · intro k
    unfold D
    split
    · rename_i hk
      rintro x (rfl|rfl)
      · exact ⟨p.terminal,p.allowed ((hp k).mp hk)⟩
      · exact ⟨(a ⟨k,hk⟩).property.1,option_iff.mp (ha ⟨k,hk⟩)⟩
    · rintro x ⟨b,hb,rfl⟩
      exact ⟨b.property.1,option_iff.mp (hC k b hb).2⟩
  · intro k
    unfold D
    split
    · rename_i hk
      have hn : (a ⟨k,hk⟩).val ≠ y := (a ⟨k,hk⟩).property.2
      exact .inr (Set.ncard_pair hn.symm)
    · rcases hpair k with he|he
      · left; simp [he]
      · right; rwa [Set.ncard_image_of_injective _ Subtype.val_injective]
  · intro x hx
    by_cases hxy : x = y
    · subst x
      rw [show {k | y ∈ D k} = P from Set.ext use]
      exact p.cap
    let b : M.Remaining y := ⟨x,hx,hxy⟩
    have sub : {k | x ∈ D k} ⊆ (↑(incident J (M.options y) b) : Set K) ∪
        Subtype.val '' {k | a k = b} := by
      intro k hk
      change x ∈ D k at hk
      unfold D at hk
      split at hk
      · rename_i hi
        exact .inr ⟨⟨k,hi⟩,Subtype.ext (Eq.symm (Or.resolve_left hk hxy)),rfl⟩
      · obtain ⟨z,hz,he⟩ := hk
        have eq : z = b := Subtype.ext he
        exact .inl (incident_iff.mpr (hC k b (eq ▸ hz)))
    refine (Set.ncard_le_ncard sub).trans ((Set.ncard_union_le _ _).trans ?_)
    rw [Set.ncard_coe_finset,Set.ncard_image_of_injective _ Subtype.val_injective,
      assigned_count]
    exact hd b
  · intro c hc x hx z hz
    refine hconn (fun b ↦ c b.val) ?_ ⟨x,hx⟩ ⟨z,hz⟩
    intro k b hb d hd
    have hk : k ∉ P.toFinset := (mem_sdiff.mp (hJ (hC k b hb).1)).2
    have hh := hc k (mt (use k).mp (mt (hp k).mpr hk))
    rw [show D k = Subtype.val '' C k from dite_eq_right hk] at hh
    exact hh _ ⟨b,hb,rfl⟩ _ ⟨d,hd,rfl⟩

end Network.Family

end

end Chvatal.V49.Ten

end

/- Chvatal.V49.Ten.RequestsCount -/
section

/-!
# Hall inequalities for the prescribed units

A confined request uses one incidence at the deleted terminal and
one or two incidences in W. For a two-element W the confined triples
meet both its terminals. This gives extra capacity precisely when
seven requests might otherwise exceed the two capacities of three.
-/

namespace Chvatal.V49.Ten

open Finset
open scoped Classical

noncomputable section

variable {X I : Type*} [Fintype X] {P U Y : Finset I} {E : I → Finset X}

def allowance (P : Finset I) (E : I → Finset X) (x : X) :=
  if Fintype.card X ≤ 2 ∨ (triples P E).card ≤ 4 then 5
  else if 8 ≤ (triples P E).card ∧ (incident P E x).card ≤ 4 then 3 else 4

lemma total_allowance (W : Finset X) (n : ℕ) (h : ∀ x ∈ W, n ≤ allowance P E x) :
    n*W.card ≤ ∑ x ∈ W, allowance P E x := by
  simpa [mul_comm] using sum_le_sum h

namespace Projected

variable (d : Projected P U Y E)

include d in
lemma request_bounds (W : Finset X) (hw : W.card < Fintype.card X) :
    let B := confined P E W
    2*B.card + (triples B E).card ≤ 10*W.card ∧
    B.card + (triples P E).card ≤ 9 + (triples B E).card := by
  let B := confined P E W
  have hb : B ⊆ P := filter_subset _ _
  have he : ∑ i ∈ B, ((E i).card + 1) =
      ∑ i ∈ B, (2 + if (E i).card = 2 then 1 else 0) := by
    refine sum_congr rfl ?_
    intro i hi
    have := d.choices i (hb hi)
    split <;> omega
  have hi : B ∩ triples P E = triples B E := by
    ext i
    simp only [mem_inter,triples,mem_filter]
    exact ⟨fun h ↦ ⟨h.1,h.2.2⟩,fun h ↦ ⟨h.1,hb h.1,h.2⟩⟩
  have hc := (card_le_card (union_subset hb (show triples P E ⊆ P from
    filter_subset _ _))).trans d.small
  have hu := card_union_add_card_inter B (triples P E)
  rw [hi] at hu
  have ht := d.request_budget W hw
  change ∑ i ∈ B, ((E i).card + 1) ≤ _ at ht
  rw [he,sum_add_distrib,sum_const,smul_eq_mul,← card_filter,mul_comm _ 2] at ht
  exact ⟨ht,hu.symm.le.trans (Nat.add_le_add hc le_rfl)⟩

omit [Fintype X] in
lemma confined_triples {W : Finset X} (hw : W.card ≤ 2) (x : X) (hx : x ∈ W) :
    (triples (confined P E W) E).card ≤ (incident P E x).card := by
  apply card_le_card
  intro i hi
  obtain ⟨hi,he⟩ := mem_filter.mp hi
  obtain ⟨hp,hs⟩ := mem_filter.mp hi
  have hh : E i = W := eq_of_subset_of_card_le hs (hw.trans_eq he.symm)
  exact mem_filter.mpr ⟨hp,hh.symm ▸ hx⟩

include d in
lemma hall (hX : 2 ≤ Fintype.card X) (W : Finset X) :
    (confined P E W).card ≤ ∑ x ∈ W, allowance P E x := by
  have hs : (confined P E W).card ≤ 9 :=
    (card_le_card (filter_subset _ _)).trans d.small
  have h₃ : 3*W.card ≤ ∑ x ∈ W, allowance P E x := by
    exact total_allowance _ _ fun x _ ↦ by unfold allowance; split_ifs <;> decide
  by_cases hw : 3 ≤ W.card
  · omega
  by_cases hf : Fintype.card X ≤ 2 ∨ (triples P E).card ≤ 4
  · have h₅ : 5*W.card ≤ ∑ x ∈ W, allowance P E x :=
      total_allowance _ _ fun x _ ↦ by simp [allowance,hf]
    by_cases h : 2 ≤ W.card
    · omega
    have hh := (d.request_bounds W (by omega)).1
    omega
  have hh := d.request_bounds W (by omega)
  dsimp only at hh
  by_cases h : W.card ≤ 1
  · have ht : (triples (confined P E W) E).card = 0 := by
      apply card_eq_zero.mpr
      refine eq_empty_iff_forall_notMem.mpr ?_
      intro i hi
      obtain ⟨hi,he⟩ := mem_filter.mp hi
      have := card_le_card (mem_filter.mp hi).2
      omega
    by_cases h' : (triples P E).card ≤ 7
    · have h₄ : 4*W.card ≤ ∑ x ∈ W, allowance P E x :=
        total_allowance _ _ fun x _ ↦ by unfold allowance; split_ifs <;> omega
      omega
    omega
  by_cases he : (confined P E W).card ≤ 6
  · omega
  have h₄ : 4*W.card ≤ ∑ x ∈ W, allowance P E x := by
    refine total_allowance _ _ ?_
    intro x hx
    have ht := confined_triples (P := P) (E := E) (by omega : W.card ≤ 2) x hx
    unfold allowance
    split_ifs <;> omega
  omega

end Projected

end

end Chvatal.V49.Ten

end

/- Chvatal.V49.Ten.Requests -/
section

/-!
# Allocating the prescribed pairs

Replace each possible terminal by as many copies as its allowance.
Hall's theorem for these copies chooses distinct slots. Forgetting the
copy index gives an allocation within every terminal allowance.
-/

namespace Chvatal.V49.Ten

open Finset
open scoped Classical

noncomputable section

variable {X I : Type*} [Fintype X] {P U Y : Finset I} {E : I → Finset X}

theorem Projected.allocate (d : Projected P U Y E) (hX : 2 ≤ Fintype.card X) :
    ∃ a : ↥P → X, (∀ i, a i ∈ E i.val) ∧ ∀ x, assigned a x ≤ allowance P E x := by
  let slots (x : X) := range (allowance P E x)
  let offers (i : ↥P) := (E i.val).sigma (α := fun _ ↦ ℕ) slots
  have hall (B : Finset ↥P) : B.card ≤ (B.biUnion offers).card := by
    let W := B.biUnion fun i ↦ E i.val
    have hc : B.card ≤ (confined P E W).card := by
      apply card_le_card_of_injOn Subtype.val
      · intro i hi
        exact mem_filter.mpr ⟨i.property,fun _ hx ↦ mem_biUnion.mpr ⟨i,hi,hx⟩⟩
      · exact Subtype.val_injective.injOn
    have he : B.biUnion offers = W.sigma (α := fun _ ↦ ℕ) slots := by
      ext z
      simp only [offers,W,mem_biUnion,mem_sigma]
      constructor
      · rintro ⟨i,hi,hx,hs⟩
        exact ⟨⟨i,hi,hx⟩,hs⟩
      · rintro ⟨⟨i,hi,hx⟩,hs⟩
        exact ⟨i,hi,hx,hs⟩
    rw [he,card_sigma]
    simpa [slots] using hc.trans (d.hall hX W)
  obtain ⟨g,hi,hg⟩ := (all_card_le_biUnion_card_iff_existsInjective' offers).mp hall
  refine ⟨fun i ↦ (g i).1,fun i ↦ (mem_sigma.mp (hg i)).1,?_⟩
  intro x
  rw [← card_range (allowance P E x)]
  apply card_le_card_of_injOn (fun i ↦ (g i).2)
  · intro i h
    have he : (g i).1 = x := (mem_filter.mp h).2
    exact he ▸ (mem_sigma.mp (hg i)).2
  · intro i hi' j hj' he
    apply hi
    have hh : (g i).1 = (g j).1 := (mem_filter.mp hi').2.trans (mem_filter.mp hj').2.symm
    exact Sigma.ext hh (heq_of_eq he)

end

end Chvatal.V49.Ten

end

/- Chvatal.V49.Ten.WeightsCount -/
section

/-!
# Counting crossing units

For a fixed partition, charge a prescribed unit once for every part
it meets. Charge an unprescribed unit at the removed terminal only
if it stays within a single part. All other contributions are paid by
residual units crossing this partition. Each meets at most three parts.
-/

namespace Chvatal.V49.Ten

open Finset
open scoped Classical

noncomputable section

variable {X I : Type*} [Fintype X] {P U Y : Finset I} {E : I → Finset X}

def cell (R : Setoid X) (q : Quotient R) := univ.filter fun x ↦ Quotient.mk R x = q

def trace (R : Setoid X) (S : Finset X) := S.image (Quotient.mk R)

lemma trace_sum (R : Setoid X) (E : I → Finset X) (A : Finset I) :
    ∑ q, (A.filter fun i ↦ meets (E i) (cell R q)).card =
      ∑ i ∈ A, (trace R (E i)).card := by
  have he (q : Quotient R) (i : I) : meets (E i) (cell R q) ↔ q ∈ trace R (E i) := by
    simp [meets,cell,trace]
  simp only [card_filter,he]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro i _
  rw [← card_filter]
  congr 1
  ext q; simp

lemma cell_cross (R : Setoid X) (q : Quotient R) (i : I)
    (h : straddles (E i) (cell R q)) : cross E i R := by
  obtain ⟨⟨x,hx,hx'⟩,y,hy,hy'⟩ := h
  refine ⟨x,hx,y,hy,fun hh ↦ hy' ?_⟩
  exact mem_filter.mpr ⟨mem_univ _,(Quotient.sound hh).symm.trans (mem_filter.mp hx').2⟩

omit [Fintype X] in
lemma trace_single (R : Setoid X) (i : I) (h : ¬cross E i R) : (trace R (E i)).card ≤ 1 := by
  apply card_le_one.mpr
  intro q hq q' hq'
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hq
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hq'
  exact Quotient.sound (Classical.byContradiction fun hn ↦ h ⟨x,hx,y,hy,hn⟩)

def charged (P Y : Finset I) (E : I → Finset X) (R : Setoid X) :=
  Y.filter fun i ↦ i ∈ P ∨ ¬cross E i R

namespace Projected

variable (d : Projected P U Y E)

include d in
lemma charge_cell (R : Setoid X) (q : Quotient R) :
    10 ≤ ((charged P Y E R).filter fun i ↦ meets (E i) (cell R q)).card +
      ((delta U E R).filter fun i ↦ meets (E i) (cell R q)).card := by
  have hn : (cell R q).Nonempty := by
    obtain ⟨x,hx⟩ := Quotient.exists_rep q
    exact ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  refine (d.cut _ hn).trans ?_
  have hd : Disjoint (Y.filter fun i ↦ meets (E i) (cell R q))
      ((U \ Y).filter fun i ↦ straddles (E i) (cell R q)) := by
    exact disjoint_left.mpr fun _ h h' ↦ (mem_sdiff.mp (mem_filter.mp h').1).2 (mem_filter.mp h).1
  rw [← card_union_of_disjoint hd]
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro i hi
  rcases mem_union.mp hi with h|h
  · obtain ⟨hy,hm⟩ := mem_filter.mp h
    by_cases hc : i ∈ P ∨ ¬cross E i R
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hy,hc⟩,hm⟩)
    have hc : i ∉ P ∧ cross E i R := by simpa using hc
    exact mem_union_right _ (mem_filter.mpr
      ⟨mem_delta.mpr ⟨(mem_union.mp (d.all hy)).resolve_left hc.1,hc.2⟩,hm⟩)
  · obtain ⟨hi,hs⟩ := mem_filter.mp h
    exact mem_union_right _ (mem_filter.mpr
      ⟨mem_delta.mpr ⟨(mem_sdiff.mp hi).1,cell_cross R q i hs⟩,hs.1⟩)

include d in
omit [Fintype X] in
lemma charge_sum (R : Setoid X) :
    ∑ i ∈ charged P Y E R, (trace R (E i)).card ≤ 10 + (triples P E).card := by
  let A := charged P Y E R
  have hh (i : I) (hi : i ∈ A) :
      (trace R (E i)).card ≤ 1 + if i ∈ triples P E then 1 else 0 := by
    rcases (mem_filter.mp hi).2 with hp|hn
    · refine (card_image_le).trans ?_
      have hc := d.choices i hp
      by_cases he : (E i).card = 2
      · simp [triples,hp,he]
      · simp [triples,he]; omega
    · exact (trace_single R i hn).trans (Nat.le_add_right _ _)
  refine (sum_le_sum hh).trans ?_
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,← card_filter]
  exact Nat.add_le_add ((card_le_card (filter_subset _ _)).trans_eq d.ten)
    (card_le_card (fun _ hi ↦ (mem_filter.mp hi).2))

include d in
lemma partition (R : Setoid X) :
    10*parts R ≤ 10 + (triples P E).card + min (parts R) 3 * (delta U E R).card := by
  have hs := sum_le_sum (s := univ) (fun q _ ↦ d.charge_cell R q)
  rw [sum_const,card_univ,smul_eq_mul,← parts_card,mul_comm,sum_add_distrib,
    trace_sum,trace_sum] at hs
  refine hs.trans (Nat.add_le_add (d.charge_sum R) ?_)
  have hh (i : I) (hi : i ∈ delta U E R) :
      (trace R (E i)).card ≤ min (parts R) 3 := by
    refine le_min ?_ (card_image_le.trans (d.size i (mem_delta.mp hi).1))
    rw [parts_card]
    exact card_le_univ _
  exact (sum_le_sum hh).trans_eq (by simp [mul_comm])

end Projected

end

end Chvatal.V49.Ten

end

/- Chvatal.V49.Ten.WeightsBridge -/
section

/-!
# At most one residual unit needs extra weight

If two distinct units were each the sole crossing unit for a bipartition,
the intersection of those two partitions would have at least three
classes and at most two crossing units. The partition estimate forbids
this. For a small number of prescribed triples no increase is needed.
-/

namespace Chvatal.V49.Ten

open Finset
open scoped Classical

noncomputable section

variable {X I : Type*} [Fintype X] {P U Y : Finset I} {E : I → Finset X}

def bridges (U : Finset I) (E : I → Finset X) :=
  U.filter fun i ↦ ∃ R : Setoid X, parts R = 2 ∧ delta U E R = {i}

namespace Projected

variable (d : Projected P U Y E)

include d in
lemma two_parts (R : Setoid X) (h : parts R = 2) :
    1 ≤ (delta U E R).card ∧
    ((triples P E).card ≤ 4 → 3 ≤ (delta U E R).card) ∧
    ((triples P E).card ≤ 7 → 2 ≤ (delta U E R).card) := by
  have hh := d.partition R
  rw [h,show min 2 3 = 2 by decide] at hh
  have ht := d.triple_bound
  omega

include d in
lemma many_parts (R : Setoid X) (h : 3 ≤ parts R) :
    2*parts R ≤ (delta U E R).card + 2 ∧
    ((triples P E).card ≤ 4 → 5*parts R ≤ 2*(delta U E R).card + 5) := by
  have hh := d.partition R
  rw [min_eq_right h] at hh
  have ht := d.triple_bound
  omega

include d in
lemma bridges_small : (bridges U E).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨R,hr,hi⟩ := (mem_filter.mp hi).2
  obtain ⟨S,hs,hj⟩ := (mem_filter.mp hj).2
  by_contra hn
  have hlt : R ⊓ S < R := by
    refine lt_of_le_of_ne inf_le_left ?_
    intro he
    have hu : R ≤ S := he ▸ inf_le_right
    have h := delta_anti (U := U) (E := E) hu
    rw [hi,hj] at h
    exact hn (mem_singleton.mp (h (mem_singleton_self j))).symm
  have he : delta U E (R ⊓ S) = {i} ∪ ({j} : Finset I) := by
    rw [← hi,← hj]
    ext z
    simp only [mem_delta,cross_inf,mem_union,and_or_left]
  have hc := (d.many_parts (R ⊓ S) (by have := parts_strict hlt; omega)).1
  have ha := parts_strict hlt
  rw [he] at hc
  have hb := card_union_le ({i} : Finset I) {j}
  rw [card_singleton,card_singleton] at hb
  omega

include d in
lemma bridges_threshold (h : (bridges U E).Nonempty) : 8 ≤ (triples P E).card := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨R,hr,he⟩ := (mem_filter.mp hi).2
  have hc := (d.two_parts R hr).2.2
  rw [he,card_singleton] at hc
  omega

include d in
lemma light_enough (h : (triples P E).card ≤ 4) (R : Setoid X) :
    5*parts R ≤ 2*(delta U E R).card + 5 := by
  by_cases hh : 3 ≤ parts R
  · exact (d.many_parts R hh).2 h
  by_cases h₂ : parts R = 2
  · have := (d.two_parts R h₂).2.1 h
    omega
  omega

include d in
lemma heavy_enough (R : Setoid X) :
    2*parts R ≤ (delta U E R).card + (delta U E R ∩ bridges U E).card + 2 := by
  by_cases hh : 3 ≤ parts R
  · have := (d.many_parts R hh).1
    omega
  by_cases h₂ : parts R = 2
  case neg => omega
  have hc := (d.two_parts R h₂).1
  by_cases he : (delta U E R).card = 1
  case neg => omega
  obtain ⟨i,hi⟩ := card_eq_one.mp he
  have hm : i ∈ delta U E R := by rw [hi]; simp
  have hp : 0 < (delta U E R ∩ bridges U E).card := card_pos.mpr
    ⟨i,mem_inter.mpr ⟨hm,mem_filter.mpr ⟨(mem_delta.mp hm).1,R,h₂,hi⟩⟩⟩
  omega

end Projected

end

end Chvatal.V49.Ten

end

/- Chvatal.V49.Ten.WeightsSmall -/
section

/-!
# At most two remaining terminals

A single remaining terminal needs no residual unit. For two terminals
the partition into singletons supplies a crossing unit, and every
other partition has at most one class. The allocation with allowance
five leaves room for this one residual unit at both terminals.
-/

namespace Chvatal.V49.Ten

open Finset
open scoped Classical

noncomputable section

variable {X I : Type*} [Fintype X] {P U Y : Finset I} {E : I → Finset X}

lemma parts_bound (R : Setoid X) : parts R ≤ Fintype.card X := by
  rw [parts_card]
  exact Fintype.card_le_of_surjective (Quotient.mk R) Quotient.exists_rep

lemma parts_bottom : parts (⊥ : Setoid X) = Fintype.card X := by
  refine le_antisymm (parts_bound _) ?_
  rw [parts_card]
  exact Fintype.card_le_of_injective (Quotient.mk (⊥ : Setoid X))
    (fun _ _ h ↦ Quotient.exact h)

theorem Projected.small_case (d : Projected P U Y E) (hX : Fintype.card X ≤ 2) :
    ∃ (a : ↥P → X) (J : Finset I), (∀ i, a i ∈ E i.val) ∧ J ⊆ U ∧
      (∀ R, parts R ≤ (delta J E R).card + 1) ∧
      ∀ x, (incident J E x).card + assigned a x ≤ 9 := by
  by_cases ht : 2 ≤ Fintype.card X
  · have hb : parts (⊥ : Setoid X) = 2 := parts_bottom.trans (le_antisymm hX ht)
    obtain ⟨i,hi⟩ := card_pos.mp (d.two_parts ⊥ hb).1
    obtain ⟨a,ha,hc⟩ := d.allocate ht
    refine ⟨a,{i},ha,singleton_subset_iff.mpr (mem_delta.mp hi).1,?_,?_⟩
    · intro R
      by_cases he : R = ⊥
      · subst R
        have hn : 0 < (delta {i} E ⊥).card := card_pos.mpr
          ⟨i,mem_delta.mpr ⟨mem_singleton_self _,(mem_delta.mp hi).2⟩⟩
        omega
      · have hl := parts_strict (bot_lt_iff_ne_bot.mpr he)
        omega
    · intro x
      have hh := hc x
      rw [allowance,ite_eq_left (.inl hX)] at hh
      have hu : (incident {i} E x).card ≤ 1 :=
        (card_le_card (filter_subset _ _)).trans_eq (card_singleton _)
      omega
  · have hh (i : ↥P) : (E i.val).Nonempty := card_pos.mp (d.choices _ i.property).1
    choose a ha using hh
    refine ⟨a,∅,ha,empty_subset _,?_,?_⟩
    · intro R
      have := parts_bound R
      omega
    · intro x
      have hc := (assigned_le ha x).trans ((card_le_card (filter_subset _ _)).trans d.small)
      simpa [incident] using hc

end

end Chvatal.V49.Ten

end

/- Chvatal.V49.Ten.Weights -/
section

/-!
# Fractional selection with room for two incidences

At most four prescribed triples allow the constant weight two fifths.
Otherwise each residual unit gets one half, with a second half for the
unique possible bridge. The allowance for the assigned prescriptions
pays for this increase at every incident terminal.
-/

namespace Chvatal.V49.Ten

open Finset
open scoped Classical

noncomputable section

variable {X I : Type*} {P U Y : Finset I} {E : I → Finset X}

def fraction (P U : Finset I) (E : I → Finset X) (i : I) : ℝ :=
  if (triples P E).card ≤ 4 then 2/5
  else 1/2 + if i ∈ bridges U E then 1/2 else 0

lemma fraction_range (P U : Finset I) (E : I → Finset X) (i : I) :
    0 ≤ fraction P U E i ∧ fraction P U E i ≤ 1 := by
  unfold fraction
  split_ifs <;> norm_num

lemma sum_light (h : (triples P E).card ≤ 4) (A : Finset I) :
    ∑ i ∈ A, fraction P U E i = (A.card:ℝ)*(2/5) := by
  simp [fraction,h,nsmul_eq_mul]

lemma sum_heavy (h : ¬ (triples P E).card ≤ 4) (A : Finset I) :
    ∑ i ∈ A, fraction P U E i =
      (A.card:ℝ)*(1/2) + ((A ∩ bridges U E).card:ℝ)*(1/2) := by
  have he : A.filter (fun i ↦ i ∈ bridges U E) = A ∩ bridges U E := by ext; simp
  simp only [fraction,ite_eq_right h,sum_add_distrib,← sum_filter,he,sum_const,nsmul_eq_mul]

namespace Projected

variable [Fintype X] (d : Projected P U Y E)

include d in
lemma fraction_valid : Valid U E (fraction P U E) := by
  intro R
  unfold weight
  by_cases h : (triples P E).card ≤ 4
  · rw [sum_light h]
    have hh : 5*(parts R:ℝ) ≤ 2*(delta U E R).card + 5 := by exact_mod_cast d.light_enough h R
    linarith only [hh]
  · rw [sum_heavy h]
    have hh : 2*(parts R:ℝ) ≤ (delta U E R).card + ((delta U E R ∩ bridges U E).card:ℝ) + 2 :=
      by exact_mod_cast d.heavy_enough R
    linarith only [hh]

include d in
lemma fraction_degree (hX : 3 ≤ Fintype.card X)
    {a : ↥P → X} (ha : ∀ i, a i ∈ E i.val) (hc : ∀ x, assigned a x ≤ allowance P E x)
    (x : X) :
    assigned a x ≤ 7 ∧
    ∑ i ∈ incident U E x, fraction P U E i ≤ ((7 - assigned a x : ℕ) : ℝ) := by
  have hn := d.incidence x
  have hp := assigned_le ha x
  have hu := hc x
  have h₇ : assigned a x ≤ 7 := by
    unfold allowance at hu
    split_ifs at hu <;> omega
  refine ⟨h₇,?_⟩
  rw [Nat.cast_sub h₇,Nat.cast_ofNat]
  by_cases h : (triples P E).card ≤ 4
  · rw [sum_light h]
    rw [allowance,ite_eq_left (.inr h)] at hu
    have hh : 2*(incident U E x).card + 5*assigned a x ≤ 35 := by omega
    have hr : 2*((incident U E x).card:ℝ) + 5*assigned a x ≤ 35 := by exact_mod_cast hh
    linarith only [hr]
  · rw [sum_heavy h]
    rw [allowance,ite_eq_right (not_or.mpr ⟨by omega,h⟩)] at hu
    have hb : (incident U E x ∩ bridges U E).card ≤ 1 :=
      (card_le_card inter_subset_right).trans d.bridges_small
    have hh : (incident U E x).card + (incident U E x ∩ bridges U E).card +
        2*assigned a x ≤ 14 := by
      by_cases he : (bridges U E).Nonempty
      · have ht := d.bridges_threshold he
        split at hu <;> omega
      · rw [not_nonempty_iff_eq_empty.mp he,inter_empty,card_empty]
        split at hu <;> omega
    have hr : ((incident U E x).card:ℝ) + (incident U E x ∩ bridges U E).card +
        2*assigned a x ≤ 14 := by exact_mod_cast hh
    linarith only [hr]

include d in
theorem fractional (hX : 3 ≤ Fintype.card X) :
    ∃ (a : ↥P → X) (w : I → ℝ), (∀ i, a i ∈ E i.val) ∧ (∀ x, assigned a x ≤ 7) ∧
      (∀ i ∈ U, 0 ≤ w i ∧ w i ≤ 1) ∧ Valid U E w ∧
      ∀ x, (∑ i ∈ incident U E x, w i) ≤ ((7 - assigned a x : ℕ) : ℝ) := by
  obtain ⟨a,ha,hc⟩ := d.allocate (by omega)
  have hh := d.fraction_degree hX ha hc
  exact ⟨a,fraction P U E,ha,fun x ↦ (hh x).1,fun i _ ↦ fraction_range _ _ _ i,
    d.fraction_valid,fun x ↦ (hh x).2⟩

end Projected

end

end Chvatal.V49.Ten

end

/- Chvatal.V49.Ten.PartitionsCount -/
section

/-!
# Counting parts under common refinement and coarsening

Color each part of each partition with one bit. Record whether the
two colors agree on each nonempty intersection. One more bit per
part of the common coarsening recovers both colorings, because any
discrepancy between two reconstructions is constant on those parts.
-/

namespace Chvatal.V49.Ten

open Finset
open scoped Classical

noncomputable section

variable {X : Type*}

private lemma discrepancy {a b c d : Bool} (h : (a == b) = (c == d)) :
    (a = c ↔ b = d) := by
  revert h
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private def record (R S : Setoid X) :
    ((Quotient R → Bool) × (Quotient S → Bool)) →
    ((Quotient (R ⊓ S) → Bool) × (Quotient (R ⊔ S) → Bool)) :=
  fun f ↦ (Quotient.lift (fun x ↦ f.1 (Quotient.mk R x) == f.2 (Quotient.mk S x)) (by
    intro x y h
    rw [show Quotient.mk R x = Quotient.mk R y from Quotient.sound h.1,
      show Quotient.mk S x = Quotient.mk S y from Quotient.sound h.2]),
    fun q ↦ f.1 (Quotient.mk R q.out))

private lemma record_injective (R S : Setoid X) : Function.Injective (record R S) := by
  intro f g h
  have hh (x : X) : f.1 (Quotient.mk R x) = g.1 (Quotient.mk R x) ↔
      f.2 (Quotient.mk S x) = g.2 (Quotient.mk S x) :=
    discrepancy (congrFun (Prod.mk.inj h).1 (Quotient.mk (R ⊓ S) x))
  let P (x : X) := f.1 (Quotient.mk R x) = g.1 (Quotient.mk R x)
  have he : R ⊔ S ≤ Setoid.ker P := by
    apply sup_le
    · intro x y hxy
      change P x = P y
      unfold P
      rw [show Quotient.mk R x = Quotient.mk R y from Quotient.sound hxy]
    · intro x y hxy
      apply propext
      unfold P
      rw [hh x,hh y,show Quotient.mk S x = Quotient.mk S y from Quotient.sound hxy]
  have hp (x : X) : P x := by
    let q := Quotient.mk (R ⊔ S) x
    have hx : P q.out = P x := he (Quotient.exact (Quotient.out_eq q))
    rw [← hx]
    exact congrFun (Prod.mk.inj h).2 q
  apply Prod.ext
  · funext q
    obtain ⟨x,rfl⟩ := Quotient.exists_rep q
    exact hp x
  · funext q
    obtain ⟨x,rfl⟩ := Quotient.exists_rep q
    exact (hh x).mp (hp x)

lemma parts_sum [Fintype X] (R S : Setoid X) :
    parts R + parts S ≤ parts (R ⊓ S) + parts (R ⊔ S) := by
  have h := Fintype.card_le_of_injective _ (record_injective R S)
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,← pow_add] at h
  simp only [parts_card]
  by_contra! hn
  exact h.not_gt (pow_lt_pow_right₀ (by decide : 1 < (2:ℕ)) hn)

end

end Chvatal.V49.Ten

end

/- Chvatal.V49.Ten.PartitionsTight -/
section

/-!
# Tight partitions are closed under refinement and coarsening

At the common refinement the crossing sets form a union. At the
common coarsening the crossing set is contained in the intersection.
For tight partitions the difference has weight zero, so it avoids
all fractional coordinates.
-/

namespace Chvatal.V49.Ten

open Finset
open scoped Classical

noncomputable section

variable {X I : Type*} [DecidableEq I] {U F : Finset I} {E : I → Finset X}
    {w : I → ℝ} {R S : Setoid X}

lemma delta_inf : delta U E (R ⊓ S) = delta U E R ∪ delta U E S := by
  ext i
  simp only [mem_delta,cross_inf,mem_union,and_or_left]

lemma delta_sup : delta U E (R ⊔ S) ⊆ delta U E R ∩ delta U E S :=
  subset_inter (delta_anti le_sup_left) (delta_anti le_sup_right)

omit [DecidableEq I] in
lemma weight_mono (hw : ∀ i ∈ U, 0 ≤ w i ∧ w i ≤ 1) (h : R ≤ S) :
    weight U E w S ≤ weight U E w R :=
  sum_le_sum_of_subset_of_nonneg (delta_anti h) fun i hi _ ↦ (hw i (mem_delta.mp hi).1).1

lemma strict_sum {A B : Finset I} (h : A ⊆ B)
    (hw : ∀ i ∈ B, 0 ≤ w i) {i : I} (hi : i ∈ B) (hn : i ∉ A) (hp : 0 < w i) :
    ∑ i ∈ A, w i < ∑ i ∈ B, w i := by
  have hs : insert i A ⊆ B := insert_subset hi h
  have hl := sum_le_sum_of_subset_of_nonneg hs (fun j hj _ ↦ hw j hj)
  rw [sum_insert hn] at hl
  exact lt_of_lt_of_le (lt_add_of_pos_left _ hp) hl

variable [Fintype X]

lemma uncross (hw : ∀ i ∈ U, 0 ≤ w i ∧ w i ≤ 1) (hv : Valid U E w)
    (hR : Tight U E w R) (hS : Tight U E w S) :
    Tight U E w (R ⊓ S) ∧ Tight U E w (R ⊔ S) ∧
      weight U E w (R ⊔ S) = ∑ i ∈ delta U E R ∩ delta U E S, w i := by
  have hs : weight U E w (R ⊓ S) + ∑ i ∈ delta U E R ∩ delta U E S, w i =
      weight U E w R + weight U E w S := by
    unfold weight
    rw [delta_inf,sum_union_inter]
  have hl : weight U E w (R ⊔ S) ≤ ∑ i ∈ delta U E R ∩ delta U E S, w i :=
    sum_le_sum_of_subset_of_nonneg delta_sup
      (fun i hi _ ↦ (hw i (mem_delta.mp (mem_inter.mp hi).1).1).1)
  have hc : (parts R : ℝ) + parts S ≤ (parts (R ⊓ S) : ℝ) + parts (R ⊔ S) := by
    exact_mod_cast parts_sum R S
  unfold Tight at *
  refine ⟨?_,?_,?_⟩ <;> linarith only [hs,hR,hS,hl,hc,hv (R ⊓ S),hv (R ⊔ S)]

lemma delta_sup_eq (hw : ∀ i ∈ U, 0 ≤ w i ∧ w i ≤ 1) (hv : Valid U E w)
    (hf : ∀ i, i ∈ F ↔ i ∈ U ∧ 0 < w i ∧ w i < 1)
    (hR : Tight U E w R) (hS : Tight U E w S) :
    delta F E (R ⊔ S) = delta F E R ∩ delta F E S := by
  refine Subset.antisymm delta_sup ?_
  intro i hi
  obtain ⟨hr,hs⟩ := mem_inter.mp hi
  obtain ⟨hif,hr⟩ := mem_delta.mp hr
  obtain ⟨hiu,hip,_⟩ := (hf i).mp hif
  refine mem_delta.mpr ⟨hif,?_⟩
  by_contra hn
  have hm : i ∈ delta U E R ∩ delta U E S :=
    mem_inter.mpr ⟨mem_delta.mpr ⟨hiu,hr⟩,mem_delta.mpr ⟨hiu,(mem_delta.mp hs).2⟩⟩
  have he := (uncross hw hv hR hS).2.2
  exact he.not_lt (strict_sum delta_sup
    (fun j hj ↦ (hw j (mem_delta.mp (mem_inter.mp hj).1).1).1) hm
    (fun h ↦ hn (mem_delta.mp h).2) hip)

lemma row_identity (hw : ∀ i ∈ U, 0 ≤ w i ∧ w i ≤ 1) (hv : Valid U E w)
    (hf : ∀ i, i ∈ F ↔ i ∈ U ∧ 0 < w i ∧ w i < 1)
    (hR : Tight U E w R) (hS : Tight U E w S) (d : I → ℝ) :
    weight F E d (R ⊓ S) + weight F E d (R ⊔ S) = weight F E d R + weight F E d S := by
  unfold weight
  rw [delta_inf,delta_sup_eq hw hv hf hR hS,sum_union_inter]

end

end Chvatal.V49.Ten

end

/- Chvatal.V49.Ten.RowsCost -/
section

/-!
# The cost of a new row

At a tight partition the weight on fractional entries is an integer.
Consequently a strict increase of their crossing set costs at least
one unit of weight.
-/

namespace Chvatal.V49.Ten

open Finset
open scoped Classical

noncomputable section

variable {X I : Type*} {U F : Finset I} {E : I → Finset X}
    {w : I → ℝ} {R S : Setoid X}

lemma integral_weight (hw : ∀ i ∈ U, 0 ≤ w i ∧ w i ≤ 1)
    (hf : ∀ i, i ∈ F ↔ i ∈ U ∧ 0 < w i ∧ w i < 1)
    (hR : Tight U E w R) : ∃ n : ℕ, weight F E w R = n := by
  let A := delta U E R
  let B := A.filter fun i ↦ w i = 1
  have he : A.filter (fun i ↦ i ∈ F) = delta F E R := by
    ext i
    simp only [A,mem_filter,mem_delta]
    exact ⟨fun h ↦ ⟨h.2,h.1.2⟩,fun h ↦ ⟨⟨((hf i).mp h.1).1,h.2⟩,h.1⟩⟩
  have hi (i : I) (h : i ∈ A) :
      w i = (if i ∈ F then w i else 0) + (if w i = 1 then 1 else 0) := by
    have hu := (mem_delta.mp h).1
    obtain ⟨hl,hh⟩ := hw i hu
    by_cases h0 : w i = 0
    · simp [h0]
    by_cases h1 : w i = 1
    · have hnot : i ∉ F := fun hf' ↦ (((hf i).mp hf').2.2.ne h1)
      simp [hnot,h1]
    have hm := (hf i).mpr ⟨hu,lt_of_le_of_ne hl (Ne.symm h0),lt_of_le_of_ne hh h1⟩
    simp [hm,h1]
  have hcount : weight U E w R = weight F E w R + B.card := by
    change ∑ i ∈ A, w i = _
    rw [sum_congr rfl hi,sum_add_distrib,← sum_filter,← sum_filter,he,sum_const,
      nsmul_eq_mul,mul_one]
    rfl
  have hn : 0 ≤ weight F E w R :=
    sum_nonneg fun i h ↦ (((hf i).mp (mem_delta.mp h).1).2.1).le
  unfold Tight at hR
  have hh : B.card + 1 ≤ parts R := by
    have : (B.card : ℝ) + 1 ≤ parts R := by linarith only [hn,hR,hcount]
    exact_mod_cast this
  refine ⟨parts R - (B.card + 1),?_⟩
  rw [Nat.cast_sub hh,Nat.cast_add,Nat.cast_one]
  linarith only [hR,hcount]

lemma row_cost [DecidableEq I] (hw : ∀ i ∈ U, 0 ≤ w i ∧ w i ≤ 1)
    (hf : ∀ i, i ∈ F ↔ i ∈ U ∧ 0 < w i ∧ w i < 1)
    (hR : Tight U E w R) (hS : Tight U E w S)
    (h : R ≤ S) (hne : delta F E R ≠ delta F E S) :
    weight F E w S + 1 ≤ weight F E w R := by
  have hsub : delta F E S ⊆ delta F E R := delta_anti h
  have hh : ¬ delta F E R ⊆ delta F E S := fun hs ↦ hne (Subset.antisymm hs hsub)
  obtain ⟨i,hi,hn⟩ := not_subset.mp hh
  have hp (j : I) (hj : j ∈ delta F E R) := ((hf j).mp (mem_delta.mp hj).1).2.1
  have hlt : weight F E w S < weight F E w R :=
    strict_sum hsub (fun j hj ↦ (hp j hj).le) hi hn (hp i hi)
  obtain ⟨n,hn⟩ := integral_weight hw hf hR
  obtain ⟨m,hm⟩ := integral_weight hw hf hS
  rw [hn,hm] at hlt ⊢
  exact_mod_cast (show m+1 ≤ n from Nat.cast_lt.mp hlt)

end

end Chvatal.V49.Ten

end

/- Chvatal.V49.Ten.RowsChain -/
section

/-!
# A spanning family of tight rows on the fractional coordinates

Starting from a tight partition R, choose the finest tight partition S
strictly above R in the setoid order. For any coarsening P of R the
infimum of P and S is one of R and S, and their supremum is above S.
The row identity thus reduces the task to S and possibly one new row.
-/

namespace Chvatal.V49.Ten

open Finset
open scoped Classical

noncomputable section

variable {X I : Type*} [Fintype X] {U F : Finset I} {E : I → Finset X}
    {w : I → ℝ} {R S : Setoid X}

lemma max_parts (P : Setoid X → Prop) (h : ∃ R, P R) :
    ∃ R, P R ∧ ∀ S, P S → parts S ≤ parts R := by
  let A := (range (Fintype.card X + 1)).filter fun n ↦ ∃ R, P R ∧ parts R = n
  have hm (R : Setoid X) (hR : P R) : parts R ∈ A := by
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ?_),R,hR,rfl⟩
    rw [parts_card]
    exact Fintype.card_quotient_le R
  obtain ⟨R,hR⟩ := h
  have ha : A.Nonempty := ⟨_,hm R hR⟩
  obtain ⟨S,hS,he⟩ := (mem_filter.mp (A.max'_mem ha)).2
  exact ⟨S,hS,fun Q hQ ↦ (A.le_max' _ (hm Q hQ)).trans_eq he.symm⟩

variable [DecidableEq I]

lemma step_rows (hw : ∀ i ∈ U, 0 ≤ w i ∧ w i ≤ 1) (hv : Valid U E w)
    (hf : ∀ i, i ∈ F ↔ i ∈ U ∧ 0 < w i ∧ w i < 1)
    (hS : Tight U E w S) (h : R < S)
    (hmax : ∀ P, R < P ∧ Tight U E w P → parts P ≤ parts S)
    (d : I → ℝ) (hr : weight F E d R = 0)
    (hs : ∀ P, S ≤ P → Tight U E w P → weight F E d P = 0) :
    ∀ P, R ≤ P → Tight U E w P → weight F E d P = 0 := by
  intro P hp hP
  obtain ⟨hi,hu,_⟩ := uncross hw hv hP hS
  have he : weight F E d (P ⊓ S) = 0 := by
    by_cases h₁ : R = P ⊓ S
    · exact h₁ ▸ hr
    have hh := hmax _ ⟨lt_of_le_of_ne (le_inf hp h.le) h₁,hi⟩
    have h₂ : P ⊓ S = S := by
      by_contra hn
      exact hh.not_gt (parts_strict (lt_of_le_of_ne inf_le_right hn))
    rw [h₂]
    exact hs S le_rfl hS
  have hid := row_identity hw hv hf hP hS d
  rw [he,hs _ le_sup_right hu,hs S le_rfl hS,zero_add,add_zero] at hid
  exact hid.symm

variable [Nonempty X]

lemma chain_rows (hw : ∀ i ∈ U, 0 ≤ w i ∧ w i ≤ 1)
    (hf : ∀ i, i ∈ F ↔ i ∈ U ∧ 0 < w i ∧ w i < 1) (hv : Valid U E w)
    (hR : Tight U E w R) :
    ∃ Q : Finset (Setoid X), (Q.card : ℝ) ≤ weight F E w R ∧
      (∀ P ∈ Q, Tight U E w P) ∧ ∀ d : I → ℝ, (∀ P ∈ Q, weight F E d P = 0) →
        ∀ P, R ≤ P → Tight U E w P → weight F E d P = 0 := by
  induction hn : parts R using Nat.strong_induction_on generalizing R with
  | h n ih =>
    by_cases ht : R = ⊤
    · subst R
      refine ⟨∅,by simp [weight,delta_top],by simp,?_⟩
      intro d _ P hP _
      rw [top_unique hP]
      simp [weight,delta_top]
    obtain ⟨S,⟨hs,hS⟩,hmax⟩ := max_parts (fun S ↦ R < S ∧ Tight U E w S)
      ⟨⊤,lt_of_le_of_ne le_top ht,tight_top U E w⟩
    obtain ⟨Q,hq,hQ,hspan⟩ := ih (parts S) ((parts_strict hs).trans_eq hn) hS rfl
    by_cases he : delta F E R = delta F E S
    · refine ⟨Q,?_,hQ,?_⟩
      · simpa only [weight,he] using hq
      intro d hd
      have hh := hspan d hd
      refine step_rows hw hv hf hS hs hmax d ?_ hh
      simpa only [weight,he] using hh S le_rfl hS
    · refine ⟨insert R Q,?_,?_,?_⟩
      · have hc : ((insert R Q).card : ℝ) ≤ (Q.card : ℝ)+1 := by
          exact_mod_cast card_insert_le R Q
        exact hc.trans ((add_le_add hq le_rfl).trans (row_cost hw hf hR hS hs.le he))
      · intro P hp
        rcases mem_insert.mp hp with rfl|hp
        · exact hR
        · exact hQ P hp
      intro d hd
      exact step_rows hw hv hf hS hs hmax d (hd _ (mem_insert_self _ _))
        (hspan d (fun P hp ↦ hd P (mem_insert_of_mem hp)))

end

end Chvatal.V49.Ten

end

/- Chvatal.V49.Ten.Rows -/
section

/-!
# A rank bound for tight partition constraints

It suffices to preserve the sums on the returned family Q in order
to preserve every tight sum. If its size exhausts the weight on F,
the finest tight partition crosses every fractional coordinate.
Preserving its sum then preserves the total sum on F.
-/

namespace Chvatal.V49.Ten

open Finset
open scoped Classical

variable {X I : Type*} [Fintype X] [Nonempty X] [DecidableEq I]

theorem row_basis (U : Finset I) (E : I → Finset X) (w : I → ℝ) (F : Finset I)
    (hw : ∀ i ∈ U, 0 ≤ w i ∧ w i ≤ 1) (hf : ∀ i, i ∈ F ↔ i ∈ U ∧ 0 < w i ∧ w i < 1)
    (hv : Valid U E w) :
    ∃ Q : Finset (Setoid X), (Q.card : ℝ) ≤ ∑ i ∈ F, w i ∧
      (∀ R ∈ Q, Tight U E w R) ∧ ∀ d : I → ℝ, (∀ R ∈ Q, ∑ i ∈ delta F E R, d i = 0) →
        (∀ R, Tight U E w R → ∑ i ∈ delta F E R, d i = 0) ∧
        ((Q.card : ℝ) = ∑ i ∈ F, w i → ∑ i ∈ F, d i = 0) := by
  obtain ⟨R,hR,hmax⟩ := max_parts (Tight U E w) ⟨⊤,tight_top U E w⟩
  have hleast (S) (hS : Tight U E w S) : R ≤ S := by
    have hh := hmax _ (uncross hw hv hR hS).1
    have he : R ⊓ S = R := by
      by_contra hn
      exact hh.not_gt (parts_strict (lt_of_le_of_ne inf_le_left hn))
    exact inf_eq_left.mp he
  obtain ⟨Q,hq,hQ,hspan⟩ := chain_rows hw hf hv hR
  have hp (i) (hi : i ∈ F) := ((hf i).mp hi).2.1
  have hs : delta F E R ⊆ F := filter_subset _ _
  have hle : weight F E w R ≤ ∑ i ∈ F, w i :=
    sum_le_sum_of_subset_of_nonneg hs (fun i hi _ ↦ (hp i hi).le)
  refine ⟨Q,hq.trans hle,hQ,?_⟩
  intro d hd
  refine ⟨fun S hS ↦ hspan d hd S (hleast S hS) hS,?_⟩
  intro he
  have hall : delta F E R = F := by
    refine Subset.antisymm hs ?_
    intro i hi
    by_contra hn
    have hlt : weight F E w R < ∑ i ∈ F, w i :=
      strict_sum hs (fun j hj ↦ (hp j hj).le) hi hn (hp i hi)
    exact (hq.trans_lt hlt).ne he
  have hz := hspan d hd R le_rfl hR
  rwa [weight,hall] at hz

end Chvatal.V49.Ten

end

/- Chvatal.V49.Ten.Extreme -/
section

/-!
# Tight inequalities and the number of independent conditions

For a finite family of linear inequalities choose a feasible point
preserving all the initial equalities and maximizing the number of
equalities. A direction preserving those equalities cannot increase
any left-hand side. Otherwise the first newly tight inequality gives
a better point. Upper and lower coordinate bounds will force such a
direction to vanish.
-/

namespace Chvatal.V49.Ten

open Finset
open scoped Classical

variable {I C : Type*} [Fintype C]

theorem maximal_tight (a : C → (I → ℝ) → ℝ) (b : C → ℝ)
    (ha : ∀ c z d t, a c (fun i ↦ z i + t * d i) = a c z + t * a c d)
    {w : I → ℝ} (hw : ∀ c, a c w ≤ b c) :
    ∃ z, (∀ c, a c z ≤ b c) ∧ (∀ c, a c w = b c → a c z = b c) ∧
      ∀ d, (∀ c, a c z = b c → a c d = 0) → ∀ c, a c d ≤ 0 := by
  let tight (z : I → ℝ) := univ.filter fun c ↦ a c z = b c
  have mem (z c) : c ∈ tight z ↔ a c z = b c := by simp [tight]
  let S := (univ : Finset C).powerset.filter fun R ↦
    tight w ⊆ R ∧ ∃ z, (∀ c, a c z ≤ b c) ∧ tight z = R
  have hS (z) (hz : ∀ c, a c z ≤ b c) (h : tight w ⊆ tight z) : tight z ∈ S :=
    mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),h,z,hz,rfl⟩
  obtain ⟨R,hR,hmax⟩ := S.exists_max_image card ⟨tight w,hS w hw (Subset.refl _)⟩
  obtain ⟨hsub,z,hz,rfl⟩ := (mem_filter.mp hR).2
  refine ⟨z,hz,fun c h ↦ (mem z c).mp (hsub ((mem w c).mpr h)),?_⟩
  intro d hd j
  by_contra! hj
  let B := univ.filter fun c ↦ 0 < a c d
  let ratio (c : C) := (b c - a c z) / a c d
  obtain ⟨k,hk,hmin⟩ := B.exists_min_image ratio ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  have hk' : 0 < a k d := (mem_filter.mp hk).2
  have hkz : a k z ≠ b k := fun he ↦ hk'.ne' (hd k he)
  have ht : 0 ≤ ratio k := div_nonneg (sub_nonneg.mpr (hz k)) hk'.le
  let z' (i : I) := z i + ratio k * d i
  have he (c) : a c z' = a c z + ratio k * a c d := ha c z d _
  have hz' (c) : a c z' ≤ b c := by
    rw [he]
    by_cases hc : 0 < a c d
    · have h := (le_div_iff₀ hc).mp (hmin c (mem_filter.mpr ⟨mem_univ _,hc⟩))
      linarith only [h]
    · exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht (not_lt.mp hc))).trans
        (hz c)
  have hs : tight z ⊆ tight z' := by
    intro c hc
    have hc' := (mem z c).mp hc
    exact (mem z' c).mpr (by rw [he,hd c hc',mul_zero,add_zero,hc'])
  have htight : k ∈ tight z' := by
    apply (mem z' k).mpr
    rw [he,show ratio k * a k d = b k - a k z from div_mul_cancel₀ _ hk'.ne']
    exact add_sub_cancel _ _
  have hlt : tight z ⊂ tight z' := ⟨hs,fun h ↦ hkz ((mem z k).mp (h htight))⟩
  exact (not_lt_of_ge (hmax _ (hS z' hz' (hsub.trans hs)))) (card_lt_card hlt)

omit [Fintype C] in
/-- Removing one linear condition loses at most one determined coordinate.
To see this, choose a vector satisfying the other conditions and nonzero
at some coordinate. On vectors zero at this coordinate one can restore
the removed condition with a multiple of the chosen vector. -/
theorem condition_count [DecidableEq I] (S : Finset C) (F : Finset I)
    (a : C → (I → ℝ) → ℝ)
    (ha : ∀ c z d t, a c (fun i ↦ z i + t * d i) = a c z + t * a c d)
    (h : ∀ d, (∀ c ∈ S, a c d = 0) → ∀ i ∈ F, d i = 0) :
    F.card ≤ S.card := by
  induction S using Finset.induction_on generalizing F a with
  | empty =>
    have hF : F = ∅ := eq_empty_iff_forall_notMem.mpr fun i hi ↦
      one_ne_zero (h (fun _ ↦ 1) (by simp) i hi)
    simp [hF]
  | @insert c S hc ih =>
    rw [card_insert_of_notMem hc]
    by_cases hz : ∀ d, (∀ j ∈ S, a j d = 0) → ∀ i ∈ F, d i = 0
    · exact (ih F a ha hz).trans (Nat.le_succ _)
    push Not at hz
    obtain ⟨e,he,i,hi,hei⟩ := hz
    have hce : a c e ≠ 0 := by
      intro h'
      apply hei
      apply h e _ i hi
      intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · exact h'
      · exact he j hj
    let cut (d : I → ℝ) (k) := if k = i then 0 else d k
    let a' (j : C) (d : I → ℝ) := a j (cut d)
    have ha' (j z d t) : a' j (fun k ↦ z k + t * d k) = a' j z + t * a' j d := by
      unfold a'
      rw [← ha]
      congr 1
      funext k
      by_cases hk : k = i <;> simp [cut,hk]
    have hz' : ∀ d, (∀ j ∈ S, a' j d = 0) → ∀ k ∈ F.erase i, d k = 0 := by
      intro d hd k hk
      let t := -(a c (cut d)) / a c e
      have hh := h (fun k ↦ cut d k + t * e k) (by
        intro j hj
        rw [ha]
        rcases mem_insert.mp hj with rfl | hj
        · rw [show t * a j e = -(a j (cut d)) from div_mul_cancel₀ _ hce,add_neg_cancel]
        · rw [he j hj,mul_zero,add_zero]
          exact hd j hj)
      have ht : t = 0 := (mul_eq_zero.mp (show t * e i = 0 by
        simpa [cut] using hh i hi)).resolve_right hei
      simpa [ht,cut,(mem_erase.mp hk).1] using hh k (mem_erase.mp hk).2
    have hh := ih (F.erase i) a' ha' hz'
    rw [card_erase_of_mem hi] at hh
    omega

/-- A family of sums determining every coordinate on F has at least
as many members as F has coordinates. -/
theorem row_count [DecidableEq I] (F : Finset I) (R : C → Finset I)
    (h : ∀ d : I → ℝ, (∀ c, ∑ i ∈ R c, d i = 0) → ∀ i ∈ F, d i = 0) :
    F.card ≤ Fintype.card C := by
  rw [← card_univ]
  apply condition_count _ _ (fun c d ↦ ∑ i ∈ R c, d i)
  · intro c z d t
    rw [sum_add_distrib,← mul_sum]
  · exact fun d hd ↦ h d fun c ↦ hd c (mem_univ c)

end Chvatal.V49.Ten

end

/- Chvatal.V49.Ten.RoundCount -/
section

/-!
# Counting the active degree constraints

If no vertex can be released, each active vertex sees a deficit of
at least three on the fractional coordinates. A coordinate can pay at
most three times. Equality forces all three incidences to be active.
-/

namespace Chvatal.V49.Ten.Round

open Finset
open scoped Classical

variable {X I : Type*} [DecidableEq X] {U F : Finset I} {A : Finset X}
    {E : I → Finset X} {w : I → ℝ} {b : X → ℕ}

def hits (U : Finset I) (E : I → Finset X) (x : X) := U.filter fun i ↦ x ∈ E i

noncomputable def live (U : Finset I) (w : I → ℝ) := U.filter fun i ↦ 0 < w i

noncomputable def frac (U : Finset I) (w : I → ℝ) :=
  U.filter fun i ↦ 0 < w i ∧ w i < 1

lemma mem_frac {i : I} : i ∈ frac U w ↔ i ∈ U ∧ 0 < w i ∧ w i < 1 := mem_filter

lemma charge (hw : ∀ i ∈ U, 0 ≤ w i ∧ w i ≤ 1) (x : X)
    (hd : (∑ i ∈ hits U E x, w i) ≤ b x)
    (hbig : b x + 2 < (hits (live U w) E x).card) :
    3 ≤ ∑ i ∈ hits (frac U w) E x, (1 - w i) := by
  let L := hits (live U w) E x
  have hs : L ⊆ hits U E x := filter_subset_filter _ (filter_subset _ _)
  have he : (∑ i ∈ hits (frac U w) E x, (1 - w i)) = ∑ i ∈ L, (1 - w i) := by
    refine sum_subset (filter_subset_filter _ ?_) ?_
    · intro i hi
      obtain ⟨hu,hp,_⟩ := mem_frac.mp hi
      exact mem_filter.mpr ⟨hu,hp⟩
    · intro i hi hn
      obtain ⟨hi,hx⟩ := mem_filter.mp hi
      obtain ⟨hu,hp⟩ := mem_filter.mp hi
      have hh : ¬ w i < 1 := fun h ↦ hn (mem_filter.mpr ⟨mem_frac.mpr ⟨hu,hp,h⟩,hx⟩)
      exact sub_eq_zero.mpr (le_antisymm (not_lt.mp hh) (hw i hu).2)
  have hcount : (b x : ℝ) + 3 ≤ L.card := by
    exact_mod_cast (show b x + 3 ≤ L.card from hbig)
  have hsum : (∑ i ∈ L, w i) ≤ b x :=
    (sum_le_sum_of_subset_of_nonneg hs (fun i hi _ ↦ (hw i (mem_filter.mp hi).1).1)).trans hd
  rw [he,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one]
  linarith only [hcount,hsum]

lemma incidence_sum (A : Finset X) (F : Finset I) (E : I → Finset X) (d : I → ℝ) :
    (∑ x ∈ A, ∑ i ∈ hits F E x, d i) =
      ∑ i ∈ F, ((A ∩ E i).card : ℝ) * d i := by
  simp only [hits,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro i _
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have he : A.filter (fun x ↦ x ∈ E i) = A ∩ E i := by ext; simp
  rw [he]

lemma active_bound (hsize : ∀ i ∈ U, (E i).card ≤ 3)
    (hw : ∀ i ∈ U, 0 ≤ w i ∧ w i ≤ 1)
    (hd : ∀ x ∈ A, (∑ i ∈ hits U E x, w i) ≤ b x)
    (hbig : ∀ x ∈ A, b x + 2 < (hits (live U w) E x).card) :
    (A.card : ℝ) ≤ (frac U w).card - ∑ i ∈ frac U w, w i ∧
    ((A.card : ℝ) = (frac U w).card - ∑ i ∈ frac U w, w i →
      ∀ i ∈ frac U w, (A ∩ E i).card = 3) := by
  let D (i : I) := 1 - w i
  have hlo : (A.card : ℝ) * 3 ≤ ∑ i ∈ frac U w, ((A ∩ E i).card : ℝ) * D i := by
    rw [← incidence_sum,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun x hx ↦ charge hw x (hd x hx) (hbig x hx)
  have hle (i) (hi : i ∈ frac U w) : ((A ∩ E i).card : ℝ) * D i ≤ 3 * D i := by
    obtain ⟨hu,_,hh⟩ := mem_frac.mp hi
    apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hh.le)
    exact_mod_cast (card_le_card inter_subset_right).trans (hsize i hu)
  have hsum : (∑ i ∈ frac U w, 3 * D i) =
      3 * ((frac U w).card - ∑ i ∈ frac U w, w i : ℝ) := by
    rw [← mul_sum]
    simp only [D,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one]
  constructor
  · linarith only [hlo.trans ((sum_le_sum hle).trans_eq hsum)]
  · intro he i hi
    have hh := le_antisymm (sum_le_sum hle) (by linarith only [he,hlo,hsum])
    have hi' := (sum_eq_sum_iff_of_le hle).mp hh i hi
    have hp : 0 < D i := sub_pos.mpr (mem_frac.mp hi).2.2
    exact_mod_cast mul_right_cancel₀ hp.ne' hi'

end Chvatal.V49.Ten.Round

end

/- Chvatal.V49.Ten.ExtremePoint -/
section

/-!
# An extreme choice for the remaining constraints

The new point keeps every old zero, so a degree constraint released
earlier stays within its final allowance. Only the fractional coordinates
can move in a direction preserving all tight inequalities.
-/

namespace Chvatal.V49.Ten.Round

open Finset
open scoped Classical

variable {X I : Type*} [DecidableEq X] {U : Finset I} {A : Finset X}
    {E : I → Finset X} {w : I → ℝ} {b : X → ℕ}

def Rigid (U : Finset I) (E : I → Finset X) (w : I → ℝ) (A : Finset X) : Prop :=
  ∀ d : I → ℝ,
    (∀ R, Tight U E w R → ∑ i ∈ delta (frac U w) E R, d i = 0) →
    (∀ x ∈ A, ∑ i ∈ hits (frac U w) E x, d i = 0) →
    ∀ i ∈ frac U w, d i = 0

private lemma restrict_sum [DecidableEq I] (w d : I → ℝ) (U : Finset I)
    (p : I → Prop) [DecidablePred p] :
    (∑ i ∈ U.filter p, if i ∈ frac U w then d i else 0) =
      ∑ i ∈ (frac U w).filter p, d i := by
  rw [← sum_filter]
  refine sum_congr ?_ (fun _ _ ↦ rfl)
  ext i
  simp only [mem_filter,mem_frac]
  tauto

private abbrev Keys (U : Finset I) (A : Finset X) :=
  Setoid X ⊕ ↥A ⊕ ↥U ⊕ ↥U

private noncomputable def lhs (U : Finset I) (E : I → Finset X) (A : Finset X) :
    Keys U A → (I → ℝ) → ℝ
  | .inl R, z => -weight U E z R
  | .inr (.inl x), z => ∑ i ∈ hits U E x.val, z i
  | .inr (.inr (.inl i)), z => -z i.val
  | .inr (.inr (.inr i)), z => z i.val

private noncomputable def rhs (U : Finset I) (A : Finset X) (b : X → ℕ) :
    Keys U A → ℝ
  | .inl R => -((parts R : ℝ) - 1)
  | .inr (.inl x) => b x.val
  | .inr (.inr (.inl _)) => 0
  | .inr (.inr (.inr _)) => 1

private lemma linear (U : Finset I) (E : I → Finset X) (A : Finset X)
    (c : Keys U A) (z d : I → ℝ) (t : ℝ) :
    lhs U E A c (fun i ↦ z i + t * d i) = lhs U E A c z + t * lhs U E A c d := by
  rcases c with R | x | i | i
  · simp only [lhs,weight,sum_add_distrib,← mul_sum]
    ring
  · simp only [lhs,sum_add_distrib,← mul_sum]
  · simp only [lhs]
    ring
  · rfl

theorem extreme [Fintype X] [DecidableEq I]
    (hw : ∀ i ∈ U, 0 ≤ w i ∧ w i ≤ 1) (hv : Valid U E w)
    (hd : ∀ x ∈ A, (∑ i ∈ hits U E x, w i) ≤ b x) :
    ∃ z, (∀ i ∈ U, 0 ≤ z i ∧ z i ≤ 1) ∧ Valid U E z ∧
      (∀ x ∈ A, (∑ i ∈ hits U E x, z i) ≤ b x) ∧
      live U z ⊆ live U w ∧ Rigid U E z A := by
  let : Finite (Setoid X) := Finite.of_injective (fun R : Setoid X ↦ R.r)
    (fun _ _ he ↦ Setoid.ext fun x y ↦ iff_of_eq (congrFun (congrFun he x) y))
  let : Fintype (Setoid X) := Fintype.ofFinite _
  have ok (c) : lhs U E A c w ≤ rhs U A b c := by
    rcases c with R | x | i | i
    · exact neg_le_neg (hv R)
    · exact hd x.val x.property
    · exact neg_nonpos.mpr (hw i.val i.property).1
    · exact (hw i.val i.property).2
  obtain ⟨z,hz,hkeep,hstop⟩ :=
    maximal_tight (lhs U E A) (rhs U A b) (linear U E A) ok
  have hb (i) (hi : i ∈ U) : 0 ≤ z i ∧ z i ≤ 1 :=
    ⟨neg_nonpos.mp (hz (.inr (.inr (.inl ⟨i,hi⟩)))),hz (.inr (.inr (.inr ⟨i,hi⟩)))⟩
  refine ⟨z,hb,fun R ↦ neg_le_neg_iff.mp (hz (.inl R)),
    fun x hx ↦ hz (.inr (.inl ⟨x,hx⟩)),?_,?_⟩
  · intro i hi
    obtain ⟨hu,hp⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨hu,lt_of_le_of_ne (hw i hu).1 ?_⟩
    intro he
    have hh := hkeep (.inr (.inr (.inl ⟨i,hu⟩))) (by simp [lhs,rhs,← he])
    exact hp.ne (neg_eq_zero.mp hh).symm
  · intro d hp ha i hi
    let e (j) := if j ∈ frac U z then d j else 0
    have he (c) : lhs U E A c z = rhs U A b c → lhs U E A c e = 0 := by
      rcases c with R | x | j | j
      · intro hh
        have hR : Tight U E z R := neg_injective hh
        exact neg_eq_zero.mpr ((restrict_sum z d U (fun j ↦ cross E j R)).trans (hp R hR))
      · intro _
        exact (restrict_sum z d U (fun j ↦ x.val ∈ E j)).trans (ha x.val x.property)
      · intro hh
        have h0 : z j.val = 0 := neg_eq_zero.mp hh
        have hn : j.val ∉ frac U z := fun h ↦ (mem_frac.mp h).2.1.ne' h0
        simp [lhs,e,hn]
      · intro hh
        have h1 : z j.val = 1 := hh
        have hn : j.val ∉ frac U z := fun h ↦ (mem_frac.mp h).2.2.ne h1
        simp [lhs,e,hn]
    have hu := (mem_frac.mp hi).1
    have h₁ : -e i ≤ 0 := hstop e he (.inr (.inr (.inl ⟨i,hu⟩)))
    have h₂ : e i ≤ 0 := hstop e he (.inr (.inr (.inr ⟨i,hu⟩)))
    simpa [e,hi] using le_antisymm h₂ (neg_nonpos.mp h₁)

end Chvatal.V49.Ten.Round

end

/- Chvatal.V49.Ten.RoundDrop -/
section

/-!
# Releasing a degree constraint

In the equality case every fractional coordinate occurs in three
active rows. The tight partition rows then determine the total sum.
This makes one degree row redundant, which contradicts the minimum
number of conditions at an extreme point.
-/

namespace Chvatal.V49.Ten.Round

open Finset
open scoped Classical

variable {X I : Type*} [DecidableEq X] [DecidableEq I] {U : Finset I} {A : Finset X}
    {E : I → Finset X} {w : I → ℝ} {b : X → ℕ}

private lemma count_both (F : Finset I) (E : I → Finset X) (Q : Finset (Setoid X))
    (A : Finset X) (h : ∀ d : I → ℝ, (∀ R ∈ Q, ∑ i ∈ delta F E R, d i = 0) →
      (∀ x ∈ A, ∑ i ∈ hits F E x, d i = 0) → ∀ i ∈ F, d i = 0) :
    F.card ≤ Q.card + A.card := by
  let R : ↥Q ⊕ ↥A → Finset I := Sum.elim (fun p ↦ delta F E p.val) (fun x ↦ hits F E x.val)
  have hc := row_count F R (fun d hd ↦ h d
    (fun p hp ↦ hd (.inl ⟨p,hp⟩)) (fun x hx ↦ hd (.inr ⟨x,hx⟩)))
  simpa only [Fintype.card_sum,Fintype.card_coe] using hc

omit [DecidableEq I] in
private lemma redundant {F : Finset I} {x : X} {d : I → ℝ}
    (hx : x ∈ A) (hall : ∀ i ∈ F, (A ∩ E i).card = 3)
    (htotal : ∑ i ∈ F, d i = 0)
    (hd : ∀ y ∈ A.erase x, ∑ i ∈ hits F E y, d i = 0) :
    ∀ y ∈ A, ∑ i ∈ hits F E y, d i = 0 := by
  have he : (∑ y ∈ A, ∑ i ∈ hits F E y, d i) = 0 := by
    rw [incidence_sum]
    calc
      _ = ∑ i ∈ F, 3 * d i := sum_congr rfl fun i hi ↦ by rw [hall i hi]; norm_num
      _ = 0 := by rw [← mul_sum,htotal,mul_zero]
  rw [← add_sum_erase _ _ hx,sum_eq_zero hd,add_zero] at he
  intro y hy
  by_cases h : y = x
  · exact h.symm ▸ he
  · exact hd y (mem_erase.mpr ⟨h,hy⟩)

theorem release [Fintype X] [Nonempty X] (hsize : ∀ i ∈ U, (E i).card ≤ 3)
    (hw : ∀ i ∈ U, 0 ≤ w i ∧ w i ≤ 1) (hv : Valid U E w)
    (hd : ∀ x ∈ A, (∑ i ∈ hits U E x, w i) ≤ b x)
    (hr : Rigid U E w A) (hne : (frac U w).Nonempty) :
    ∃ x ∈ A, (hits (live U w) E x).card ≤ b x + 2 := by
  by_contra! hbig
  let F := frac U w
  obtain ⟨Q,hq,_,hspan⟩ := row_basis U E w F hw (fun _ ↦ mem_frac) hv
  obtain ⟨ha,hfull⟩ := active_bound hsize hw hd hbig
  have hc : F.card ≤ Q.card + A.card := count_both F E Q A fun d h hp ↦
    hr d (hspan d h).1 hp
  have hc' : (F.card : ℝ) ≤ Q.card + (A.card : ℝ) := by exact_mod_cast hc
  change (A.card : ℝ) ≤ F.card - ∑ i ∈ F, w i at ha
  have heq : (Q.card : ℝ) = ∑ i ∈ F, w i := by linarith only [hq,ha,hc']
  have hea : (A.card : ℝ) = F.card - ∑ i ∈ F, w i := by linarith only [hq,ha,hc']
  have hall := hfull hea
  have hlt : (∑ i ∈ F, w i) < F.card := by
    have hh : (∑ i ∈ F, w i) < ∑ _i ∈ F, (1 : ℝ) :=
      sum_lt_sum_of_nonempty hne fun i hi ↦ (mem_frac.mp hi).2.2
    simpa using hh
  have hap : 0 < (A.card : ℝ) := by linarith only [hea,hlt]
  obtain ⟨x,hx⟩ := card_pos.mp (Nat.cast_pos.mp hap)
  have hc'' : F.card ≤ Q.card + (A.erase x).card := by
    apply count_both F E Q (A.erase x)
    intro d h hp
    obtain ⟨hp',hs⟩ := hspan d h
    exact hr d hp' (redundant hx hall (hs heq) hp)
  have hcard : F.card = Q.card + A.card := by
    exact_mod_cast (show (F.card : ℝ) = Q.card + (A.card : ℝ) by linarith only [heq,hea])
  rw [card_erase_of_mem hx] at hc''
  have := card_pos.mpr (show A.Nonempty from ⟨x,hx⟩)
  omega

end Chvatal.V49.Ten.Round

end

/- Chvatal.V49.Ten.Round -/
section

/-!
# Rounding with a loss of two incidences

Choose a point with as many tight inequalities as possible. If it is
fractional, release a degree constraint at a vertex with at most two
extra positive coordinates. Subsequent choices never restore a zero.
Induction on the active set therefore preserves the promised bound.
-/

namespace Chvatal.V49.Ten

open Finset
open scoped Classical

variable {X I : Type*} [DecidableEq X] {U : Finset I} {A : Finset X}
    {E : I → Finset X} {w : I → ℝ} {b : X → ℕ}

namespace Round

private theorem integral (hw : ∀ i ∈ U, 0 ≤ w i ∧ w i ≤ 1) (hv : Valid U E w)
    (hd : ∀ x ∈ A, (∑ i ∈ hits U E x, w i) ≤ b x)
    (hn : ¬ (frac U w).Nonempty) :
    (∀ R, parts R ≤ (delta (live U w) E R).card + 1) ∧
    (∀ x ∈ A, (hits (live U w) E x).card ≤ b x + 2) := by
  have one (i) (hi : i ∈ live U w) : w i = 1 := by
    obtain ⟨hu,hp⟩ := mem_filter.mp hi
    exact le_antisymm (hw i hu).2 (le_of_not_gt fun h ↦
      hn ⟨i,mem_frac.mpr ⟨hu,hp,h⟩⟩)
  constructor
  · intro R
    have he : weight U E w R = ((delta (live U w) E R).card : ℝ) := by
      have hh : (∑ i ∈ delta (live U w) E R, w i) = weight U E w R := by
        apply sum_subset (filter_subset_filter _ (filter_subset _ _))
        intro i hi hnot
        obtain ⟨hu,hc⟩ := mem_delta.mp hi
        exact le_antisymm (le_of_not_gt fun h ↦ hnot
          (mem_delta.mpr ⟨mem_filter.mpr ⟨hu,h⟩,hc⟩)) (hw i hu).1
      rw [← hh,sum_congr rfl (fun i hi ↦ one i (mem_delta.mp hi).1)]
      simp
    have hh := hv R
    rw [he,sub_le_iff_le_add] at hh
    exact_mod_cast hh
  · intro x hx
    have hs : hits (live U w) E x ⊆ hits U E x := filter_subset_filter _ (filter_subset _ _)
    have hh := (sum_le_sum_of_subset_of_nonneg hs
      (fun i hi _ ↦ (hw i (mem_filter.mp hi).1).1)).trans (hd x hx)
    have hone (i) (hi : i ∈ hits (live U w) E x) : w i = 1 := one i (mem_filter.mp hi).1
    rw [sum_congr rfl hone] at hh
    have h : (hits (live U w) E x).card ≤ b x := by simpa using hh
    exact h.trans (Nat.le_add_right _ _)

theorem iterate [Fintype X] [Nonempty X] [DecidableEq I]
    (hsize : ∀ i ∈ U, (E i).card ≤ 3) (hw : ∀ i ∈ U, 0 ≤ w i ∧ w i ≤ 1)
    (hv : Valid U E w) (hd : ∀ x ∈ A, (∑ i ∈ hits U E x, w i) ≤ b x) :
    ∃ J ⊆ live U w, (∀ R, parts R ≤ (delta J E R).card + 1) ∧
      (∀ x ∈ A, (hits J E x).card ≤ b x + 2) := by
  induction A using Finset.strongInductionOn generalizing w with
  | _ A ih =>
    obtain ⟨z,hz,hv',hd',hsub,hr⟩ := extreme hw hv hd
    by_cases hn : (frac U z).Nonempty
    · obtain ⟨x,hx,hsmall⟩ := release hsize hz hv' hd' hr hn
      obtain ⟨J,hJ,hpart,hdeg⟩ := ih (A.erase x) (erase_ssubset hx) hz hv'
        (fun y hy ↦ hd' y (mem_erase.mp hy).2)
      refine ⟨J,hJ.trans hsub,hpart,?_⟩
      intro y hy
      by_cases he : y = x
      · subst y
        exact (card_le_card (filter_subset_filter _ hJ)).trans hsmall
      · exact hdeg y (mem_erase.mpr ⟨he,hy⟩)
    · exact ⟨live U z,hsub,integral hz hv' hd' hn⟩

end Round

/-- The selected indices still cross every partition at least one fewer
times than its number of parts. Each vertex pays at most two above its
original integral bound. -/
theorem rounding [Fintype X] [Nonempty X] [DecidableEq I]
    (hsize : ∀ i ∈ U, (E i).card ≤ 3) (hw : ∀ i ∈ U, 0 ≤ w i ∧ w i ≤ 1)
    (hv : Valid U E w) (hd : ∀ x, (∑ i ∈ U.filter (fun i ↦ x ∈ E i), w i) ≤ b x) :
    ∃ J ⊆ U, (∀ R, parts R ≤ (delta J E R).card + 1) ∧
      (∀ x, (J.filter fun i ↦ x ∈ E i).card ≤ b x + 2) := by
  obtain ⟨J,hJ,hp,hb⟩ := Round.iterate (A := univ) (b := b) hsize hw hv (fun x _ ↦ hd x)
  exact ⟨J,hJ.trans (filter_subset _ _),hp,fun x ↦ hb x (mem_univ _)⟩

end Chvatal.V49.Ten

end

/- Chvatal.V49.Ten.Solve -/
section

/-!
# From fractional incidence bounds to a choice in the terminal family

Every allocated request consumes one of the nine available incidences.
The residual weighted degree uses at most seven minus this number, so
the extra two incidences in the rounding lemma are affordable.
-/

namespace Chvatal.V49.Ten

open Finset
open scoped Classical

variable {X I : Type*} [Fintype X] [Nonempty X] [DecidableEq I]
    {P U Y : Finset I} {E : I → Finset X}

theorem Projected.integral (d : Projected P U Y E) : Allocated P U E := by
  by_cases hx : Fintype.card X ≤ 2
  · exact d.small_case hx
  obtain ⟨a,w,ha,hb,hw,hv,hd⟩ := d.fractional (by omega)
  obtain ⟨J,hJU,hpart,hdeg⟩ := rounding (b := fun x ↦ 7 - assigned a x) d.size hw hv hd
  refine ⟨a,J,ha,hJU,hpart,?_⟩
  intro x
  have he : (incident J E x).card ≤ 7 - assigned a x + 2 := hdeg x
  have hh := hb x
  omega

namespace Network.Family

variable {V K : Type*} [Finite V] [Finite K] {M : Family V K} {y : V} {D : Set K}

theorem Request.choose (p : M.Request y D) (h : M.Valid) : ∃ C, M.Chosen y D C := by
  let := Fintype.ofFinite V
  let := Fintype.ofFinite K
  have : Nonempty (M.Remaining y) := p.other.to_subtype
  exact p.lift (p.project h).integral

end Network.Family

end Chvatal.V49.Ten

/-!
# Solving the terminal network

The prescription is carried on individual edge labels through all
contractions. A singleton prescription then gives connectivity of the
whole terminal set.
-/

namespace Chvatal.V49.Ten.Network

variable {V E : Type*} {N : Network V E} {y : V} {B S : Set E}

lemma Solution.all (q : N.Solution y B S) (reg : N.Regular) (p : N.Prescription y B)
    (c : V → Bool) (hc : ∀ e ∈ S, Same c (N.ends e)) : Same c N.term := by
  obtain ⟨e, he⟩ := p.some
  obtain ⟨z, hn, heq⟩ := reg.mate (p.allowed he)
  have hz : z ∈ N.ends e := by rw [heq]; exact .inr rfl
  have hs : e ∈ S ∩ N.inc y := q.prescribed.symm ▸ he
  have color (x) (hx : x ∈ N.term) : c x = c z := by
    by_cases h : x = y
    · exact h.symm ▸ hc _ hs.1 _ hs.2.2 _ hz
    · exact q.connected c (fun a ha _ ↦ hc a ha) _ ⟨h, .inl hx⟩ _
        ⟨hn.symm, .inr ⟨e, he, hz⟩⟩
  exact fun _ hx _ hu ↦ (color _ hx).trans (color _ hu).symm

variable [Finite V] [Finite E]

theorem solve (reg : N.Regular) (p : N.Prescription y B) : ∃ S, N.Solution y B S := by
  refine reduce ?_ N reg y B p
  intro M r hi x D pr
  have req : M.units.Request x (M.unitOf '' D) := by
    obtain ⟨z, hz, hn⟩ := pr.other
    exact ⟨pr.terminal, ⟨z, hz, hn⟩, Set.image_mono pr.allowed,
      (Set.ncard_image_le).trans pr.cap⟩
  obtain ⟨C, hC⟩ := req.choose (units_valid hi r pr)
  exact ⟨_, hC.realize hi r pr⟩

theorem Regular.connect (reg : N.Regular) (many : N.term.Nontrivial) :
    ∃ S ⊆ N.active, (∀ x, x ∉ N.term → Even (S ∩ N.inc x).ncard) ∧
      ∀ c, (∀ e ∈ S, Same c (N.ends e)) → Same c N.term := by
  obtain ⟨y, hy, z, hz, hn⟩ := many
  obtain ⟨e, he⟩ := (Set.ncard_pos (Set.toFinite _)).mp
    (show 0 < (N.inc y).ncard by rw [reg.large _ hy]; decide)
  have pr : N.Prescription y {e} :=
    ⟨hy, ⟨z, hz, hn.symm⟩, Set.singleton_subset_iff.mpr he, Set.singleton_nonempty _, by simp⟩
  obtain ⟨S, hS⟩ := solve reg pr
  exact ⟨S, hS.sub, hS.even, hS.all reg pr⟩

end Chvatal.V49.Ten.Network

end

/- Chvatal.V49.Ten.Trees -/
section

open Chvatal.Access

/-!
# Ten labelled trees

Use a separate copy of the vertex set for each tree. An occurrence of
a designated leaf maps to the terminal of its label. Each tree embeds
in this multigraph, with all edge labels retained separately.
-/

namespace Chvatal.V49.Ten

open SimpleGraph
open scoped Classical

variable {V A : Type*} {G : SimpleGraph V} {X : Set V}

structure LabelTrees (G : SimpleGraph V) (X : Set V) (A : Type*) where
  core : Fin 10 → Set V
  tree : ∀ i, ExitTree G X (core i)
  leaf : Fin 10 → A ↪ V
  mem : ∀ i a, leaf i a ∈ X

namespace LabelTrees

abbrev Vertex (V A : Type*) := (Fin 10 × V) ⊕ A

abbrev Edge (V : Type*) := Fin 10 × Sym2 V

variable (T : LabelTrees G X A) {x z : V} {i j : Fin 10} {a : A}

noncomputable def mark (i : Fin 10) (x : V) : Vertex V A :=
  if h : x ∈ Set.range (T.leaf i) then .inr h.choose else .inl (i, x)

lemma mark_leaf (i : Fin 10) (a : A) : T.mark i (T.leaf i a) = .inr a := by
  have hm : T.leaf i a ∈ Set.range (T.leaf i) := ⟨a, rfl⟩
  rw [mark, dite_eq_left hm, (T.leaf i).injective hm.choose_spec]

lemma mark_inr : T.mark i x = .inr a ↔ x = T.leaf i a := by
  refine ⟨?_, fun eq ↦ eq.symm ▸ T.mark_leaf i a⟩
  unfold mark
  split
  · rename_i h
    intro he
    exact h.choose_spec.symm.trans (congrArg (T.leaf i) (Sum.inr.inj he))
  · simp

lemma mark_inl (h : T.mark j z = .inl (i, x)) : j = i ∧ z = x := by
  unfold mark at h
  split at h
  · contradiction
  · exact Prod.mk.inj (Sum.inl.inj h)

lemma mark_inj (i : Fin 10) : Function.Injective (T.mark i) := by
  intro x z eq
  cases h : T.mark i z with
  | inl v => exact (T.mark_inl (eq.trans h)).2.trans (T.mark_inl h).2.symm
  | inr a => exact (T.mark_inr.mp (eq.trans h)).trans (T.mark_inr.mp h).symm

noncomputable def net : Network (Vertex V A) (Edge V) where
  active := {p | p.2 ∈ (T.tree p.1).graph.edgeSet}
  ends p := T.mark p.1 '' (p.2 : Set V)
  term := Set.range Sum.inr

lemma ends (i : Fin 10) (x z : V) :
    T.net.ends (i, s(x, z)) = {T.mark i x, T.mark i z} := by
  change T.mark i '' (s(x, z) : Set V) = _
  rw [Sym2.coe_mk, Set.image_pair]

lemma pair (e : Edge V) (h : e ∈ T.net.active) :
    ∃ u v, u ≠ v ∧ T.net.ends e = {u, v} := by
  obtain ⟨i, e⟩ := e
  induction e using Sym2.ind with
  | _ x z =>
    have he : (T.tree i).graph.Adj x z := h
    exact ⟨_, _, (T.mark_inj i).ne he.ne, T.ends i x z⟩

lemma at_label {e : Sym2 V} (h : (i, e) ∈ T.net.inc (.inr a)) :
    ∃ z, (T.tree i).graph.Adj (T.leaf i a) z ∧ e = s(T.leaf i a, z) := by
  obtain ⟨ha, x, hx, hx'⟩ := h
  change T.mark i x = .inr a at hx'
  obtain rfl := T.mark_inr.mp hx'
  obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.mp hx
  exact ⟨z, ha, rfl⟩

lemma at_copy {e : Sym2 V} (h : (j, e) ∈ T.net.inc (.inl (i, x))) :
    j = i ∧ ∃ z, (T.tree i).graph.Adj x z ∧ e = s(x, z) := by
  obtain ⟨ha, u, hu, he⟩ := h
  obtain ⟨rfl, rfl⟩ := T.mark_inl he
  obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.mp hu
  exact ⟨rfl, z, ha, rfl⟩

end LabelTrees

end Chvatal.V49.Ten

/-!
# Degrees and cuts of the ten trees

A cut separating labels contains an edge of every tree. The same
argument on a single leaf supplies its incident edge in each tree.
-/

namespace Chvatal.V49.Ten.LabelTrees

open SimpleGraph

variable {V A : Type*} {G : SimpleGraph V} {X : Set V} {x z : V}

lemma cross (h : G.Reachable x z) {B : Set V} (hx : x ∈ B) (hz : z ∉ B) :
    ∃ u v, G.Adj u v ∧ u ∈ B ∧ v ∉ B := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact (hz hx).elim
  | @cons u v w e _ ih =>
    by_cases h : v ∈ B
    · exact ih h hz
    · exact ⟨_, _, e, hx, h⟩

variable (T : LabelTrees G X A)

lemma nontrivial [Nontrivial A] : T.net.term.Nontrivial := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne A
  exact ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, fun h ↦ hab (Sum.inr.inj h)⟩

lemma cuts [Finite V] (B : Set (Vertex V A)) (h : T.net.split B) : 10 ≤ (T.net.cut B).ncard := by
  obtain ⟨⟨_, ⟨a, rfl⟩, ha⟩, _, ⟨b, rfl⟩, hb⟩ := h
  have eq : Prod.fst '' T.net.cut B = Set.univ := by
    refine Set.eq_univ_of_forall fun i ↦ ?_
    have hr := (T.tree i).connected _ (T.mem i a) _ (T.mem i b)
    have h₁ : T.leaf i a ∈ T.mark i ⁻¹' B := by rw [Set.mem_preimage, T.mark_leaf]; exact ha
    have h₂ : T.leaf i b ∉ T.mark i ⁻¹' B := by rw [Set.mem_preimage, T.mark_leaf]; exact hb
    obtain ⟨u, v, he, hu, hv⟩ := cross hr h₁ h₂
    exact ⟨(i, s(u, v)), ⟨⟨he, _, ⟨u, Sym2.mem_mk_left _ _, rfl⟩, hu⟩,
      he, _, ⟨v, Sym2.mem_mk_right _ _, rfl⟩, hv⟩, rfl⟩
  have hi : (Prod.fst '' T.net.cut B).ncard ≤ (T.net.cut B).ncard := Set.ncard_image_le
  rwa [eq, Set.ncard_univ, Nat.card_fin] at hi

lemma large [Finite V] [Nontrivial A] (a : A) : (T.net.inc (.inr a)).ncard = 10 := by
  obtain ⟨b, hn⟩ := exists_ne a
  have eq : Prod.fst '' T.net.inc (.inr a) = Set.univ := by
    refine Set.eq_univ_of_forall fun i ↦ ?_
    have hr := (T.tree i).connected _ (T.mem i a) _ (T.mem i b)
    obtain ⟨u, v, he, hu, _⟩ := cross (B := {T.leaf i a}) hr rfl ((T.leaf i).injective.ne hn)
    exact ⟨(i, s(u, v)), ⟨he, u, Sym2.mem_mk_left _ _, T.mark_inr.mpr hu⟩, rfl⟩
  have hi : Set.InjOn Prod.fst (T.net.inc (.inr a)) := by
    rintro ⟨i, e⟩ he ⟨j, f⟩ hf eq
    change i = j at eq
    subst j
    obtain ⟨u, hu, rfl⟩ := T.at_label he
    obtain ⟨v, hv, rfl⟩ := T.at_label hf
    have h₁ := Set.ncard_le_one_iff_subsingleton.mp ((T.tree i).leaves _ (T.mem i a))
    rw [show u = v from h₁ hu hv]
  rw [← hi.ncard_image, eq, Set.ncard_univ, Nat.card_fin]

lemma small [Finite V] (i : Fin 10) (x : V) : (T.net.inc (.inl (i, x))).ncard ≤ 3 := by
  let f (z : V) := (i, s(x, z))
  have sub : T.net.inc (.inl (i, x)) ⊆ f '' (T.tree i).graph.neighborSet x := by
    rintro ⟨j, e⟩ he
    obtain ⟨rfl, z, hz, rfl⟩ := T.at_copy he
    exact ⟨z, hz, rfl⟩
  exact (Set.ncard_le_ncard sub).trans ((Set.ncard_image_le).trans ((T.tree i).degree x))

lemma regular [Finite V] [Nontrivial A] : T.net.Regular := by
  refine ⟨T.pair, ?_, ?_, T.cuts⟩
  · rintro _ ⟨a, rfl⟩
    exact T.large a
  · rintro (⟨i,x⟩ | a) hn
    · exact T.small i x
    · exact (hn ⟨a, rfl⟩).elim

end Chvatal.V49.Ten.LabelTrees

/-!
# Reading connectivity from the extracted paths

A path found by the degree-two decomposition uses all edges at each
of its vertices. Two distinct leaves connected by selected edges must
therefore be ends of the same extracted path. This also handles unused
isolated leaves and components without a leaf.
-/

namespace Chvatal.V49.Ten

open SimpleGraph

variable {V : Type*} {G H : SimpleGraph V} {X E : Set V} {Q : Set (SwitchPath G)}
    {x y : V} [Finite V]

structure Tracks (H : SimpleGraph V) (Q : Set (SwitchPath G)) (X : Set V) : Prop where
  inside : ∀ p ∈ Q, p.graph ≤ H
  degree : ∀ x, (H.neighborSet x).ncard ≤ 2
  leaf : ∀ x ∈ X, (H.neighborSet x).ncard ≤ 1
  ends : pairedEnds Q = {x | (H.neighborSet x).ncard % 2 = 1}
  sub : pairedEnds Q ⊆ X

namespace Tracks

variable (h : Tracks H Q X) {p : SwitchPath G}
include h

lemma saturated (hp : p ∈ Q) (hx : x ∈ p.vertices) (he : H.Adj x y) :
    y ∈ p.vertices := by
  have eq : p.graph.neighborSet x = H.neighborSet x := by
    refine Set.eq_of_subset_of_ncard_le (fun _ e ↦ h.inside _ hp e) ?_
    by_cases hm : x ∈ p.ends
    · rw [p.degree_end hm]
      exact h.leaf _ (h.sub ⟨_, hp, hm⟩)
    · rw [p.degree_internal hx hm]
      exact h.degree _
  have hm : y ∈ p.graph.neighborSet x := eq.symm ▸ (show y ∈ H.neighborSet x from he)
  exact p.vertex_of_adj (Adj.symm hm)

lemma stays (hp : p ∈ Q) (hx : x ∈ p.vertices) (hr : H.Reachable x y) :
    y ∈ p.vertices := by
  rw [reachable_iff_reflTransGen] at hr
  induction hr with
  | refl => exact hx
  | tail _ e ih => exact h.saturated hp ih e

lemma same {c : V → Bool} (hc : Agrees Q c) (hx : x ∈ X) (hy : y ∈ X)
    (hr : H.Reachable x y) : c x = c y := by
  by_cases hn : x = y
  · rw [hn]
  obtain ⟨u, v, he, hu, _⟩ := LabelTrees.cross (B := {x}) hr rfl (Ne.symm hn)
  have he' : v ∈ H.neighborSet x := (show u = x from hu) ▸ he
  have pos := (Set.ncard_pos (Set.toFinite _)).mpr (show (H.neighborSet x).Nonempty from ⟨v, he'⟩)
  have low := h.leaf _ hx
  have hm : x ∈ pairedEnds Q := by
    rw [h.ends, Set.mem_ofPred_eq]
    omega
  obtain ⟨p, hp, hx'⟩ := hm
  have hv := h.stays hp (p.ends_subset hx') hr
  refine hc p hp x hx' y ?_
  by_contra hy'
  have sub : p.graph.neighborSet y ⊆ H.neighborSet y := fun _ e ↦ h.inside _ hp e
  have le := (Set.ncard_le_ncard sub).trans (h.leaf _ hy)
  rw [p.degree_internal hv hy'] at le
  omega

lemma extend {c : V → Bool} (hc : Agrees Q c) :
    ∃ d : V → Bool, (∀ x ∈ X, d x = c x) ∧ ∀ x y, H.Adj x y → d x = d y := by
  classical
  let d (x : V) := decide (∃ z ∈ X, H.Reachable x z ∧ c z = true)
  refine ⟨d, ?_, ?_⟩
  · intro x hx
    apply Bool.eq_iff_iff.mpr
    rw [show d x = true ↔ _ from decide_eq_true_iff]
    exact ⟨by rintro ⟨z, hz, hr, he⟩; exact (h.same hc hx hz hr).trans he,
      fun he ↦ ⟨x, hx, Reachable.rfl, he⟩⟩
  · intro x y he
    apply Bool.eq_iff_iff.mpr
    simp only [d, decide_eq_true_iff]
    constructor
    · rintro ⟨z, hz, hr, hz'⟩
      exact ⟨z, hz, he.symm.reachable.trans hr, hz'⟩
    · rintro ⟨z, hz, hr, hz'⟩
      exact ⟨z, hz, he.reachable.trans hr, hz'⟩

end Tracks

lemma ExitTree.extract (T : ExitTree G X E) (sub : H ≤ T.graph)
    {Y : Set V} (hy : Y ⊆ X) (parity : ∀ z, z ∉ Y → Even (H.neighborSet z).ncard) :
    ∃ Q : Set (SwitchPath G), Bundle X E Q ∧ pairedEnds Q ⊆ Y ∧ Tracks H Q X := by
  let D := {x | (H.neighborSet x).ncard % 2 = 1}
  have hs : D ⊆ Y := by
    intro x hx
    by_contra hn
    have := Nat.even_iff.mp (parity x hn)
    change (H.neighborSet x).ncard % 2 = 1 at hx
    omega
  have le (x) := Set.ncard_le_ncard
    (show H.neighborSet x ⊆ T.graph.neighborSet x from fun _ e ↦ sub e)
  have leaf (x) (hx : x ∈ X) := (le x).trans (T.leaves _ hx)
  have deg (x) : (H.neighborSet x).ncard ≤ 2 := by
    by_cases hx : x ∈ Y
    · exact (leaf _ (hy hx)).trans (by decide)
    have := Nat.even_iff.mp (parity _ hx)
    have := (le x).trans (T.degree x)
    omega
  obtain ⟨Q, hQ, hsub⟩ := decompose H (sub.trans T.sub) D (fun _ ↦ Iff.rfl) deg
  have bundle := T.bundle hQ (hs.trans hy) (fun p hp ↦ (hsub p hp).trans sub)
  exact ⟨Q, bundle, hQ.ends.le.trans hs, hsub, deg, leaf, hQ.ends, bundle.ends⟩

end Chvatal.V49.Ten

/-!
# Splitting the terminals

Edges selected in the network give a subgraph in each original tree.
At the ordinary vertices this operation preserves the selected degree.
Colors on the subgraphs agreeing at the terminals give a single color
on the selected network.
-/

namespace Chvatal.V49.Ten.LabelTrees

open SimpleGraph

variable {V A : Type*} {G : SimpleGraph V} {X : Set V} {S : Set (Edge V)}
    {T : LabelTrees G X A}

def project (S : Set (Edge V)) (i : Fin 10) : SimpleGraph V :=
  fromEdgeSet {e | (i, e) ∈ S}

lemma project_sub (hs : S ⊆ T.net.active) (i : Fin 10) :
    project S i ≤ (T.tree i).graph := fun _ _ he ↦ hs he.1

lemma degree (hs : S ⊆ T.net.active) (i : Fin 10) (x : V)
    (hx : x ∉ Set.range (T.leaf i)) :
    ((project S i).neighborSet x).ncard = (S ∩ T.net.inc (.inl (i, x))).ncard := by
  let f (z : V) := (i, s(x, z))
  have hi : Function.Injective f := by
    intro u v eq
    exact Sym2.congr_right.mp (congrArg Prod.snd eq)
  have he : f '' (project S i).neighborSet x = S ∩ T.net.inc (.inl (i, x)) := by
    ext ⟨j, e⟩
    constructor
    · rintro ⟨u, hu, eq⟩
      change (i, s(x, u)) = (j, e) at eq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      have hm : T.mark i x = .inl (i, x) := by simp [mark, hx]
      exact ⟨hu.1, hs hu.1, x, Sym2.mem_mk_left _ _, hm⟩
    · rintro ⟨he, he'⟩
      obtain ⟨h, u, hu, h'⟩ := T.at_copy he'
      subst j e
      exact ⟨u, ⟨he, hu.ne⟩, rfl⟩
  rw [← he, Set.ncard_image_of_injective _ hi]

lemma color (hs : S ⊆ T.net.active)
    (connect : ∀ c, (∀ e ∈ S, Network.Same c (T.net.ends e)) → Network.Same c T.net.term)
    (d : Fin 10 → V → Bool) (c : A → Bool)
    (leaves : ∀ i a, d i (T.leaf i a) = c a)
    (adj : ∀ i x y, (project S i).Adj x y → d i x = d i y)
    (a b : A) : c a = c b := by
  let f : Vertex V A → Bool := Sum.elim (fun p ↦ d p.1 p.2) c
  have hm (i x) : f (T.mark i x) = d i x := by
    by_cases h : x ∈ Set.range (T.leaf i)
    · obtain ⟨u, rfl⟩ := h
      rw [T.mark_leaf, leaves]
      rfl
    · simp [mark, h, f]
  refine connect f ?_ _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  rintro ⟨i, e⟩ he
  induction e using Sym2.ind with
  | _ x z =>
    have h : (T.tree i).graph.Adj x z := hs he
    have eq := adj i x z ⟨he, h.ne⟩
    rw [T.ends]
    rintro u (rfl | rfl) v (rfl | rfl) <;> simp only [hm] <;> first | rfl | exact eq | exact eq.symm

end Chvatal.V49.Ten.LabelTrees

/-!
# Allocating the 15 trees

The numbering here starts at zero. Trees 0 to 2 perform the doubling
rounds, tree 3 absorbs a small group, and trees 4 to 13 join the
large groups. Tree 14 pairs the unused exits.
-/

namespace Chvatal.V49.Ten

open SimpleGraph

universe u v

variable {V : Type u} {I : Type v} {G F : SimpleGraph V} {X E S T : Set V}

structure ExitSystem (G : SimpleGraph V) (X E : Set V) where
  core : Fin 15 → Set V
  tree : ∀ i, ExitTree G X (core i)
  separate : Pairwise fun i j ↦ Disjoint (core i) (core j)
  inside : ∀ i, core i ⊆ E
  avoid : Disjoint X E

namespace Supply

variable {W : I → Rooted G} {D : Reserved G E (Fin 15)} (C : Supply W S T D F)

def system [Finite V] (he : Disjoint S E) : ExitSystem G (exits C.choice) E where
  core := fun j ↦ (D.tree j).verts
  tree := C.exitTree
  separate := D.separate
  inside := D.contained
  avoid := he.mono_left (by
    rintro z ⟨b, hb⟩
    exact (C.choice b).inside_first ((C.choice b).item.switch.exits_subset hb))

end Supply

namespace ExitSystem

variable (P : ExitSystem G X E)

def area (n : ℕ) : Set V :=
  {z | ∃ j : Fin 15, n ≤ j.val ∧ j.val < 14 ∧ z ∈ P.core j}

lemma subset (n) : P.area n ⊆ E := by
  rintro z ⟨j, _, _, h⟩
  exact P.inside j h

lemma split (j : Fin 15) (hj : j.val < 14) :
    P.area j = P.core j ∪ P.area (j.val + 1) := by
  ext z
  constructor
  · rintro ⟨i, hi, hi', hz⟩
    rcases hi.eq_or_lt with he | h
    · exact .inl (Fin.ext he.symm ▸ hz)
    · exact .inr ⟨i, h, hi', hz⟩
  · rintro (hz | ⟨i, hi, hi', hz⟩)
    · exact ⟨j, le_rfl, hj, hz⟩
    · exact ⟨i, by omega, hi', hz⟩

lemma fresh (j : Fin 15) : Disjoint (P.core j) (P.area (j.val + 1)) := by
  refine Set.disjoint_left.mpr ?_
  rintro z hz ⟨i, hi, _, hw⟩
  exact Set.disjoint_left.mp (P.separate (by omega : j ≠ i)) hz hw

lemma fresh_last : Disjoint (P.area 0) (P.core 14) := by
  refine Set.disjoint_left.mpr ?_
  rintro z ⟨j, _, hj, hz⟩ hw
  exact Set.disjoint_left.mp (P.separate (by omega : j ≠ 14)) hz hw

variable [Finite V]

lemma stages (join : Full.{u,v} G X (P.area 4) 8) : Ready.{u,v} G X (P.area 0) 1 := by
  have catchup : Ready.{u,v} G X (P.area 3) (2^3) := by
    rw [show P.area 3 = P.core 3 ∪ P.area 4 from P.split 3 (by decide)]
    exact join.catch_up (P.tree 3) (P.avoid.mono_right (Set.union_subset
      (P.inside 3) (P.subset 4))) (P.fresh 3)
  have step (i : ℕ) (hi : i ≤ 3) : Ready.{u,v} G X (P.area i) (2^i) := by
    induction hi using Nat.decreasingInduction with
    | self => exact catchup
    | of_succ j hj ih =>
      let k : Fin 15 := ⟨j, by omega⟩
      have he : P.area j = P.core k ∪ P.area (j+1) := P.split k (by unfold k; simp; omega)
      rw [he]
      rw [pow_succ'] at ih
      exact ih.step (P.tree k) (P.avoid.mono_right (Set.union_subset
        (P.inside k) (P.subset _))) (P.fresh k)
  exact step 0 (by decide)

theorem finish [Finite I] (U : I → Set V) (h : Groups X U)
    (hu : pool U = X) (even : Even X.ncard) (join : Full.{u,v} G X (P.area 4) 8) :
    ∃ Q : Set (SwitchPath G), Bundle X E Q ∧ pairedEnds Q = X ∧ Joins U Q := by
  obtain ⟨Q, hQ, hj⟩ := P.stages join I U h (fun i _ _ ↦ .inl (h.minimum i))
  have hev : Even (X \ pairedEnds Q).ncard := by
    have ha := hQ.even
    have hc := Set.ncard_sdiff_add_ncard_of_subset hQ.ends
    rw [Nat.even_iff] at ha even ⊢
    omega
  obtain ⟨R, hR, he, _⟩ := (P.tree 14).pair Set.sdiff_subset hev
  have hin := Set.union_subset (P.subset 0) (P.inside 14)
  have hd : Disjoint (pairedEnds Q) (pairedEnds R) := by rw [he]; exact Set.disjoint_sdiff_right
  have all : pairedEnds (Q ∪ R) = X := by
    rw [pairedEnds_union, he, Set.union_sdiff_cancel hQ.ends]
  exact ⟨Q ∪ R, (hQ.union hR (P.avoid.mono_right hin) P.fresh_last hd).enlarge hin, all,
    all.le.trans hu.ge, fun c hc ha ↦ hj.connected c hc (fun p hp ↦ ha p (.inl hp))⟩

end ExitSystem

end Chvatal.V49.Ten

/-!
# Exit paths from a connection among the large groups

The only remaining connectivity input here concerns the 10 trees in
the middle of the construction. All other paths come from pairing
an even subset of the exits in a single tree.
-/

namespace Chvatal.V49.Ten

open SimpleGraph

universe u v

variable {V : Type u} {I : Type v} [Finite V] [Finite I] [Nonempty I]
    {G F : SimpleGraph V} {E S T : Set V}

theorem ExitSystem.exit_paths (W : I → CycleSwitch G)
    (disj : Pairwise fun i j ↦ Disjoint (W i).vertices (W j).vertices)
    (P : ExitSystem G (ExitLists.allExits W) E)
    (even : Even (Nat.card I)) (join : Full.{u,v} G (ExitLists.allExits W) (P.area 4) 8) :
    Nonempty (ExitPaths W E) := by
  let U (i) := (W i).exits
  have groups := groups_exits W disj
  obtain ⟨Q, hQ, ends, hj⟩ := P.finish U groups rfl (even_exits W disj even) join
  obtain ⟨K, hK, ht⟩ := (hj.links_connected groups).exists_isTree_le
  exact ⟨⟨Q, hQ, ends, K, ht, fun _ _ e ↦ (hK e).2⟩⟩

theorem Supply.exit_paths {W : I → Rooted G} {D : Reserved G E (Fin 15)}
    (C : Supply W S T D F) (se : Disjoint S E)
    (even : Even (Nat.card I)) (join : Full.{u,v} G (exits C.choice) ((Supply.system C se).area 4) 8) :
    Nonempty (ExitPaths (fun b ↦ (C.choice b).item.switch) E) := by
  refine ExitSystem.exit_paths _ ?_ (Supply.system C se) even join
  exact fun b c h ↦ (C.separate h).mono Set.subset_union_left Set.subset_union_left

end Chvatal.V49.Ten

end

/- Chvatal.V49.Ten.Paths -/
section

open Chvatal.Access

/-!
# Connecting labels by disjoint paths in the ten trees

The connectivity conclusion permits unused edges to be discarded
when we take a spanning tree. Each path is given in the ambient graph
and uses only edges of its specified tree.
-/

namespace Chvatal.V49.Ten.LabelTrees

open SimpleGraph

variable {V A : Type*} {G : SimpleGraph V} {X : Set V} (T : LabelTrees G X A)

structure Connects (Q : Fin 10 → Set (SwitchPath G)) : Prop where
  bundle : ∀ i, Bundle X (T.core i) (Q i)
  ends : ∀ i, pairedEnds (Q i) ⊆ Set.range (T.leaf i)
  inside : ∀ i p, p ∈ Q i → p.graph ≤ (T.tree i).graph
  connected : ∀ (d : Fin 10 → V → Bool) (c : A → Bool),
    (∀ i a, d i (T.leaf i a) = c a) → (∀ i, Agrees (Q i) (d i)) → ∀ a b, c a = c b

theorem connected_paths [Finite V] [Finite A] [Nontrivial A] : ∃ Q, T.Connects Q := by
  obtain ⟨S, hs, even, hc⟩ := T.regular.connect T.nontrivial
  have part (i : Fin 10) : ∃ Q : Set (SwitchPath G), Bundle X (T.core i) Q ∧
      pairedEnds Q ⊆ Set.range (T.leaf i) ∧ Tracks (project S i) Q X := by
    refine ExitTree.extract (T.tree i) (project_sub hs i) ?_ ?_
    · rintro _ ⟨a, rfl⟩
      exact T.mem i a
    · intro x hx
      rw [degree hs i _ hx]
      exact even _ (by rintro ⟨a, ha⟩; contradiction)
  choose Q hb he ht using part
  refine ⟨Q, hb, he, fun i p hp ↦ ((ht i).inside p hp).trans (project_sub hs i), ?_⟩
  intro d c hl ha
  choose f hf hf' using fun i ↦ (ht i).extend (ha i)
  exact color hs hc f c (fun i a ↦ (hf i _ (T.mem i a)).trans (hl i a)) hf'

end Chvatal.V49.Ten.LabelTrees

/-!
# Joining the groups with the middle trees

Each group reserves distinct leaves for the 10 trees. Their interiors
are disjoint because they lie in distinct cores. The labelled paths
therefore form a single bundle.
-/

namespace Chvatal.V49.Ten

open SimpleGraph

universe u v

variable {V : Type u} {A : Type v} {G : SimpleGraph V} {X E : Set V} {U : A → Set V}

theorem LabelTrees.Connects.merge {T : LabelTrees G X A} {Q : Fin 10 → Set (SwitchPath G)}
    (p : T.Connects Q) (h : Groups X U)
    (allowed : ∀ i a, T.leaf i a ∈ U a)
    (unique : ∀ a, Function.Injective fun i ↦ T.leaf i a)
    (disj : Pairwise fun i j ↦ Disjoint (T.core i) (T.core j))
    (sub : ∀ i, T.core i ⊆ E) (avoid : Disjoint X E) :
    Bundle X E (⋃ i, Q i) ∧ Joins U (⋃ i, Q i) := by
  have ends (i) (z) (hz : z ∈ pairedEnds (Q i)) : ∃ a, z = T.leaf i a := by
    obtain ⟨a, ha⟩ := p.ends i hz
    exact ⟨a, ha.symm⟩
  have hd : Pairwise fun i j ↦ Disjoint (pairedEnds (Q i)) (pairedEnds (Q j)) := by
    intro i j hn
    refine Set.disjoint_left.mpr fun z hi hj ↦ ?_
    obtain ⟨a, rfl⟩ := ends i z hi
    obtain ⟨b, he⟩ := ends j _ hj
    obtain rfl := h.unique (allowed i a) (he.symm ▸ allowed j b)
    exact hn (unique _ he)
  have he : pairedEnds (⋃ i, Q i) ⊆ pool U := by
    rintro z ⟨q, hq, hz⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hq
    obtain ⟨a, rfl⟩ := ends i z ⟨q, hi, hz⟩
    exact ⟨a, allowed i a⟩
  refine ⟨⟨Set.finite_iUnion (fun i ↦ (p.bundle i).finite), ?_, ?_, ?_, ?_⟩, he, ?_⟩
  · intro q hq r hr hn
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hq
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hr
    by_cases h : i = j
    · subst j
      exact (p.bundle i).disjoint hi hj hn
    have hu := (p.bundle i).union (p.bundle j)
      (avoid.mono_right (Set.union_subset (sub _) (sub _))) (disj h) (hd h)
    exact hu.disjoint (.inl hi) (.inr hj) hn
  · intro z hz
    obtain ⟨a, ha⟩ := he hz
    exact h.subset a ha
  · intro q hq z hz hn
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hq
    exact sub i ((p.bundle i).internal q hi _ hz hn)
  · intro q hq
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hq
    exact (p.bundle i).long _ hi
  · rintro c hc ha x ⟨a, hx⟩ y ⟨b, hy⟩
    let d (a) := c (T.leaf 0 a)
    have eq (a) (z) (hz : z ∈ U a) : c z = d a := hc a _ hz _ (allowed 0 a)
    have connected := p.connected (fun _ ↦ c) d (fun i a ↦ eq a _ (allowed i a))
      (fun i q hq ↦ ha q (Set.mem_iUnion.mpr ⟨i, hq⟩))
    exact (eq a x hx).trans ((connected a b).trans (eq b y hy).symm)

namespace ExitSystem

def middle (i : Fin 10) : Fin 15 := ⟨i.val + 4, by omega⟩

lemma middle_inj : Function.Injective middle := by
  intro i j h
  have : i.val + 4 = j.val + 4 := congrArg Fin.val h
  omega

theorem full [Finite V] (P : ExitSystem G X E) : Full.{u,v} G X (P.area 4) 8 := by
  classical
  intro A _ U h large
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact ⟨∅, Bundle.empty, Joins.trivial _⟩
  let := Fintype.ofFinite V
  have enough (a : A) : Nonempty (Fin 10 ↪ U a) := by
    refine Function.Embedding.nonempty_of_card_le ?_
    rw [Fintype.card_fin, Set.fintypeCard_eq_ncard]
    exact le_trans (by decide : 10 ≤ 8 + 2) (large a)
  let f (a : A) := (enough a).some
  let L (i : Fin 10) : A ↪ V :=
    ⟨fun a ↦ f a i, fun a b he ↦ h.unique (f a i).property
      ((show (f a i).val = (f b i).val from he).symm ▸ (f b i).property)⟩
  let T : LabelTrees G X A :=
    ⟨fun i ↦ P.core (middle i), fun i ↦ P.tree (middle i), L,
      fun i a ↦ h.subset a (f a i).property⟩
  obtain ⟨Q, hQ⟩ := T.connected_paths
  refine ⟨_, hQ.merge h (fun i a ↦ (f a i).property)
    (fun a _ _ he ↦ (f a).injective (Subtype.ext he))
    (fun _ _ hn ↦ P.separate (middle_inj.ne hn)) ?_ (P.avoid.mono_right (P.subset 4))⟩
  intro i z hz
  exact ⟨middle i, Nat.le_add_left _ _, by change i.val + 4 < 14; omega, hz⟩

end ExitSystem

end Chvatal.V49.Ten

/-!
# Exit paths and a tree on the switches

An even positive number of disjoint switches and the 15 trees through
their exits suffice. The second theorem applies this to the switches
and attachments already chosen by the supply lemma.
-/

namespace Chvatal.V49.Ten

open SimpleGraph

variable {V I : Type*} [Finite V] [Finite I] [Nonempty I]
    {G F : SimpleGraph V} {E S T : Set V}

theorem ExitSystem.paths (W : I → CycleSwitch G)
    (disj : Pairwise fun i j ↦ Disjoint (W i).vertices (W j).vertices)
    (P : ExitSystem G (ExitLists.allExits W) E) (even : Even (Nat.card I)) :
    Nonempty (ExitPaths W E) :=
  ExitSystem.exit_paths W disj P even P.full

theorem Supply.paths {W : I → Rooted G} {D : Reserved G E (Fin 15)}
    (C : Supply W S T D F) (se : Disjoint S E) (even : Even (Nat.card I)) :
    Nonempty (ExitPaths (fun b ↦ (C.choice b).item.switch) E) :=
  Supply.exit_paths C se even (Supply.system C se).full

end Chvatal.V49.Ten

end

/- Chvatal.V49.Ten.Prepared -/
section

/-!
# Accesses with the fifteen reserved trees

The output uses the same type of prepared switch family as the
qualitative proof. The number of trees enters only in the construction
of the paths joining the exits.
-/

namespace Chvatal.V49.Ten

open SimpleGraph Chvatal.Access

variable {V I : Type*} {G F : SimpleGraph V} {E S T : Set V}

theorem Supply.prepared [Finite V] [Finite I] [Nonempty I]
    {W : I → Rooted G} {D : Reserved G E (Fin 15)} (C : Supply W S T D F)
    (se : Disjoint (S ∪ T) E) (avoid : ∀ i, Disjoint (W i).tree.verts E)
    (even : Even (Nat.card I)) :
    ∃ M : Prepared G (fun i ↦ (W i).root.val) E, M.item = fun i ↦ (C.choice i).item := by
  obtain ⟨P⟩ := Chvatal.V49.Ten.Supply.paths C (se.mono_left Set.subset_union_left) even
  refine ⟨⟨fun i ↦ (C.choice i).item, C.separate, ?_, ?_, P⟩, rfl⟩
  · intro i hi
    exact Set.disjoint_left.mp (C.choice i).avoids (W i).root.property
      (.inl ((C.choice i).inside_first hi))
  · intro i
    exact (disjoint_sup_left.mpr ⟨avoid i, se⟩).mono_left (C.choice i).used

end Chvatal.V49.Ten

end
