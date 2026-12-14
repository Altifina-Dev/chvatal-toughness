import Chvatal.Access.Spare
import Chvatal.Access.OneLevel
import Chvatal.Conflict
import Mathlib.Data.Fintype.EquivFin

/-!
# Conflicts between pairs of remaining labels

At each label at most four incident units go in each of 100 bins.
Two edges conflict when they use the same bin at a common end.
An edge can therefore rule out choices from at most eight units.
-/

namespace Chvatal.Access.Network.Family

open scoped Classical

variable {V K : Type*} {M : Family V K}

structure Bins (M : Family V K) where
  bin : V → K → Fin 100
  small : ∀ x ∈ M.labels, ∀ i, {k | k ∈ M.list x ∧ bin x k = i}.ncard ≤ 4

lemma Spare.bins [Finite K] (h : M.Spare) : Nonempty (M.Bins) := by
  let := Fintype.ofFinite K
  have enough (x : M.labels) : Nonempty (M.list x ↪ Fin 100 × Fin 4) := by
    refine Function.Embedding.nonempty_of_card_le ?_
    rw [Set.fintypeCard_eq_ncard, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact h.degree _ x.property
  let f (x : M.labels) := (enough x).some
  let code (x : V) (k : K) :=
    if hk : x ∈ M.labels ∧ k ∈ M.list x then f ⟨x, hk.1⟩ ⟨k, hk.2⟩ else (0, 0)
  refine ⟨fun x k ↦ (code x k).1, fun x hx i ↦ ?_⟩
  refine le_trans (Set.ncard_le_ncard_of_injOn (fun k ↦ (code x k).2)
    (t := Set.univ) (fun _ _ ↦ Set.mem_univ _) ?_) (by simp)
  intro k hk t ht he
  have eq : code x k = code x t := Prod.ext (hk.2.trans ht.2.symm) he
  simp only [code, dite_eq_left (And.intro hx hk.1), dite_eq_left (And.intro hx ht.1)] at eq
  exact congrArg Subtype.val ((f ⟨x, hx⟩).injective eq)

abbrev Edge (M : Family V K) := {e : K × M.labels × M.labels //
  e.2.1.val ≠ e.2.2.val ∧ e.1 ∈ M.list e.2.1.val ∧ e.1 ∈ M.list e.2.2.val}

def graph (M : Family V K) : Conflict.Multigraph M.labels M.Edge :=
  ⟨fun e ↦ e.val.2.1, fun e ↦ e.val.2.2⟩

namespace Edge

variable (e : M.Edge)

def key := e.val.1

def ends : Set V := {(M.graph.src e).val, (M.graph.dst e).val}

lemma size : e.ends.ncard = 2 := Set.ncard_pair e.property.1

lemma sub : e.ends ⊆ M.members e.key := by
  rintro x (rfl | rfl)
  · exact ⟨e.val.2.1.property, e.property.2.1⟩
  · exact ⟨e.val.2.2.property, e.property.2.2⟩

end Edge

namespace Bins

variable (b : M.Bins)

def conflicts : Conflict.Conflicts M.Edge where
  rel e f := e ≠ f ∧ ∃ x ∈ e.ends, x ∈ f.ends ∧ b.bin x e.key = b.bin x f.key
  symm := by
    rintro e f ⟨hn, x, hx, hx', he⟩
    exact ⟨hn.symm, x, hx', hx, he.symm⟩
  irrefl := fun _ h ↦ h.1 rfl

def loss (e : M.Edge) := {k | ∃ x ∈ e.ends, k ∈ M.list x ∧ b.bin x k = b.bin x e.key}

def lost (H : Finset (M.Edge × M.Edge)) :=
  {k | ∃ p ∈ H, k ∈ b.loss p.1 ∪ b.loss p.2}

lemma loss_le [Finite V] [Finite K] (e : M.Edge) : (b.loss e).ncard ≤ 8 :=
  cover e.ends (fun x ↦ {k | k ∈ M.list x ∧ b.bin x k = b.bin x e.key})
    e.size.le fun _ hx ↦ b.small _ (e.sub hx).1 _

lemma lost_le [Finite V] [Finite K] (H : Finset (M.Edge × M.Edge)) :
    (b.lost H).ncard ≤ H.card * 16 := by
  apply cover (H : Set (M.Edge × M.Edge)) (fun p ↦ b.loss p.1 ∪ b.loss p.2) (by simp)
  intro p _
  exact (Set.ncard_union_le _ _).trans (Nat.add_le_add (b.loss_le _) (b.loss_le _))

lemma avoids {e f : M.Edge} (h : e.key ∉ b.loss f) : e ≠ f ∧ ¬ b.conflicts.rel e f := by
  constructor
  · rintro rfl
    exact h ⟨_, .inl rfl, e.property.2.1, rfl⟩
  · rintro ⟨_, x, hx, hx', he⟩
    exact h ⟨x, hx', (e.sub hx).2, he⟩

lemma safe {e : M.Edge} {H : Finset (M.Edge × M.Edge)} (h : e.key ∉ b.lost H) :
    b.conflicts.Safe H e := by
  intro p hp
  have h₁ := b.avoids (e := e) (f := p.1) (fun hk ↦ h ⟨p, hp, .inl hk⟩)
  have h₂ := b.avoids (e := e) (f := p.2) (fun hk ↦ h ⟨p, hp, .inr hk⟩)
  exact ⟨h₁.1, h₁.2, h₂⟩

end Bins

end Chvatal.Access.Network.Family
