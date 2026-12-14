import Chvatal.Cells.Tree
import Chvatal.Access.Rooted

/-!
# Disjoint rooted trees from an injective assignment

Each parent has p indexed children, and the assignment is injective
across parents. No root is a child. The vertices reached from a given
root have a unique level, which makes the reversed steps a rooted
forest. The last level consists of actual leaves of the subgraph.
-/

noncomputable section

namespace Chvatal.Cells

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {Q Y P : Set V} {p a : ℕ}

structure Branching (G : SimpleGraph V) (Q Y P : Set V) (p : ℕ) where
  child : ↥Y × Fin p ↪ V
  target : ∀ i, child i ∈ P
  adj : ∀ i, G.Adj i.1.val (child i)
  disjoint : Disjoint Q P

namespace Branching

variable (T : Branching G Q Y P p) {x y z : V} {q r : Q} {m n : ℕ}

def Step (x y : V) := ∃ i, i.1.val = x ∧ T.child i = y

theorem single (h : T.Step x z) (h' : T.Step y z) : x = y := by
  obtain ⟨i, rfl, hi⟩ := h
  obtain ⟨j, rfl, hj⟩ := h'
  rw [T.child.injective (hi.trans hj.symm)]

theorem in_P (h : T.Step x y) : y ∈ P := by
  obtain ⟨i, _, rfl⟩ := h
  exact T.target i

theorem step_adj (h : T.Step x y) : G.Adj x y := by
  obtain ⟨i, rfl, rfl⟩ := h
  exact T.adj i

def Reach (q : Q) : ℕ → V → Prop
  | 0, x => x = q.val
  | n+1, x => ∃ y, Reach q n y ∧ T.Step y x

theorem unique (h : T.Reach q m x) (h' : T.Reach r n x) : q = r ∧ m = n := by
  induction m generalizing n x with
  | zero =>
    have hx : x = q.val := h
    cases n with
    | zero => exact ⟨Subtype.ext (hx.symm.trans h'), rfl⟩
    | succ n =>
      obtain ⟨_, _, hs⟩ := h'
      exact (Set.disjoint_left.mp T.disjoint q.property (hx ▸ T.in_P hs)).elim
  | succ m ih =>
    obtain ⟨y, hy, hs⟩ := h
    cases n with
    | zero =>
      have hx : x = r.val := h'
      exact (Set.disjoint_left.mp T.disjoint r.property (hx ▸ T.in_P hs)).elim
    | succ n =>
      obtain ⟨z, hz, hs'⟩ := h'
      obtain ⟨he, he'⟩ := ih hy (T.single hs hs' ▸ hz)
      exact ⟨he, congrArg Nat.succ he'⟩

def depth (x : V) := if h : ∃ n, ∃ q, T.Reach q n x then h.choose else 0

theorem depth_eq (h : T.Reach q n x) : T.depth x = n := by
  have hh : ∃ m, ∃ r, T.Reach r m x := ⟨n, q, h⟩
  rw [depth, dite_eq_left hh]
  obtain ⟨r, hr⟩ := hh.choose_spec
  exact (T.unique hr h).2

def forest : Forest V where
  depth := T.depth
  parent x := if h : ∃ y, T.Step y x ∧ T.depth y < T.depth x then h.choose else x
  decreases x := by
    split
    · rename_i h
      exact fun _ => h.choose_spec.2
    · exact fun h => (h rfl).elim

theorem parent_eq (h : T.Reach q n x) (hs : T.Step x y) : T.forest.parent y = x := by
  have hh : ∃ z, T.Step z y ∧ T.depth z < T.depth y := by
    refine ⟨x, hs, ?_⟩
    rw [T.depth_eq h, T.depth_eq (show T.Reach q (n+1) y from ⟨_, h, hs⟩)]
    omega
  simp only [forest, dite_eq_left hh]
  exact T.single hh.choose_spec.1 hs

theorem parent_step (h : T.forest.parent x ≠ x) : T.Step (T.forest.parent x) x := by
  simp only [forest] at h ⊢
  split
  · rename_i hx
    exact hx.choose_spec.1
  · rename_i hx
    exact (h (by rw [dite_eq_right hx])).elim

variable [Fintype V]

def vertices (q : Q) (a : ℕ) := univ.filter fun x => ∃ n ≤ a, T.Reach q n x

theorem mem_vertices : x ∈ T.vertices q a ↔ ∃ n ≤ a, T.Reach q n x := by
  simp [vertices]

theorem rooted (q : Q) (a : ℕ) : T.forest.Rooted (T.vertices q a) q.val := by
  refine ⟨T.mem_vertices.mpr ⟨0, Nat.zero_le _, rfl⟩, ?_⟩
  intro x hx hne
  obtain ⟨n, hn, hh⟩ := T.mem_vertices.mp hx
  cases n with
  | zero => exact (hne hh).elim
  | succ n =>
    obtain ⟨y, hy, hs⟩ := hh
    rw [T.parent_eq hy hs]
    exact ⟨T.mem_vertices.mpr ⟨n, by omega, hy⟩, (T.step_adj hs).ne⟩

def sub (q : Q) (a : ℕ) : G.Subgraph where
  verts := ↑(T.vertices q a)
  Adj x y := x ∈ T.vertices q a ∧ y ∈ T.vertices q a ∧ x ≠ y ∧
    (T.forest.parent x = y ∨ T.forest.parent y = x)
  adj_sub := by
    rintro x y ⟨_, _, hn, he | he⟩
    · have h := T.step_adj (T.parent_step (fun h => hn (h.symm.trans he)))
      rw [he] at h
      exact h.symm
    · have h := T.step_adj (T.parent_step (fun h => hn (he.symm.trans h)))
      rwa [he] at h
  edge_vert := fun h => h.1
  symm := ⟨fun _ _ h => ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.symm⟩⟩

def tree (q : Q) (a : ℕ) : Chvatal.Access.Rooted G where
  tree := T.sub q a
  isTree := by
    have he : (T.sub q a).coe = T.forest.graph (T.vertices q a) := by
      ext x y
      change (x.val ∈ T.vertices q a ∧ y.val ∈ T.vertices q a ∧ x.val ≠ y.val ∧ _) ↔ _
      simp only [Forest.graph, show x.val ∈ T.vertices q a from x.property,
        show y.val ∈ T.vertices q a from y.property, true_and, ne_eq, Subtype.ext_iff]
    rw [he]
    exact T.forest.isTree (T.rooted _ _)
  root := ⟨q.val, (T.rooted q a).1⟩

theorem apart (a : ℕ) : Pairwise fun q r => Disjoint (T.tree q a).tree.verts
    (T.tree r a).tree.verts := by
  intro q r hne
  refine Set.disjoint_left.mpr ?_
  intro x hx hx'
  obtain ⟨_, _, h⟩ := T.mem_vertices.mp hx
  obtain ⟨_, _, h'⟩ := T.mem_vertices.mp hx'
  exact hne (T.unique h h').1

theorem contained (q : Q) (a : ℕ) : (T.tree q a).tree.verts ⊆ insert q.val P := by
  intro x hx
  obtain ⟨n, _, hn⟩ := T.mem_vertices.mp hx
  cases n with
  | zero => exact Or.inl hn
  | succ n =>
    obtain ⟨_, _, hs⟩ := hn
    exact Or.inr (T.in_P hs)

theorem last_leaf (h : T.Reach q a x) : x ∈ (T.tree q a).leaves := by
  refine ⟨T.mem_vertices.mpr ⟨a, le_rfl, h⟩, ?_⟩
  have hsub : ((T.tree q a).tree.neighborSet x) ⊆ {T.forest.parent x} := by
    rintro y ⟨_, hy, hn, he | he⟩
    · exact he.symm
    obtain ⟨m, hm, hy'⟩ := T.mem_vertices.mp hy
    have hl := T.forest.decreases y (fun he' => hn (he.symm.trans he'))
    rw [he] at hl
    change T.depth x < T.depth y at hl
    rw [T.depth_eq h, T.depth_eq hy'] at hl
    omega
  exact (Set.ncard_le_ncard hsub).trans_eq (Set.ncard_singleton _)

theorem leaves (q : Q) (h : ∀ n < a, ∀ x, T.Reach q n x → x ∈ Y) :
    p ^ a ≤ (T.tree q a).leaves.ncard := by
  let L (n : ℕ) := {x | T.Reach q n x}
  have hh (n : ℕ) (hn : n ≤ a) : p ^ n ≤ (L n).ncard := by
    induction n with
    | zero =>
      rw [pow_zero]
      exact (Set.ncard_pos (s := L 0)).mpr ⟨q.val, rfl⟩
    | succ n ih =>
      let f (z : ↥(L n) × Fin p) := T.child (⟨z.1.val, h n hn _ z.1.property⟩, z.2)
      have hi : Function.Injective f := by
        intro u v huv
        obtain ⟨he, he'⟩ := Prod.mk.inj (T.child.injective huv)
        exact Prod.ext (Subtype.ext (congrArg (fun z : Y => z.val) he)) he'
      have hs : Set.range f ⊆ L (n+1) := by
        rintro _ ⟨z, rfl⟩
        exact ⟨z.1.val, z.1.property, ⟨_, rfl, rfl⟩⟩
      have hb := Set.ncard_le_ncard hs
      rw [Set.ncard_range_of_injective hi, Nat.card_prod, Nat.card_fin, Nat.card_coe_set_eq] at hb
      rw [pow_succ]
      exact (Nat.mul_le_mul_right _ (ih (Nat.le_of_succ_le hn))).trans hb
  exact (hh a le_rfl).trans (Set.ncard_le_ncard fun _ hx => T.last_leaf hx)

end Branching

end Chvatal.Cells
