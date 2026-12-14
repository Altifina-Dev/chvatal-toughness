import Chvatal.Modules.Joined
import Chvatal.Access.Rooted

/-!
# Oriented traces of the joining paths

An oriented path is used through its two degree bounds and
its action on labels constant along the edges. This allows
using the same orientation after the short paths are placed
back in the ambient graph.
-/

namespace Chvatal.Modules

open Finset SimpleGraph ShortTrees
open scoped Classical

noncomputable section

universe u

variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {P L U : Finset V}
    {x y z : V} {p : Route V}

structure Arcs (G : SimpleGraph V) (U : Finset V) where
  step : V → V → Prop
  edge : ∀ {x y}, step x y → G.Adj x y
  support : ∀ {x y}, step x y → x ∈ U ∧ y ∈ U
  left : ∀ {x y z}, step x y → step x z → y = z
  right : ∀ {x y z}, step x z → step y z → x = y

structure Trace (G : SimpleGraph V) (U : Finset V) (x y : V) extends Arcs G U where
  start : x ∈ U
  stop : y ∈ U
  first : ∀ {z}, ¬step z x
  last : ∀ {z}, ¬step y z
  connected : ∀ c : V → Bool, (∀ a b, step a b → c a = c b) → ∀ v ∈ U, c v = c x

namespace Trace

def point (G : SimpleGraph V) (x : V) : Trace G {x} x x where
  step _ _ := False
  edge h := h.elim
  support h := h.elim
  left h := h.elim
  right h := h.elim
  start := mem_singleton_self _
  stop := mem_singleton_self _
  first := id
  last := id
  connected := fun c _ _ h ↦ congrArg c (mem_singleton.mp h)

def cons (T : Trace G U y z) (hx : x ∉ U) (he : G.Adj x y) :
    Trace G (insert x U) x z where
  step a b := (a = x ∧ b = y) ∨ T.step a b
  edge := by
    rintro a b (⟨rfl,rfl⟩ | h)
    · exact he
    · exact T.edge h
  support := by
    rintro a b (⟨rfl,rfl⟩ | h)
    · exact ⟨mem_insert_self _ _,mem_insert_of_mem T.start⟩
    · exact ⟨mem_insert_of_mem (T.support h).1,mem_insert_of_mem (T.support h).2⟩
  left := by
    rintro a b c (⟨ha,hb⟩ | h) (⟨hc,hd⟩ | h') <;> subst_vars
    · rfl
    · exact (hx (T.support h').1).elim
    · exact (hx (T.support h).1).elim
    · exact T.left h h'
  right := by
    rintro a b c (⟨ha,hb⟩ | h) (⟨hc,hd⟩ | h') <;> subst_vars
    · rfl
    · exact (T.first h').elim
    · exact (T.first h).elim
    · exact T.right h h'
  start := mem_insert_self _ _
  stop := mem_insert_of_mem T.stop
  first := by
    rintro a (⟨_,h⟩ | h)
    · exact he.ne h
    · exact hx (T.support h).2
  last := by
    rintro a (⟨h,_⟩ | h)
    · exact hx (h ▸ T.stop)
    · exact T.last h
  connected := by
    intro c hc v hv
    rcases mem_insert.mp hv with rfl|hv
    · rfl
    exact (T.connected c (fun a b h ↦ hc a b (.inr h)) v hv).trans
      (hc x y (.inl ⟨rfl,rfl⟩)).symm

lemma short (h : Join.Short G P L p) : Nonempty (Trace G p.used p.start p.stop) := by
  obtain ⟨hs,ht,hn,hh⟩ := h
  unfold Route.used
  rcases hh with ⟨he,h₁⟩ | ⟨a,ha,he,h₁,h₂⟩ | ⟨a,ha,b,hb,he,h₁,h₂,h₃⟩
  · rw [he]
    exact ⟨(point G p.stop).cons (by simpa using hn) h₁⟩
  · rw [he,pair_comm p.stop]
    have hn' : p.start ≠ a := fun e ↦ (mem_sdiff.mp ha).2 (e ▸ hs)
    exact ⟨((point G p.stop).cons (by simpa using h₂.ne) h₂).cons
      (by simp [hn,hn']) h₁⟩
  · rw [he,insert_comm p.stop a,pair_comm p.stop b]
    have ha' : p.start ≠ a := fun e ↦ (mem_sdiff.mp ha).2 (e ▸ hs)
    have hb' : p.start ≠ b := fun e ↦ (mem_sdiff.mp hb).2 (e ▸ hs)
    have ht' : a ≠ p.stop := fun e ↦ (mem_sdiff.mp ha).2 (e.symm ▸ ht)
    exact ⟨(((point G p.stop).cons (by simpa using h₃.ne) h₃).cons
      (by simp [h₂.ne,ht']) h₂).cons (by simp [ha',hb',hn]) h₁⟩

end Trace

namespace Arcs

variable (A : Arcs G U)

def nbrs (x : V) := {y | A.step x y ∨ A.step y x}

omit [DecidableEq V] in
lemma bounded [Finite V] (x : V) : (A.nbrs x).ncard ≤ 2 := by
  have hh : A.nbrs x = {y | A.step x y} ∪ {y | A.step y x} := rfl
  rw [hh]
  exact (Set.ncard_union_le _ _).trans (Nat.add_le_add
    (Set.ncard_le_one_iff_subsingleton.mpr (fun _ ha _ hb ↦ A.left ha hb))
    (Set.ncard_le_one_iff_subsingleton.mpr (fun _ ha _ hb ↦ A.right ha hb)))

omit [DecidableEq V] in
lemma endpoint [Finite V] (x : V) (h : (∀ y, ¬A.step x y) ∨ (∀ y, ¬A.step y x)) :
    (A.nbrs x).ncard ≤ 1 := by
  apply Set.ncard_le_one_iff_subsingleton.mpr
  intro y hy z hz
  rcases h with h|h
  · exact A.right (hy.resolve_left (h y)) (hz.resolve_left (h z))
  · exact A.left (hy.resolve_right (h y)) (hz.resolve_right (h z))

omit [DecidableEq V] in
lemma outside (x : V) (h : x ∉ U) : (A.nbrs x).ncard = 0 := by
  have he : A.nbrs x = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro y (h'|h')
    · exact h (A.support h').1
    · exact h (A.support h').2
  rw [he,Set.ncard_empty]

end Arcs

end

end Chvatal.Modules

/-!
# Edges of the restored paths

Successive vertices within a layer sequence give a partial
injection. Orient every joining route from start to stop.
These routes give a second partial injection.
-/

namespace Chvatal.Modules

open Finset SimpleGraph ShortTrees
open scoped Classical

noncomputable section

universe u

variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {P L : Finset V}
    {n : ℕ} {U : Fin (n+1) → Finset V}

namespace Paths

variable (D : Paths G U)

def arcs : Arcs G D.support where
  step a b := ∃ x, ∃ j : Fin n, D.vertex (x,j.castSucc) = a ∧ D.vertex (x,j.succ) = b
  edge := by
    rintro a b ⟨x,j,rfl,rfl⟩
    exact D.adjacent x j
  support := by
    rintro a b ⟨x,j,rfl,rfl⟩
    exact ⟨D.mem x _,D.mem x _⟩
  left := by
    rintro a b c ⟨x,j,rfl,rfl⟩ ⟨y,k,he,rfl⟩
    obtain ⟨rfl,h⟩ := Prod.mk.inj (D.vertex.injective he)
    rw [Fin.castSucc_injective _ h]
  right := by
    rintro a b c ⟨x,j,rfl,rfl⟩ ⟨y,k,rfl,he⟩
    obtain ⟨rfl,h⟩ := Prod.mk.inj (D.vertex.injective he)
    rw [Fin.succ_injective _ h]

lemma low [Finite V] {x : V} (hx : x ∈ U 0) : (D.arcs.nbrs x).ncard ≤ 1 := by
  apply D.arcs.endpoint
  right
  rintro y ⟨u,j,_,he⟩
  have hh := D.vertex.injective (he.trans (D.initial ⟨x,hx⟩).symm)
  exact Fin.succ_ne_zero _ (Prod.mk.inj hh).2

lemma row_constant (c : V → Bool) (hc : ∀ a b, D.arcs.step a b → c a = c b) :
    ∀ x ∈ D.support, c x = c (D.block x) := by
  intro x hx
  obtain ⟨⟨u,j⟩,_,rfl⟩ := mem_image.mp hx
  rw [D.block_vertex]
  induction j using Fin.induction with
  | zero => rw [D.initial]
  | succ j ih =>
    exact (hc _ _ ⟨u,j,rfl,rfl⟩).symm.trans (ih (mem_univ _) (D.mem _ _))

end Paths

structure Routes (G : SimpleGraph V) (P L : Finset V) (K : Finset (Route V)) : Prop where
  short : ∀ p ∈ K, Join.Short G P L p
  unique : ∀ p ∈ K, ∀ q ∈ K, ∀ x, x ∈ p.used → x ∈ q.used → p = q

namespace Routes

variable {K : Finset (Route V)} (H : Routes G P L K)

def path (p : ↥K) := Classical.choice (Trace.short (H.short _ p.property))

def arcs : Arcs G (K.biUnion Route.used) where
  step a b := ∃ p : ↥K, (H.path p).step a b
  edge := by
    rintro a b ⟨p,h⟩
    exact (H.path p).edge h
  support := by
    rintro a b ⟨p,h⟩
    have hh := (H.path p).support h
    exact ⟨mem_biUnion.mpr ⟨_,p.property,hh.1⟩,mem_biUnion.mpr ⟨_,p.property,hh.2⟩⟩
  left := by
    rintro a b c ⟨p,h⟩ ⟨q,h'⟩
    have he : p = q := Subtype.ext (H.unique _ p.property _ q.property a
      ((H.path p).support h).1 ((H.path q).support h').1)
    subst q
    exact (H.path p).left h h'
  right := by
    rintro a b c ⟨p,h⟩ ⟨q,h'⟩
    have he : p = q := Subtype.ext (H.unique _ p.property _ q.property c
      ((H.path p).support h).2 ((H.path q).support h').2)
    subst q
    exact (H.path p).right h h'

lemma low [Finite V] {x : V} (hx : x ∈ P) : (H.arcs.nbrs x).ncard ≤ 1 := by
  apply H.arcs.endpoint
  by_cases he : ∀ y, ¬ H.arcs.step x y
  · exact Or.inl he
  right
  push Not at he
  obtain ⟨y,p,hp⟩ := he
  rintro z ⟨q,hq⟩
  have h₁ := ((H.path p).support hp).1
  have heq : p = q := Subtype.ext (H.unique _ p.property _ q.property x h₁
    ((H.path q).support hq).2)
  subst q
  rcases mem_insert.mp h₁ with rfl|h₁
  · exact (H.path p).first hq
  rcases mem_insert.mp h₁ with rfl|h₁
  · exact (H.path p).last hp
  exact (mem_sdiff.mp ((H.short _ p.property).inside.1 h₁)).2 hx

lemma constant (c : V → Bool) (hc : ∀ a b, H.arcs.step a b → c a = c b)
    (p : Route V) (hp : p ∈ K) (x : V) (hx : x ∈ p.used) : c x = c p.start :=
  (H.path ⟨p,hp⟩).connected c (fun _ _ h ↦ hc _ _ ⟨_,h⟩) x hx

end Routes

end

end Chvatal.Modules

/-!
# Lifting a connected graph and pruning it to a tree

Take the vertices and arcs through an embedding into a
larger graph. Equality of Boolean labels constant on the
arcs proves connectivity. Passing to a spanning tree
preserves the vertex set and each upper degree bound.
-/

namespace Chvatal.Modules

open Finset SimpleGraph ShortTrees
open scoped Classical

noncomputable section

universe u

variable {V W : Type u} [DecidableEq W] [Finite W] [Finite V] {G : SimpleGraph V}
    {X Y : Finset W} {e : W ↪ V}

namespace Arcs

variable (A : Arcs (G.comap e) X) (B : Arcs (G.comap e) Y)

def both : G.Subgraph where
  verts := e '' (↑(X ∪ Y) : Set W)
  Adj x y := ∃ a b, e a = x ∧ e b = y ∧
    (A.step a b ∨ A.step b a ∨ B.step a b ∨ B.step b a)
  adj_sub := by
    rintro x y ⟨a,b,rfl,rfl,h|h|h|h⟩
    · exact A.edge h
    · exact (A.edge h).symm
    · exact B.edge h
    · exact (B.edge h).symm
  edge_vert := by
    rintro x y ⟨a,b,rfl,rfl,h|h|h|h⟩
    · exact ⟨a,mem_union_left _ (A.support h).1,rfl⟩
    · exact ⟨a,mem_union_left _ (A.support h).2,rfl⟩
    · exact ⟨a,mem_union_right _ (B.support h).1,rfl⟩
    · exact ⟨a,mem_union_right _ (B.support h).2,rfl⟩
  symm := ⟨by
    rintro x y ⟨a,b,rfl,rfl,h⟩
    exact ⟨b,a,rfl,rfl,by tauto⟩⟩

omit [Finite V] in
lemma degree (x : W) : ((A.both B).neighborSet (e x)).ncard ≤
    (A.nbrs x).ncard + (B.nbrs x).ncard := by
  have hh : (A.both B).neighborSet (e x) ⊆ e '' (A.nbrs x ∪ B.nbrs x) := by
    rintro _ ⟨a,b,he,rfl,h⟩
    have := e.injective he
    subst a
    exact ⟨b,or_assoc.mpr h,rfl⟩
  exact (Set.ncard_le_ncard hh).trans ((Set.ncard_image_le).trans (Set.ncard_union_le _ _))

omit [Finite W] [Finite V] in
lemma connected (hne : X.Nonempty)
    (hc : ∀ c : W → Bool, (∀ a b, A.step a b → c a = c b) →
      (∀ a b, B.step a b → c a = c b) → ∀ x ∈ X ∪ Y, ∀ y ∈ X ∪ Y, c x = c y) :
    (A.both B).coe.Connected := by
  let T := A.both B
  obtain ⟨x,hx⟩ := hne
  let v : ↥T.verts := ⟨e x,x,mem_union_left _ hx,rfl⟩
  rw [connected_iff_exists_forall_reachable]
  refine ⟨v,?_⟩
  let P (a : W) := ∃ ha : e a ∈ T.verts, T.coe.Reachable v ⟨e a,ha⟩
  let c (a : W) := decide (P a)
  have he (a b) (h : T.Adj (e a) (e b)) : c a = c b := by
    have hi : P a ↔ P b := by
      constructor
      · rintro ⟨ha,hv⟩
        exact ⟨T.edge_vert (T.adj_symm h),hv.trans (Adj.reachable h)⟩
      · rintro ⟨hb,hv⟩
        exact ⟨T.edge_vert h,hv.trans (Adj.reachable (T.adj_symm h))⟩
    simp [c,hi]
  have h₁ : ∀ a b, A.step a b → c a = c b :=
    fun a b h ↦ he _ _ ⟨a,b,rfl,rfl,.inl h⟩
  have h₂ : ∀ a b, B.step a b → c a = c b :=
    fun a b h ↦ he _ _ ⟨a,b,rfl,rfl,.inr (.inr (.inl h))⟩
  rintro ⟨_,⟨y,hy,rfl⟩⟩
  have hi : c y = true := (hc c h₁ h₂ y hy x (mem_union_left _ hx)).trans
    (decide_eq_true (show P x from ⟨v.property, Reachable.rfl⟩))
  exact (of_decide_eq_true hi : P y).choose_spec

end Arcs

omit [Finite V] in
lemma prune {T : G.Subgraph} (h : T.coe.Connected) :
    ∃ U : G.Subgraph, U.verts = T.verts ∧ U ≤ T ∧ U.coe.IsTree := by
  obtain ⟨F,hs,ht⟩ := h.exists_isTree_le
  let U : G.Subgraph := {
    verts := T.verts
    Adj := fun x y ↦ ∃ hx : x ∈ T.verts, ∃ hy : y ∈ T.verts, F.Adj ⟨x,hx⟩ ⟨y,hy⟩
    adj_sub := by
      rintro x y ⟨_,_,h⟩
      exact T.adj_sub (hs h)
    edge_vert := by
      rintro x y ⟨hx,_⟩
      exact hx
    symm := ⟨by rintro x y ⟨hx,hy,h⟩; exact ⟨hy,hx,h.symm⟩⟩ }
  have he : U.coe = F := by
    ext x y
    constructor
    · rintro ⟨_,_,h⟩
      exact h
    · exact fun h ↦ ⟨x.property,y.property,h⟩
  exact ⟨U,rfl,⟨Set.Subset.rfl,by rintro x y ⟨_,_,h⟩; exact hs h⟩,he.symm ▸ ht⟩

end

end Chvatal.Modules

/-!
# Restoring the contracted paths

On the original paths the joining arcs contribute at most one
neighbor, and elsewhere only the joining arcs are present.
The vertices of the first layer have no incoming path edge.
-/

namespace Chvatal.Modules.Paths

open Finset SimpleGraph ShortTrees
open scoped Classical

noncomputable section

universe u

variable {V W : Type u} [DecidableEq W] [Finite W] [Finite V] {G : SimpleGraph V}
    {L : Finset W} {e : W ↪ V} {n : ℕ} {U : Fin (n+1) → Finset W} {K : Finset (Route W)}
    (D : Paths (G.comap e) U) (H : Routes (G.comap e) D.support L K)

omit [Finite W] [Finite V] in
lemma joined (hl : Links (G.comap e) D.support D.block K)
    (hne : D.support.Nonempty) :
    (D.arcs.both H.arcs).coe.Connected := by
  apply Arcs.connected _ _ hne
  intro c hc hd
  have hh : ∀ x ∈ D.support, ∀ y ∈ D.support, c x = c y := by
    refine hl.joins c ?_ ?_
    · intro x hx y hy he
      rw [D.row_constant c hc _ hx,D.row_constant c hc _ hy,he]
    · intro p hp
      exact (H.constant c hd p hp p.stop (mem_insert_of_mem (mem_insert_self _ _))).symm
  have hw (x : W) (hx : x ∈ D.support ∪ K.biUnion Route.used) :
      ∃ y ∈ D.support, c x = c y := by
    rcases mem_union.mp hx with hx|hx
    · exact ⟨x,hx,rfl⟩
    obtain ⟨p,hp,hx⟩ := mem_biUnion.mp hx
    exact ⟨p.start,(H.short _ hp).1,H.constant c hd p hp x hx⟩
  intro x hx y hy
  obtain ⟨v,hv,hx'⟩ := hw _ hx
  obtain ⟨w,hw,hy'⟩ := hw _ hy
  exact hx'.trans ((hh v hv w hw).trans hy'.symm)

include H in
lemma restore (hl : Links (G.comap e) D.support D.block K) (hne : D.support.Nonempty) :
    ∃ T : G.Subgraph, T.verts = e '' (↑(D.support ∪ K.biUnion Route.used) : Set W) ∧
      T.coe.IsTree ∧ Access.Subcubic T ∧
      ∀ x ∈ U 0, (T.neighborSet (e x)).ncard ≤ 2 := by
  obtain ⟨T,ht,hs,hh⟩ := prune (D.joined H hl hne)
  have hc (x : W) : (T.neighborSet (e x)).ncard ≤
      (D.arcs.nbrs x).ncard + (H.arcs.nbrs x).ncard := by
    refine (Set.ncard_le_ncard ?_).trans (D.arcs.degree H.arcs x)
    exact fun _ hy ↦ hs.2 hy
  refine ⟨T,ht,hh,?_,?_⟩
  · intro v
    by_cases h : v ∈ T.verts
    · rw [ht] at h
      obtain ⟨x,_,rfl⟩ := h
      refine (hc x).trans ?_
      by_cases hx : x ∈ D.support
      · exact Nat.add_le_add (D.arcs.bounded _) (H.low hx)
      · rw [D.arcs.outside x hx,Nat.zero_add]
        exact (H.arcs.bounded x).trans (by decide)
    · have he : T.neighborSet v = ∅ :=
        Set.eq_empty_of_forall_notMem fun _ hy ↦ h (T.edge_vert hy)
      simp [he]
  · intro x hx
    exact (hc x).trans (Nat.add_le_add (D.low hx) (H.low (D.start_subset hx)))

end

end Chvatal.Modules.Paths

/-!
# Disjoint reserved trees

A starting vertex determines the partition by its class.
An interior vertex determines it by the disjointness of the
routes. These two types of vertices lie in disjoint sets.
-/

namespace Chvatal.Modules.Layout

open Finset SimpleGraph ShortTrees Join.Sample Probabilities
open scoped Classical

noncomputable section

universe u

variable {V : Type u} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {H : ℕ → ℕ} {l n : ℕ} {r : Plan.{u}} {L : Layout G H l r}
    {Y : TreeColor n → Finset L.EVertex} {S : Finset V} [Nonempty ↥L.modules]

def kind (n : ℕ) : TreeColor n → Option (Fin 412) :=
  Sum.elim (fun i ↦ some i.1.succ) (fun b ↦ if b then some 0 else none)

namespace Prepared

variable (A : Prepared L Y S)

def source : Fin 412 → Finset L.EVertex :=
  Fin.cases (Y (.inr true)) (fun i ↦ (A.joined.rows i).support)

def used (j : Fin 412) := A.source j ∪ (A.joined.routes j).biUnion Route.used

def placed (j : Fin 412) := (A.used j).image (inclusion L.E)

lemma source_color (j : Fin 412) (x : L.EVertex) (hx : x ∈ A.source j) :
    ∃ c, x ∈ Y c ∧ kind n c = some j := by
  cases j using Fin.cases with
  | zero => exact ⟨.inr true,hx,rfl⟩
  | succ i =>
    simp only [source,Fin.cases_succ] at hx
    obtain ⟨⟨u,k⟩,_,rfl⟩ := mem_image.mp hx
    exact ⟨.inl (i,k),(A.joined.rows i).belongs u k,rfl⟩

lemma source_free (j : Fin 412) : A.source j ⊆ L.free := by
  intro x hx
  obtain ⟨c,hc,_⟩ := A.source_color j x hx
  exact A.cuts.subset _ hc

lemma all_routes (j : Fin 412) : Routes L.onE (A.source j) L.selected (A.joined.routes j) := by
  constructor
  · cases j using Fin.cases with
    | zero => exact A.joined.small
    | succ i => simpa [source] using A.joined.short i
  · exact fun p hp q hq x hx hy ↦ (A.joined.separate _ _ p q hp hq x hx hy).2

lemma classify (j : Fin 412) (x : L.EVertex) (hx : x ∈ A.used j) :
    x ∈ A.source j ∨ x ∈ L.selected ∧ ∃ p ∈ A.joined.routes j, x ∈ p.used := by
  rcases mem_union.mp hx with hx|hx
  · exact .inl hx
  obtain ⟨p,hp,hx⟩ := mem_biUnion.mp hx
  have hh := (A.all_routes j).short p hp
  rcases mem_insert.mp hx with rfl|hx
  · exact .inl hh.1
  rcases mem_insert.mp hx with rfl|hx
  · exact .inl hh.2.1
  exact .inr ⟨(mem_sdiff.mp (hh.inside.1 hx)).1,p,hp,
    mem_insert_of_mem (mem_insert_of_mem hx)⟩

lemma apart : Pairwise (fun i j ↦ Disjoint (A.used i) (A.used j)) := by
  intro i j hn
  refine disjoint_left.mpr ?_
  intro x hx hy
  rcases A.classify i _ hx with hx|⟨hx,p,hp,hx'⟩ <;>
    rcases A.classify j _ hy with hy|⟨hy,q,hq,hy'⟩
  · obtain ⟨a,ha,ha'⟩ := A.source_color i _ hx
    obtain ⟨b,hb,hb'⟩ := A.source_color j _ hy
    exact disjoint_left.mp (A.cuts.disjoint (show a ≠ b from
      fun e ↦ hn (Option.some.inj (ha'.symm.trans ((congrArg (kind n) e).trans hb'))))) ha hb
  · exact (mem_sdiff.mp (A.source_free i hx)).2 hy
  · exact (mem_sdiff.mp (A.source_free j hy)).2 hx
  · exact hn (A.joined.separate _ _ p q hp hq x hx' hy').1

lemma avoid (j : Fin 412) : Disjoint (A.used j) (Y (.inr false)) := by
  refine disjoint_left.mpr ?_
  intro x hx hy
  rcases A.classify j _ hx with hx|hx
  · obtain ⟨a,ha,ha'⟩ := A.source_color j _ hx
    have hn : a ≠ .inr false := by rintro rfl; simp [kind] at ha'
    exact disjoint_left.mp (A.cuts.disjoint hn) ha hy
  · exact (mem_sdiff.mp (A.cuts.subset _ hy)).2 hx.1

lemma placed_E (j : Fin 412) : A.placed j ⊆ L.E := by
  intro x hx
  obtain ⟨x,_,rfl⟩ := mem_image.mp hx
  exact x.property

lemma placed_apart : Pairwise (fun i j ↦ Disjoint (A.placed i) (A.placed j)) := by
  intro i j hn
  refine disjoint_left.mpr ?_
  intro x hx hy
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨v,hv,he⟩ := mem_image.mp hy
  exact disjoint_left.mp (A.apart hn) hu ((inclusion L.E).injective he ▸ hv)

lemma placed_avoid (j : Fin 412) : Disjoint (A.placed j) (L.insideSet Y ∪ S) := by
  refine disjoint_union_right.mpr ⟨disjoint_left.mpr ?_,A.outside.symm.mono_left (A.placed_E j)⟩
  intro x hx hy
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨v,hv,he⟩ := mem_image.mp hy
  exact disjoint_left.mp (A.avoid j) hu ((inclusion L.E).injective he ▸ hv)

def starts (i : Fin 411) := (bands Y i 0).image (inclusion L.E)

include A in
lemma host (i : Fin 411) (x : V) :
    base n / 8000 * r.f ≤ ((offers L.factor (starts (L := L) (Y := Y) i) x).card : ℝ) := by
  have hh := A.cuts.host (.inl (i,0)) x
  change _ ≤ ((offers L.factor ((Y (.inl (i,0))).image (inclusion L.E)) x).card : ℝ)
  linarith only [hh,mul_le_mul_of_nonneg_right ((masses n).lower (.inl (i,0)))
    (Nat.cast_nonneg r.f)]

lemma tree [Nonempty V] (i : Fin 411) :
    ∃ T : G.Subgraph, T.verts = (↑(A.placed i.succ) : Set V) ∧ T.coe.IsTree ∧ Access.Subcubic T ∧
      ∀ x ∈ starts (L := L) (Y := Y) i, (T.neighborSet x).ncard ≤ 2 := by
  have hh := A.all_routes i.succ
  rw [source,Fin.cases_succ] at hh
  have hne : (A.joined.rows i).support.Nonempty := by
    let x := Classical.arbitrary V
    have hp := base_pos n
    have hf := r.factor_positive
    have hpos : 0 < (offers L.factor (starts (L := L) (Y := Y) i) x).card := by
      exact_mod_cast (lt_of_lt_of_le (by positivity : (0:ℝ) < base n / 8000 * r.f) (A.host i x))
    obtain ⟨_,hx⟩ := card_pos.mp hpos
    obtain ⟨y,hy,_⟩ := mem_image.mp (mem_filter.mp hx).1
    exact ⟨y,(A.joined.rows i).start_subset hy⟩
  obtain ⟨T,ht,hT,hs,hl⟩ := Paths.restore (G := G) (e := inclusion L.E)
    (A.joined.rows i) hh (A.joined.linking i) hne
  refine ⟨T,?_,hT,hs,?_⟩
  · rw [ht,placed,coe_image,used,source,Fin.cases_succ]
    rfl
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact hl y hy

lemma reserved [Nonempty V] :
    ∃ D : Access.Reserved G (↑L.E : Set V) (Fin 411),
      (∀ i, (D.tree i).verts = (↑(A.placed i.succ) : Set V)) ∧
      ∀ i, D.targets i = (↑(starts (L := L) (Y := Y) i) : Set V) := by
  choose T ht hT hs hl using A.tree
  let X (i : Fin 411) := (↑(starts (L := L) (Y := Y) i) : Set V)
  have hc : ∀ i, (T i).verts ⊆ (↑L.E : Set V) := by
    intro i
    rw [ht]
    exact A.placed_E _
  have hd : Pairwise fun i j ↦ Disjoint (T i).verts (T j).verts := by
    intro i j hn
    rw [ht,ht]
    exact Set.disjoint_left.mpr fun _ hx hy ↦ disjoint_left.mp
      (A.placed_apart (show i.succ ≠ j.succ from fun h ↦ hn (Fin.succ_injective _ h))) hx hy
  have hu : ∀ i, X i ⊆ (T i).verts := by
    intro i
    rw [ht]
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    apply mem_image_of_mem
    rw [used,source,Fin.cases_succ]
    exact mem_union_left _ ((A.joined.rows i).start_subset hy)
  exact ⟨⟨T,X,hc,hd,hT,hs,hu,hl⟩,ht,fun _ ↦ rfl⟩

end Prepared

end

end Chvatal.Modules.Layout
