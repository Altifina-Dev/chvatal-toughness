import Chvatal.Modules.Reserved
import Chvatal.Strands.Edit
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Alternating edges on the joining paths

Keep the two possible choices of alternate edges together.
Each internal vertex has degree one in both choices. At
each end the sum of the two degrees is one. When adding a
new endpoint, take the new edge exactly when its old end
has degree zero.
-/

namespace Chvatal.Modules

open Finset SimpleGraph ShortTrees Strands
open scoped Classical

noncomputable section

universe u

variable {V W : Type u} [Finite V] {G : SimpleGraph V} {U : Set V} {x y z : V}

abbrev deg (F : SimpleGraph V) (x : V) := (F.neighborSet x).ncard

structure Alternating (G : SimpleGraph V) (U : Set V) (x y : V) where
  graph : Bool → SimpleGraph V
  sub : ∀ b, graph b ≤ G
  start : x ∈ U
  stop : y ∈ U
  distinct : x ≠ y
  outside : ∀ b v, v ∉ U → deg (graph b) v = 0
  internal : ∀ b v, v ∈ U → v ≠ x → v ≠ y → deg (graph b) v = 1
  first : deg (graph false) x + deg (graph true) x = 1
  last : deg (graph false) y + deg (graph true) y = 1

namespace Alternating

variable (A : Alternating G U x y)

def swap : Alternating G U y x where
  graph := A.graph
  sub := A.sub
  start := A.stop
  stop := A.start
  distinct := A.distinct.symm
  outside := A.outside
  internal := fun b v hv hy hx ↦ A.internal b v hv hx hy
  first := A.last
  last := A.first

omit [Finite V] in
lemma bound (b : Bool) (v : V) : deg (A.graph b) v ≤ 1 := by
  by_cases hv : v ∈ U
  case neg => rw [A.outside _ _ hv]; decide
  by_cases hx : v = x
  · subst v
    have := A.first
    cases b <;> omega
  by_cases hy : v = y
  · subst v
    have := A.last
    cases b <;> omega
  exact (A.internal b v hv hx hy).le

omit [Finite V] in
lemma start_edge (he : G.Adj x y) : Nonempty (Alternating G {x,y} x y) := by
  let F (b : Bool) := if b then edge x y else ⊥
  have hh (v) : deg (F true) v = hit v x + hit v y := edge_degree he.ne v
  have hz (v) : deg (F false) v = 0 := by simp [deg,F]
  refine ⟨⟨F,?_,by simp,by simp,he.ne,?_,?_,?_,?_⟩⟩
  · intro b
    cases b
    · exact bot_le
    · exact (edge_le_iff G).mpr (.inr he)
  · intro b v hv
    have hx : v ≠ x := fun h ↦ hv (.inl h)
    have hy : v ≠ y := fun h ↦ hv (.inr h)
    cases b
    · exact hz _
    · rw [hh,hit_zero hx,hit_zero hy]
  · rintro b v (h|h) hx hy
    · exact (hx h).elim
    · exact (hy h).elim
  · rw [hz,hh,hit_self,hit_zero he.ne]
  · rw [hz,hh,hit_self,hit_zero he.ne.symm]

lemma prepend (A : Alternating G U x y) (hz : z ∉ U) (he : G.Adj z x) :
    Nonempty (Alternating G (insert z U) z y) := by
  let F (b : Bool) := if deg (A.graph b) x = 0 then A.graph b ⊔ edge z x else A.graph b
  have hzy : z ≠ y := fun h ↦ hz (h.symm ▸ A.stop)
  have hn (b) : ¬ (A.graph b).Adj z x := by
    intro h
    have hp : 0 < deg (A.graph b) z := (Set.ncard_pos (s := (A.graph b).neighborSet z)).mpr ⟨x,h⟩
    rw [A.outside b _ hz] at hp
    omega
  have hf (b v) : deg (F b) v = deg (A.graph b) v +
      (if deg (A.graph b) x = 0 then hit v z + hit v x else 0) := by
    unfold F
    split
    · exact add_degree he.ne (hn b) _
    · simp
  have hg (b v) (hv : v ≠ z) (hv' : v ≠ x) : deg (F b) v = deg (A.graph b) v := by
    simp [hf,hit_zero hv,hit_zero hv']
  refine ⟨⟨F,?_,Set.mem_insert _ _,Set.mem_insert_of_mem _ A.stop,hzy,?_,?_,?_,?_⟩⟩
  · intro b
    unfold F
    split
    · exact sup_le (A.sub _) ((edge_le_iff G).mpr (.inr he))
    · exact A.sub _
  · intro b v hv
    have hv' : v ∉ U := fun h ↦ hv (.inr h)
    rw [hg b v (fun h ↦ hv (.inl h)) (fun h ↦ hv' (h.symm ▸ A.start)),A.outside _ _ hv']
  · intro b v hv hv' hv''
    by_cases h : v = x
    · subst v
      rw [hf,hit_zero he.ne.symm,hit_self]
      have := A.bound b x
      split <;> omega
    · rw [hg b v hv' h]
      exact A.internal _ _ (hv.resolve_left hv') h hv''
  · rw [hf,hf,A.outside false _ hz,A.outside true _ hz,hit_self,hit_zero he.ne]
    have := A.first
    split <;> split <;> omega
  · rw [hg false y hzy.symm A.distinct.symm,hg true y hzy.symm A.distinct.symm]
    exact A.last

lemma short [DecidableEq W] {P L : Finset W} {p : Route W} (e : W ↪ V)
    (h : Join.Short (G.comap e) P L p) :
    Nonempty (Alternating G (e '' (↑p.used : Set W)) (e p.start) (e p.stop)) := by
  obtain ⟨hs,ht,hn,hh⟩ := h
  rcases hh with ⟨he,h₁⟩ | ⟨a,ha,he,h₁,h₂⟩ | ⟨a,ha,b,hb,he,h₁,h₂,h₃⟩
  · simpa [Route.used,he] using start_edge (G := G) (x := e p.start) (y := e p.stop) h₁
  · obtain ⟨D⟩ := start_edge (G := G) (x := e a) (y := e p.stop) h₂
    have hx : e p.start ∉ ({e a,e p.stop} : Set V) := by
      exact fun h ↦ h.elim (fun h' ↦ h₁.ne (e.injective h')) (fun h' ↦ hn (e.injective h'))
    have hh := D.prepend hx h₁
    simpa [Route.used,he,Set.pair_comm (e p.stop) (e a)] using hh
  · obtain ⟨D⟩ := start_edge (G := G) (x := e b) (y := e p.stop) h₃
    have ht' : a ≠ p.stop := fun h ↦ (mem_sdiff.mp ha).2 (h.symm ▸ ht)
    have hb' : p.start ≠ b := fun h ↦ (mem_sdiff.mp hb).2 (h ▸ hs)
    have ha' : e a ∉ ({e b,e p.stop} : Set V) :=
      fun h ↦ h.elim (fun h' ↦ h₂.ne (e.injective h')) (fun h' ↦ ht' (e.injective h'))
    obtain ⟨D'⟩ := D.prepend ha' h₂
    have hx : e p.start ∉ ({e a,e b,e p.stop} : Set V) := by
      simp [h₁.ne,hb',hn]
    have hh := D'.prepend hx h₁
    simpa [Route.used,he,Set.insert_comm (e p.stop) (e a),Set.pair_comm (e p.stop) (e b)] using hh

end Alternating

end

end Chvatal.Modules

/-!
# Extending a route to two cores

Each new vertex is a preferred child of a vertex in the
current set. Injectivity prevents returns to the set and
prevents an incoming reserve edge. Moreover every set closed
under taking parents that missed the original route still
misses the extended route.
-/

namespace Chvatal.Modules

open Finset SimpleGraph ShortTrees
open scoped Classical

noncomputable section

universe u

variable {V : Type u} [DecidableEq V] [Finite V] {G : SimpleGraph V}
    {B T : Finset V} {D U : Set V} {x y : V}

abbrev Descent (G : SimpleGraph V) (B T : Finset V) := ShortTrees.Children G T B 4

def Backward (C : Descent G B T) (U : Set V) :=
  ∀ i x, x ∈ B → C.child i x ∈ U → x ∈ U

structure Stretch (C : Descent G B T) (D U : Set V) (x y : V) : Prop where
  choice : Nonempty (Alternating G U x y)
  cover : D ⊆ U
  subset : U ⊆ D ∪ (↑T : Set V)
  closed : ∀ i v, v ∈ B → C.child i v ∈ U → i = 0 ∧ v ∈ U ∧ v ≠ x ∧ v ≠ y
  internal : D ⊆ (↑B : Set V) → ∀ v ∈ U, v ≠ x → v ≠ y → v ∈ B
  avoid : ∀ R, Backward C R → Disjoint D R → Disjoint U R

namespace Stretch

variable {C : Descent G B T} (h : Stretch C D U x y)

omit [Finite V] [DecidableEq V] in
lemma start (C : Descent G B T) (he : Nonempty (Alternating G U x y))
    (hd : Disjoint U (↑T : Set V)) : Stretch C U U x y := by
  refine ⟨he,Set.Subset.rfl,Set.subset_union_left,?_,fun hb _ hv _ _ ↦ hb hv,fun _ _ h ↦ h⟩
  intro i v hv hm
  exact (Set.disjoint_left.mp hd hm (C.good i v hv).2).elim

include h in
omit [Finite V] [DecidableEq V] in
lemma swap : Stretch C D U y x := by
  obtain ⟨A⟩ := h.choice
  refine ⟨⟨A.swap⟩,h.cover,h.subset,?_,fun hb _ hv hy hx ↦ h.internal hb _ hv hx hy,h.avoid⟩
  intro i v hv hm
  obtain ⟨hi,hu,hx,hy⟩ := h.closed i v hv hm
  exact ⟨hi,hu,hy,hx⟩

include h in
omit [Finite V] [DecidableEq V] in
lemma backward : Backward C U := fun i v hv hm ↦ (h.closed i v hv hm).2.1

include h in
omit [DecidableEq V] in
lemma step (hx : x ∈ B) :
    Stretch C D (insert (C.child 0 x) U) (C.child 0 x) y := by
  obtain ⟨A⟩ := h.choice
  have hn : C.child 0 x ∉ U := fun hm ↦ (h.closed _ _ hx hm).2.2.1 rfl
  obtain ⟨he,ht⟩ := C.good 0 x hx
  refine ⟨A.prepend hn he.symm,h.cover.trans (Set.subset_insert _ _),?_,?_,?_,?_⟩
  · exact Set.insert_subset (.inr ht) h.subset
  · intro i v hv hm
    rcases hm with hm|hm
    · obtain ⟨rfl,rfl⟩ := C.inj _ _ _ _ hv hx hm
      exact ⟨rfl,.inr A.start,he.ne,A.distinct⟩
    · obtain ⟨hi,hu,_,hy⟩ := h.closed i v hv hm
      exact ⟨hi,.inr hu,fun he ↦ hn (he ▸ hu),hy⟩
  · intro hb v hv hn' hy
    by_cases he' : v = x
    · exact he'.symm ▸ hx
    · exact h.internal hb v (hv.resolve_left hn') he' hy
  · intro R hr hd
    have hh := h.avoid _ hr hd
    refine Set.disjoint_left.mpr ?_
    rintro z (rfl|hz) hz'
    · exact Set.disjoint_left.mp hh A.start (hr 0 x hx hz')
    · exact Set.disjoint_left.mp hh hz hz'

lemma reach {U : Set V} {x : V} (h : Stretch C D U x y) :
    ∃ U', Stretch C D U' (C.root 0 x) y ∧ C.root 0 x ∉ B := by
  by_cases hx : x ∈ B
  · have hh := h.step hx
    have he : C.root 0 x = C.root 0 (C.child 0 x) := (follow_law (C.down 0) _).1 hx
    rw [he]
    exact hh.reach
  · have he : C.root 0 x = x := (follow_law (C.down 0) _).2 hx
    rw [he]
    exact ⟨U,h,hx⟩
termination_by if x ∈ B then C.rank x + 1 else 0
decreasing_by
  rw [ite_eq_left hx]
  split
  · exact Nat.succ_lt_succ (C.down 0 x hx ‹_›)
  · omega

include h in
lemma extend : ∃ U', Stretch C D U' (C.root 0 x) (C.root 0 y) ∧
    C.root 0 x ∉ B ∧ C.root 0 y ∉ B := by
  obtain ⟨_,h₁,hx⟩ := h.reach
  obtain ⟨U',h₂,hy⟩ := h₁.swap.reach
  exact ⟨U',h₂.swap,hx,hy⟩

include h in
omit [Finite V] [DecidableEq V] in
lemma apart {D' U' : Set V} {x' y' : V} (h' : Stretch C D' U' x' y')
    (hd : Disjoint D D') (ht : Disjoint D (↑T : Set V)) : Disjoint U U' :=
  h.avoid _ h'.backward ((Set.disjoint_union_right.mpr ⟨hd,ht⟩).mono_right h'.subset)

end Stretch

end

end Chvatal.Modules

/-!
# The family of extended routes

Each route has two endpoints in cores. Every other vertex
is outside the cores. Their endpoint labels still connect
all modules. No reserved child belongs to an extended route.
-/

namespace Chvatal.Modules

open Finset SimpleGraph ShortTrees
open scoped Classical

noncomputable section

universe u

variable {V I J : Type u} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {B T : Finset V} {H : ℕ → ℕ} {l n : ℕ} {r : Plan.{u}}

structure Chains (C : Descent G B T) (X : Set V) (owner : V → I) (J : Type u) where
  group : J → Set V
  left : J → V
  right : J → V
  alternatives : ∀ j, Alternating G (group j) (left j) (right j)
  separate : Pairwise (fun i j ↦ Disjoint (group i) (group j))
  closed : ∀ j i v, v ∈ B → C.child i v ∈ group j → i = 0
  subset : ∀ j, group j ⊆ X
  terminal : ∀ j, left j ∉ B ∧ right j ∉ B
  ends : ∀ j, left j ∈ T ∧ right j ∈ T
  internal : ∀ j v, v ∈ group j → v ≠ left j → v ≠ right j → v ∈ B
  spans : ∀ c : I → Bool, (∀ j, c (owner (left j)) = c (owner (right j))) →
    ∀ a b, c a = c b

namespace Layout.Prepared

variable {L : Layout G H l r} {Y : TreeColor n → Finset L.EVertex}
    {S : Finset V} [Nonempty ↥L.modules] (A : Prepared L Y S)

abbrev Key := ↥(A.joined.routes 0)

def original (p : A.Key) := inclusion L.E '' (↑p.val.used : Set L.EVertex)

lemma original_placed (p : A.Key) : A.original p ⊆ (↑(A.placed 0) : Set V) := by
  rintro _ ⟨x,hx,rfl⟩
  exact mem_image_of_mem _ (mem_union_right _ (mem_biUnion.mpr ⟨_,p.property,hx⟩))

lemma original_apart (p : A.Key) : Disjoint (A.original p) (↑(L.insideSet Y ∪ S) : Set V) :=
  Set.disjoint_left.mpr fun _ hx hy ↦ disjoint_left.mp (A.placed_avoid 0)
    (A.original_placed p hx) hy

lemma original_out (p : A.Key) : A.original p ⊆ (↑L.noncores : Set V) :=
  fun _ hx ↦ L.in_noncores (A.placed_E _ (A.original_placed p hx))

lemma original_separate : Pairwise (fun p q ↦ Disjoint (A.original p) (A.original q)) := by
  intro p q hn
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
  have hh : y = x := (inclusion L.E).injective he
  subst y
  exact hn (Subtype.ext ((A.all_routes 0).unique _ p.property _ q.property _ hx hy))

def origin (p : A.Key) := A.next.root 0 p.val.start.val
def destination (p : A.Key) := A.next.root 0 p.val.stop.val

lemma stretch (p : A.Key) :
    ∃ U, Stretch A.next (A.original p) U (A.origin p) (A.destination p) ∧
      A.origin p ∉ L.noncores ∧ A.destination p ∉ L.noncores := by
  have h := Alternating.short (G := G) (inclusion L.E) (A.joined.small _ p.property)
  exact (Stretch.start A.next h (A.original_apart p)).extend

lemma spans (c : ↥L.modules → Bool)
    (h : ∀ p : A.Key, c (L.owner (A.origin p)) = c (L.owner (A.destination p))) :
    ∀ a b, c a = c b := by
  have hh := A.joined.parity.joins (fun x ↦ c (label A.next x))
    (fun x _ y _ he ↦ congrArg c ((A.joined.labels.block_eq x y).mp he))
    (fun p hp ↦ h ⟨p,hp⟩)
  intro a b
  let D := A.joined.labels
  have he := hh _ (D.mem (a,0)) _ (D.mem (b,0))
  change c (label A.next (D.code (a,0))) = c (label A.next (D.code (b,0))) at he
  rwa [D.right,D.right] at he

lemma chains {X : Set V} (hx : (↑(A.placed 0) : Set V) ⊆ X)
    (ht : (↑(L.insideSet Y ∪ S) : Set V) ⊆ X) :
    Nonempty (Chains A.next X L.owner A.Key) := by
  choose U hu hn using A.stretch
  refine ⟨⟨U,A.origin,A.destination,fun p ↦ Classical.choice (hu p).choice,
    ?_,?_,?_,hn,?_,?_ ,A.spans⟩⟩
  · intro p q hpq
    exact (hu p).apart (hu q) (A.original_separate hpq) (A.original_apart p)
  · exact fun p i v hv hm ↦ ((hu p).closed i v hv hm).1
  · exact fun p ↦ (hu p).subset.trans (Set.union_subset ((A.original_placed p).trans hx) ht)
  · intro p
    have hh := Classical.choice (hu p).choice
    exact ⟨((hu p).subset hh.start).resolve_left (fun h ↦ (hn p).1 (A.original_out p h)),
      ((hu p).subset hh.stop).resolve_left (fun h ↦ (hn p).2 (A.original_out p h))⟩
  · exact fun p ↦ (hu p).internal (A.original_out p)

end Layout.Prepared

end

end Chvatal.Modules

/-!
# Reserve edges selected in decreasing rank order

Use the first reserve edge at each parent. Use a second
precisely when that parent has no incoming reserve edge
and is on no extended route. An incoming edge has its
source at strictly larger rank, so the choices are well
defined by finite induction.
-/

namespace Chvatal.Modules

open Finset SimpleGraph ShortTrees
open scoped Classical

noncomputable section

universe u

variable {V : Type u} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {B T : Finset V} (C : Descent G B T) (X A : Set V)

namespace Reserve

def arc (Y : Set V) (x y : V) :=
  x ∈ B ∧ x ∈ X ∧ (C.child 1 x = y ∨ x ∈ Y ∧ C.child 2 x = y)

def available (Y : Set V) (x : V) := x ∉ A ∧ ¬ ∃ y, arc C X Y y x

omit [DecidableEq V] [Fintype V] in
lemma incoming {Y : Set V} {x y : V} (h : arc C X Y x y) :
    ∃ i : Fin 4, i ≠ 0 ∧ C.child i x = y := by
  rcases h.2.2 with he|he
  · exact ⟨1,by decide,he⟩
  · exact ⟨2,by decide,he.2⟩

omit [DecidableEq V] [Fintype V] in
lemma congruent {Y Z : Set V} {x : V} (hx : x ∈ B)
    (h : ∀ y ∈ B, C.rank x < C.rank y → (y ∈ Y ↔ y ∈ Z)) :
    available C X A Y x ↔ available C X A Z x := by
  have hh (P Q : Set V) (hp : ∀ y ∈ B, C.rank x < C.rank y → y ∈ P → y ∈ Q) :
      (∃ y, arc C X P y x) → ∃ y, arc C X Q y x := by
    rintro ⟨y,hy,hy',he⟩
    refine ⟨y,hy,hy',?_⟩
    rcases he with he|⟨hm,he⟩
    · exact .inl he
    · have hlt : C.rank x < C.rank y := by rw [← he]; exact C.down 2 _ hy (he.symm ▸ hx)
      exact .inr ⟨hp y hy hlt hm,he⟩
  exact and_congr_right' (not_congr ⟨hh Y Z (fun y hy hr ↦ (h y hy hr).mp),
    hh Z Y (fun y hy hr ↦ (h y hy hr).mpr)⟩)

def Legal (Y : Set V) := ∀ x ∈ B, x ∈ Y ↔ available C X A Y x

omit [DecidableEq V] in
lemma select : ∃ Y, Legal C X A Y := by
  let m := univ.sup C.rank
  have hh (k : ℕ) : ∃ Y, ∀ x ∈ B, m < C.rank x + k → (x ∈ Y ↔ available C X A Y x) := by
    induction k with
    | zero =>
      refine ⟨∅,?_⟩
      intro x _ h
      have hl : C.rank x ≤ m := le_sup (f := C.rank) (mem_univ _)
      omega
    | succ k ih =>
      obtain ⟨Y,hY⟩ := ih
      let Z := {x | available C X A Y x}
      refine ⟨Z,?_⟩
      intro x hx hr
      exact congruent C X A hx (fun y hy hlt ↦ hY y hy (by omega))
  obtain ⟨Y,hY⟩ := hh (m+1)
  exact ⟨Y,fun x hx ↦ hY x hx (by omega)⟩

variable {C X A} {Y : Set V} {x y z : V}

omit [DecidableEq V] [Fintype V] in
lemma adj (h : arc C X Y x y) : G.Adj x y ∧ y ∈ T := by
  obtain ⟨i,_,rfl⟩ := incoming C X h
  exact C.good i x h.1

omit [DecidableEq V] [Fintype V] in
lemma decrease (h : arc C X Y x y) (hy : y ∈ B) : C.rank y < C.rank x := by
  obtain ⟨i,_,rfl⟩ := incoming C X h
  exact C.down i x h.1 hy

omit [DecidableEq V] [Fintype V] in
lemma unique (h : arc C X Y x y) (h' : arc C X Y z y) : x = z := by
  obtain ⟨i,_,hi⟩ := incoming C X h
  obtain ⟨j,_,hj⟩ := incoming C X h'
  exact (C.inj i j x z h.1 h'.1 (hi.trans hj.symm)).2

def graph (C : Descent G B T) (X Y : Set V) : SimpleGraph V where
  Adj x y := arc C X Y x y ∨ arc C X Y y x
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ (adj (h.elim id id)).1.ne rfl⟩

omit [DecidableEq V] [Fintype V] in
lemma sub : graph C X Y ≤ G :=
  fun _ _ h ↦ h.elim (fun h ↦ (adj h).1) (fun h ↦ (adj h).1.symm)

def out (C : Descent G B T) (X Y : Set V) (x : V) := {y | arc C X Y x y}
def prev (C : Descent G B T) (X Y : Set V) (x : V) := {y | arc C X Y y x}

omit [DecidableEq V] in
lemma prev_degree : (prev C X Y x).ncard ≤ 1 :=
  Set.ncard_le_one_iff_subsingleton.mpr (fun _ h _ h' ↦ unique h h')

omit [DecidableEq V] in
lemma degree : deg (graph C X Y) x = (out C X Y x).ncard + (prev C X Y x).ncard := by
  change (out C X Y x ∪ prev C X Y x).ncard = _
  refine Set.ncard_union_eq ?_
  refine Set.disjoint_left.mpr ?_
  intro y h h'
  exact (decrease h h'.1).not_ge (decrease h' h.1).le

omit [DecidableEq V] [Fintype V] in
lemma out_degree (hx : x ∈ B) (hx' : x ∈ X) :
    (out C X Y x).ncard = if x ∈ Y then 2 else 1 := by
  by_cases hy : x ∈ Y
  · have he : out C X Y x = {C.child 1 x,C.child 2 x} := by
      ext y
      simp only [out,Set.mem_ofPred,arc,hx,hx',hy,true_and,Set.mem_insert_iff,Set.mem_singleton_iff]
      exact or_congr eq_comm eq_comm
    have hn : C.child 1 x ≠ C.child 2 x := fun h ↦
      (by decide : (1:Fin 4) ≠ 2) (C.inj _ _ _ _ hx hx h).1
    rw [he,Set.ncard_pair hn,ite_eq_left hy]
  · have he : out C X Y x = {C.child 1 x} := by
      ext y
      simp [out,arc,hx,hx',hy,eq_comm]
    rw [he,Set.ncard_singleton,ite_eq_right hy]

omit [DecidableEq V] in
lemma outside (hx : x ∉ B) : deg (graph C X Y) x ≤ 1 := by
  have he : out C X Y x = ∅ := Set.eq_empty_of_forall_notMem fun _ h ↦ hx h.1
  rw [degree,he,Set.ncard_empty,zero_add]
  exact prev_degree

omit [DecidableEq V] in
lemma internal (h : Legal C X A Y) (hx : x ∈ B) (hx' : x ∈ X) (ha : x ∉ A) :
    deg (graph C X Y) x = 2 := by
  rw [degree,out_degree hx hx']
  by_cases hp : ∃ y, arc C X Y y x
  · have hn : x ∉ Y := fun hh ↦ ((h x hx).mp hh).2 hp
    have hpos : 0 < (prev C X Y x).ncard := (Set.ncard_pos (s := prev C X Y x)).mpr hp
    have hh : (prev C X Y x).ncard ≤ 1 := prev_degree
    rw [ite_eq_right hn]
    omega
  · have hn : x ∈ Y := (h x hx).mpr ⟨ha,hp⟩
    have he : prev C X Y x = ∅ := Set.eq_empty_of_forall_notMem fun y h ↦ hp ⟨y,h⟩
    rw [ite_eq_left hn,he,Set.ncard_empty,add_zero]

end Reserve

end

end Chvatal.Modules

/-!
# Degrees after adding the reserve edges

There is a single graph for each pattern of alternating
choices. Every surviving vertex outside the cores has degree
two. All core vertices have degree at most one, and their
incidences vary only at the two ends of each extended route.
-/

namespace Chvatal.Modules

open Finset SimpleGraph ShortTrees
open scoped Classical

noncomputable section

universe u

variable {V I J : Type u} [Fintype V] {G : SimpleGraph V}
    {B T : Finset V} {C : Descent G B T} {owner : V → I} {X Y : Set V}

namespace Chains

variable (A : Chains C X owner J)

def active := ⋃ j, A.group j

omit [Fintype V] in
lemma group_active (j : J) : A.group j ⊆ A.active := Set.subset_iUnion _ _

omit [Fintype V] in
lemma avoids {x y : V} (h : Reserve.arc C X Y x y) : y ∉ A.active := by
  obtain ⟨i,hi,he⟩ := Reserve.incoming C X h
  intro hy
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hy
  exact hi (A.closed j i x h.1 (he.symm ▸ hj))

variable (b : J → Bool)

def chosen : SimpleGraph V where
  Adj x y := ∃ j, ((A.alternatives j).graph (b j)).Adj x y
  symm := ⟨by rintro x y ⟨j,h⟩; exact ⟨j,h.symm⟩⟩
  loopless := ⟨by rintro x ⟨_,h⟩; exact h.ne rfl⟩

lemma on_group {j : J} {x y : V} (h : ((A.alternatives j).graph (b j)).Adj x y) :
    x ∈ A.group j := by
  by_contra hn
  have hh : 0 < deg ((A.alternatives j).graph (b j)) x :=
    (Set.ncard_pos (s := (((A.alternatives j).graph (b j)).neighborSet x))).mpr ⟨y,h⟩
  rw [(A.alternatives j).outside _ _ hn] at hh
  omega

lemma used {x y : V} (h : (A.chosen b).Adj x y) : x ∈ A.active := by
  obtain ⟨j,hj⟩ := h
  exact A.group_active j (A.on_group b hj)

lemma chosen_degree (j : J) (x : V) (hx : x ∈ A.group j) :
    deg (A.chosen b) x = deg ((A.alternatives j).graph (b j)) x := by
  unfold deg
  congr 1
  ext y
  constructor
  · rintro ⟨k,hk⟩
    have he : j = k := by
      by_contra hn
      exact Set.disjoint_left.mp (A.separate hn) hx (A.on_group b hk)
    subst k
    exact hk
  · exact fun h ↦ ⟨j,h⟩

lemma unused {x : V} (hx : x ∉ A.active) : deg (A.chosen b) x = 0 := by
  have he : (A.chosen b).neighborSet x = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ h ↦ hx (A.used b h)
  rw [deg,he,Set.ncard_empty]

def finalGraph (Y : Set V) := A.chosen b ⊔ Reserve.graph C X Y

lemma degree (Y : Set V) (x : V) :
    deg (A.finalGraph b Y) x = deg (A.chosen b) x + deg (Reserve.graph C X Y) x := by
  unfold deg finalGraph
  rw [neighborSet_sup]
  refine Set.ncard_union_eq ?_
  refine Set.disjoint_left.mpr ?_
  rintro y h (h'|h')
  · exact A.avoids h' (A.used b (Adj.symm h))
  · exact A.avoids h' (A.used b h)

omit [Fintype V] in
lemma final_sub (Y : Set V) : A.finalGraph b Y ≤ G :=
  sup_le (by rintro x y ⟨j,h⟩; exact (A.alternatives j).sub _ h) Reserve.sub

lemma final_support (ht : (↑T : Set V) ⊆ X) (Y : Set V) {x y : V}
    (h : (A.finalGraph b Y).Adj x y) : x ∈ X := by
  rcases h with ⟨j,h⟩ | h | h
  · exact A.subset j (A.on_group b h)
  · exact h.2.1
  · exact ht (Reserve.adj h).2

lemma internal_degree (hr : Reserve.Legal C X A.active Y) {x : V} (hx : x ∈ B) (hX : x ∈ X) :
    deg (A.finalGraph b Y) x = 2 := by
  rw [A.degree]
  by_cases ha : x ∈ A.active
  · have he : Reserve.prev C X Y x = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ h ↦ A.avoids h ha
    have hn : x ∉ Y := fun h ↦ ((hr _ hx).mp h).1 ha
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp ha
    have hl : x ≠ A.left j := fun h ↦ (A.terminal j).1 (h ▸ hx)
    have ht : x ≠ A.right j := fun h ↦ (A.terminal j).2 (h ▸ hx)
    rw [A.chosen_degree b j _ hj,(A.alternatives j).internal _ x hj hl ht,
      Reserve.degree,Reserve.out_degree hx hX,ite_eq_right hn,he,Set.ncard_empty]
  · rw [A.unused b ha,Reserve.internal hr hx hX ha,zero_add]

lemma terminal_degree (Y : Set V) {x : V} (hx : x ∉ B) (ha : x ∈ A.active) :
    deg (A.finalGraph b Y) x = deg (A.chosen b) x := by
  have he : Reserve.prev C X Y x = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ h ↦ A.avoids h ha
  have ho : Reserve.out C X Y x = ∅ := Set.eq_empty_of_forall_notMem fun _ h ↦ hx h.1
  rw [A.degree,Reserve.degree,he,ho,Set.ncard_empty,add_zero,add_zero]

lemma terminal_bound (Y : Set V) {x : V} (hx : x ∉ B) : deg (A.finalGraph b Y) x ≤ 1 := by
  by_cases ha : x ∈ A.active
  · rw [A.terminal_degree b Y hx ha]
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp ha
    rw [A.chosen_degree b j _ hj]
    exact (A.alternatives j).bound _ _
  · rw [A.degree,A.unused b ha,zero_add]
    exact Reserve.outside hx

lemma terminal_target (Y : Set V) {x y : V} (hx : x ∉ B)
    (h : (A.finalGraph b Y).Adj x y) : x ∈ T := by
  rcases h with ⟨j,h⟩ | h | h
  · by_cases hl : x = A.left j
    · exact hl.symm ▸ (A.ends j).1
    by_cases hr : x = A.right j
    · exact hr.symm ▸ (A.ends j).2
    exact (hx (A.internal j x (A.on_group b h) hl hr)).elim
  · exact (hx h.1).elim
  · exact (Reserve.adj h).2

end Chains

end

end Chvatal.Modules

/-!
# Adjusting the parities of the label classes

For adjacent labels, changing a single choice toggles both
counts. The possibility of toggling a pair of labels is an
equivalence relation, so connectivity gives this operation
for every pair. Adjust all but one count and use the even
total for the final count.
-/

namespace Chvatal.Modules

open Finset SimpleGraph ShortTrees Strands
open scoped Classical

noncomputable section

universe u

variable {V I J : Type u}

lemma sum_parity {f g : V → ℕ} (X : Finset V)
    (h : ∀ x ∈ X, f x % 2 = g x % 2) :
    (∑ x ∈ X, f x) % 2 = (∑ x ∈ X, g x) % 2 := by
  induction X using Finset.induction_on with
  | empty => simp
  | @insert a X ha ih =>
    rw [sum_insert ha,sum_insert ha]
    have := ih (fun x hx ↦ h x (mem_insert_of_mem hx))
    have := h a (mem_insert_self _ _)
    omega

def Toggle (f : (J → Bool) → I → ℕ) (u v : I) :=
  ∀ b, ∃ d, ∀ i, f d i % 2 = (f b i + hit i u + hit i v) % 2

namespace Toggle

variable {f : (J → Bool) → I → ℕ} {u v w : I}

lemma refl (u : I) : Toggle f u u := by
  intro b
  exact ⟨b,by intro i; omega⟩

lemma symm (h : Toggle f u v) : Toggle f v u := by
  intro b
  obtain ⟨d,hd⟩ := h b
  exact ⟨d,by intro i; have := hd i; omega⟩

lemma trans (h : Toggle f u v) (h' : Toggle f v w) : Toggle f u w := by
  intro b
  obtain ⟨d,hd⟩ := h b
  obtain ⟨e,he⟩ := h' d
  exact ⟨e,by intro i; have := hd i; have := he i; omega⟩

lemma all {s t : J → I} (h : ∀ j, Toggle f (s j) (t j))
    (hc : ∀ c : I → Bool, (∀ j, c (s j) = c (t j)) → ∀ u v, c u = c v) :
    ∀ u v, Toggle f u v := by
  intro u v
  let c (i : I) := decide (Toggle f u i)
  have he (j) : c (s j) = c (t j) := by
    have hh : Toggle f u (s j) ↔ Toggle f u (t j) :=
      ⟨fun h' ↦ h'.trans (h j),fun h' ↦ h'.trans (h j).symm⟩
    simp [c,hh]
  exact of_decide_eq_true ((hc c he v u).trans (decide_eq_true (refl u)))

lemma balance [Fintype I] [Nonempty I] (h : ∀ u v, Toggle f u v)
    (he : ∀ b, (∑ i, f b i) % 2 = 0) : ∃ b, ∀ i, f b i % 2 = 0 := by
  let u := Classical.arbitrary I
  have hh (X : Finset I) : ∃ b, ∀ i ∈ X, i ≠ u → f b i % 2 = 0 := by
    induction X using Finset.induction_on with
    | empty => exact ⟨fun _ ↦ false,by simp⟩
    | @insert a X ha ih =>
      obtain ⟨b,hb⟩ := ih
      by_cases hw : a ≠ u ∧ f b a % 2 ≠ 0
      · obtain ⟨d,hd⟩ := h a u b
        refine ⟨d,?_⟩
        intro i hi hu
        rw [hd,hit_zero hu]
        rcases mem_insert.mp hi with rfl|hi
        · rw [hit_self]
          omega
        · rw [hit_zero (show i ≠ a from fun h' ↦ ha (h' ▸ hi)),add_zero,add_zero]
          exact hb i hi hu
      · refine ⟨b,?_⟩
        intro i hi hu
        rcases mem_insert.mp hi with rfl|hi
        · exact Classical.byContradiction fun hn ↦ hw ⟨hu,hn⟩
        · exact hb i hi hu
  obtain ⟨b,hb⟩ := hh univ
  refine ⟨b,?_⟩
  intro i
  by_cases hi : i = u
  case neg => exact hb i (mem_univ _) hi
  subst i
  have hsum : (∑ i ∈ univ.erase u, f b i) % 2 = 0 := by
    have h' := sum_parity (f := f b) (g := fun _ ↦ 0) (univ.erase u)
      (fun i hi ↦ hb i (mem_univ _) (mem_erase.mp hi).1)
    simpa using h'
  have := he b
  rw [← sum_erase_add _ _ (mem_univ u)] at this
  omega

end Toggle

variable [Fintype V] [Fintype I]

def fiber (owner : V → I) (i : I) := univ.filter (fun x ↦ owner x = i)

def total (F : SimpleGraph V) (owner : V → I) (i : I) :=
  ∑ x ∈ fiber owner i, deg F x

lemma even_total (F : SimpleGraph V) (owner : V → I) :
    (∑ i, total F owner i) % 2 = 0 := by
  have he : (∑ i, total F owner i) = ∑ x, F.degree x := by
    unfold total fiber
    rw [sum_fiberwise _ owner]
    refine sum_congr rfl ?_
    intro x _
    unfold deg
    rw [← card_neighborFinset_eq_degree, ← Set.ncard_coe_finset,coe_neighborFinset]
  rw [he,F.sum_degrees_eq_twice_card_edges]
  omega

omit [Fintype I] in
lemma total_switch {F H : SimpleGraph V} (owner : V → I) (i : I)
    {x y : V} (hh : ∀ z, deg H z % 2 = (deg F z + hit z x + hit z y) % 2) :
    total H owner i % 2 =
      (total F owner i + hit i (owner x) + hit i (owner y)) % 2 := by
  have he (v : V) : (∑ z ∈ fiber owner i, hit z v) = hit i (owner v) := by
    simp [hit,fiber,eq_comm]
  unfold total
  have h := sum_parity (f := deg H) (g := fun z ↦ deg F z + hit z x + hit z y)
    (fiber owner i) (fun z _ ↦ hh z)
  rwa [sum_add_distrib,sum_add_distrib,he,he] at h

end

end Chvatal.Modules

/-!
# Changing a single alternating choice

Each end changes its incidence by one modulo two. Every
other vertex keeps its old degree. This includes vertices
on every other extended route because the routes are disjoint.
-/

namespace Chvatal.Modules.Chains

open Finset SimpleGraph ShortTrees Strands
open scoped Classical

noncomputable section

universe u

variable {V I J : Type u} [Fintype V] {G : SimpleGraph V}
    {B T : Finset V} {C : Descent G B T} {owner : V → I} {X : Set V}
    (A : Chains C X owner J) (Y : Set V)

def reverseAt (b : J → Bool) (j : J) (i : J) := if i = j then !(b i) else b i

lemma different (b : J → Bool) (j : J) (x : V)
    (hx : x = A.left j ∨ x = A.right j) :
    deg (A.finalGraph (reverseAt b j) Y) x + deg (A.finalGraph b Y) x = 1 := by
  have hh : x ∈ A.group j ∧ x ∉ B ∧
      deg ((A.alternatives j).graph false) x + deg ((A.alternatives j).graph true) x = 1 := by
    rcases hx with rfl|rfl
    · exact ⟨(A.alternatives j).start,(A.terminal j).1,(A.alternatives j).first⟩
    · exact ⟨(A.alternatives j).stop,(A.terminal j).2,(A.alternatives j).last⟩
  have ha := A.group_active _ hh.1
  rw [A.terminal_degree _ _ hh.2.1 ha,A.terminal_degree _ _ hh.2.1 ha,
    A.chosen_degree _ j _ hh.1,A.chosen_degree _ j _ hh.1]
  have hr : reverseAt b j j = !(b j) := by simp [reverseAt]
  rw [hr]
  cases b j
  · rw [add_comm]
    exact hh.2.2
  · exact hh.2.2

lemma unchanged (b : J → Bool) (j : J) (x : V)
    (hl : x ≠ A.left j) (hr : x ≠ A.right j) :
    deg (A.finalGraph (reverseAt b j) Y) x = deg (A.finalGraph b Y) x := by
  rw [A.degree,A.degree]
  by_cases hx : x ∈ A.active
  · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    rw [A.chosen_degree _ i _ hi,A.chosen_degree _ i _ hi]
    by_cases he : i = j
    · subst i
      rw [(A.alternatives j).internal _ _ hi hl hr,(A.alternatives j).internal _ _ hi hl hr]
    · simp [reverseAt,he]
  · rw [A.unused _ hx,A.unused _ hx]

lemma toggle (j : J) :
    Toggle (fun b ↦ total (A.finalGraph b Y) owner)
      (owner (A.left j)) (owner (A.right j)) := by
  intro b
  refine ⟨reverseAt b j,fun i ↦ total_switch owner i ?_⟩
  intro x
  have hn := (A.alternatives j).distinct
  by_cases hl : x = A.left j
  · subst x
    rw [hit_self,hit_zero hn]
    have := A.different Y b j _ (Or.inl rfl)
    omega
  by_cases hr : x = A.right j
  · subst x
    rw [hit_self,hit_zero hn.symm]
    have := A.different Y b j _ (Or.inr rfl)
    omega
  rw [A.unchanged Y b j x hl hr,hit_zero hl,hit_zero hr,add_zero,add_zero]

lemma balanced [Fintype I] [Nonempty I] :
    ∃ b, ∀ i, total (A.finalGraph b Y) owner i % 2 = 0 :=
  Toggle.balance (Toggle.all (s := fun j ↦ owner (A.left j)) (t := fun j ↦ owner (A.right j))
    (A.toggle Y) A.spans) (fun _ ↦ even_total _ _)

end

end Chvatal.Modules.Chains
