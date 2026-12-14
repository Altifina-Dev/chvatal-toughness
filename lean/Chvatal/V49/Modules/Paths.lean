import Chvatal.V49.Modules.Joining

/-!
# Prescribing a reserve edge

Redirect the compulsory child of the first end to the second
end. Neither end was a child, so no collision is possible.
Raising the first end above the second preserves strict descent.
Thus the edge occurs for every choice in the parity argument.
-/

namespace Chvatal.V49

open Finset SimpleGraph Modules ShortTrees
open scoped Classical

noncomputable section

universe u

variable {V I J : Type u} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {B T : Finset V} {C : Descent G B T} {owner : V → I} {X Y : Set V}
    {x y : V}

omit [Fintype V] in
lemma redirect (A : Chains C X owner J) (he : G.Adj x y)
    (hx : x ∉ T) (hy : y ∉ T) (hoff : y ∉ A.active) :
    ∃ C' : Descent G B (insert y T), C'.child 1 x = y ∧
      Nonempty (Chains C' X owner J) := by
  let f (i : Fin 4) (v : V) := if i = 1 ∧ v = x then y else C.child i v
  let r (v : V) := if v = x then C.rank x + C.rank y + 1 else C.rank v
  have hgood (i : Fin 4) (v : V) (hv : v ∈ B) :
      G.Adj v (f i v) ∧ f i v ∈ insert y T := by
    unfold f
    split
    · rename_i h
      rw [h.2]
      exact ⟨he,mem_insert_self _ _⟩
    exact ⟨(C.good i v hv).1,mem_insert_of_mem (C.good i v hv).2⟩
  have hinj (i j : Fin 4) (v w : V) (hv : v ∈ B) (hw : w ∈ B)
      (h : f i v = f j w) : i = j ∧ v = w := by
    unfold f at h
    split_ifs at h with hi hj hj
    · exact ⟨hi.1.trans hj.1.symm,hi.2.trans hj.2.symm⟩
    · exact (hy (h.symm ▸ (C.good j w hw).2)).elim
    · exact (hy (h ▸ (C.good i v hv).2)).elim
    · exact C.inj i j v w hv hw h
  have hdown (i : Fin 4) (v : V) (hv : v ∈ B) (hw : f i v ∈ B) : r (f i v) < r v := by
    have hr : C.rank v ≤ r v := by
      unfold r
      split
      · rename_i h
        rw [h]
        omega
      exact le_rfl
    by_cases h : i = 1 ∧ v = x
    · rw [show f i v = y from ite_eq_left h,h.2]
      simp only [r,ite_eq_right he.ne.symm,ite_eq_left rfl]
      omega
    rw [show f i v = C.child i v from ite_eq_right h] at hw ⊢
    have hn : C.child i v ≠ x := fun hn ↦ hx (hn ▸ (C.good i v hv).2)
    exact (show r (C.child i v) = C.rank (C.child i v) from ite_eq_right hn).trans_lt
      ((C.down i v hv hw).trans_le hr)
  let C' : Descent G B (insert y T) := ⟨f,r,hgood,hinj,hdown⟩
  refine ⟨C',by change f 1 x = y; simp [f],⟨A.group,A.left,A.right,A.alternatives,
    A.separate,?_,A.subset,A.terminal,?_,A.internal,A.spans⟩⟩
  · intro j i v hv hm
    change f i v ∈ A.group j at hm
    unfold f at hm
    split at hm
    · exact (hoff (A.group_active j hm)).elim
    exact A.closed j i v hv hm
  · exact fun j ↦ ⟨mem_insert_of_mem (A.ends j).1,mem_insert_of_mem (A.ends j).2⟩

omit [DecidableEq V] in
lemma arc_cover (A : Chains C X owner J) (b : J → Bool)
    (hx : x ∈ B) (hX : x ∈ X)
    (ht : (↑T : Set V) ⊆ X) (hr : Reserve.Legal C X A.active Y) :
    ∃ Q : Set (SwitchPath G), Cover G (X ∩ (↑B : Set V)) (oddSet (A.finalGraph b Y)) Q ∧
      ∃ p ∈ Q, p.graph.Adj x (C.child 1 x) := by
  let F := A.finalGraph b Y
  obtain ⟨Q,hQ,hsub⟩ := Access.decompose F (A.final_sub b Y) (oddSet F) (fun _ ↦ Iff.rfl)
    (A.linear b ht hr)
  have whole (p) (hp : p ∈ Q) (x) (hx : x ∈ p.vertices) :
      p.graph.neighborSet x = F.neighborSet x := by
    refine Set.eq_of_subset_of_ncard_le (fun _ e ↦ hsub p hp e) ?_
    have h : deg F x ≤ 2 := A.linear b ht hr x
    by_cases he : x ∈ p.ends
    · have hh : x ∈ Access.pairedEnds Q := ⟨p,hp,he⟩
      rw [hQ.ends] at hh
      change deg F x % 2 = 1 at hh
      rw [p.degree_end he]
      change deg F x ≤ _
      omega
    · rw [p.degree_internal hx he]
      exact h
  have used (x : V) (hx : x ∈ B) (hX : x ∈ X) : ∃ p ∈ Q, x ∈ p.vertices := by
    generalize he : C.rank x = n
    induction n using Nat.strong_induction_on generalizing x with
    | h n ih =>
      let y := C.child 1 x
      have hy : y ∈ X := ht (C.good 1 x hx).2
      have hxy : F.Adj x y := Or.inr (Or.inl ⟨hx,hX,Or.inl rfl⟩)
      have hh : ∃ p ∈ Q, y ∈ p.vertices := by
        by_cases hb : y ∈ B
        · exact ih _ ((C.down 1 x hx hb).trans_eq he) _ hb hy rfl
        · have hpos : 0 < deg F y := (Set.ncard_pos (s := F.neighborSet y)).mpr ⟨x,hxy.symm⟩
          have hd : deg F y ≤ 1 := A.terminal_bound b _ hb
          have he' : y ∈ Access.pairedEnds Q := by
            rw [hQ.ends]
            change deg F y % 2 = 1
            omega
          obtain ⟨p,hp,hp'⟩ := he'
          exact ⟨p,hp,p.ends_subset hp'⟩
      obtain ⟨p,hp,hp'⟩ := hh
      have h' : x ∈ p.graph.neighborSet y := by rw [whole p hp y hp']; exact hxy.symm
      exact ⟨p,hp,p.vertex_of_adj (Adj.symm h')⟩
  have edge : ∃ p ∈ Q, p.graph.Adj x (C.child 1 x) := by
    obtain ⟨p,hp,hx'⟩ := used x hx hX
    refine ⟨p,hp,?_⟩
    change C.child 1 x ∈ p.graph.neighborSet x
    rw [whole p hp x hx']
    exact Or.inr (Or.inl ⟨hx,hX,Or.inl rfl⟩)
  refine ⟨Q,⟨hQ,?_⟩,edge⟩
  intro x
  constructor
  · rintro ⟨p,hp,hx,he⟩
    have hh := p.degree_internal hx he
    rw [whole p hp x hx] at hh
    change deg F x = 2 at hh
    refine ⟨?_,?_⟩
    · by_contra hn
      have : deg F x = 0 := A.vanish b ht hn
      omega
    · by_contra hn
      have : deg F x ≤ 1 := A.terminal_bound b _ hn
      omega
  · rintro ⟨hX,hx⟩
    obtain ⟨p,hp,hp'⟩ := used x hx hX
    refine ⟨p,hp,hp',?_⟩
    intro he
    have hh : x ∈ Access.pairedEnds Q := ⟨p,hp,he⟩
    rw [hQ.ends] at hh
    exact (A.ends_in b ht hr hh).2 hx

lemma arc_paths [Fintype I] [Nonempty I] (A : Chains C X owner J)
    (ht : (↑T : Set V) ⊆ X) (he : G.Adj x y)
    (hx : x ∉ T) (hy : y ∉ T) (hoff : y ∉ A.active)
    (hv : x ∈ B) (hw : y ∈ B) (hX : x ∈ X) (hY : y ∈ X) :
    ∃ Q : Set (SwitchPath G), Cover G (X ∩ (↑B : Set V)) (Access.pairedEnds Q) Q ∧
      Access.pairedEnds Q ⊆ (↑T : Set V) \ (↑B : Set V) ∧
      (∀ i, Even ((Access.pairedEnds Q ∩ {v | owner v = i}).ncard)) ∧
      ∃ p ∈ Q, p.graph.Adj x y := by
  obtain ⟨C',hc,⟨A'⟩⟩ := redirect A he hx hy hoff
  have ht' : (↑(insert y T) : Set V) ⊆ X := by
    intro v h
    rcases mem_insert.mp h with rfl|h
    · exact hY
    · exact ht h
  obtain ⟨Y,hr⟩ := Reserve.select C' X A'.active
  obtain ⟨b,hb⟩ := A'.balanced Y
  obtain ⟨Q,hQ,hp⟩ := arc_cover A' b hv hX ht' hr
  rw [hc] at hp
  refine ⟨Q,?_⟩
  rw [hQ.paired.ends]
  refine ⟨hQ,?_,fun i ↦ even_ends (hb i),hp⟩
  intro v h
  obtain ⟨hh,hn⟩ := A'.ends_in b ht' hr h
  exact ⟨(mem_insert.mp hh).resolve_left (fun e ↦ hn (e.symm ▸ hw)),hn⟩

end

end Chvatal.V49

/-!
# An edge on one of the initial paths

Both marked vertices are outside the cores. They belong neither
to an extended parity path nor to a reserved tree. On every
admissible remainder the compulsory child construction applies.
-/

namespace Chvatal.V49

open Finset SimpleGraph Modules ShortTrees Join.Sample Modules.Probabilities
open scoped Classical

noncomputable section

universe u

variable {V : Type u} [DecidableEq V] [Fintype V] {G F : SimpleGraph V}
    {H : ℕ → ℕ} {l n t f : ℕ} {r : Plan.{u}} {L : Layout G H l r}

open Modules.Layout

variable {Y : TreeColor n → Finset L.EVertex} {S : Finset V} {x y : V}

def MarkedPaths (L : Layout G H l r) (S : Finset V)
    (D : Access.Reserved G (↑L.E : Set V) (Fin 411)) (x y : V) :=
  ∀ X : Set V, L.Remaining S D X →
    ∃ Q : Set (SwitchPath G),
      Cover G (X \ (↑L.terminals : Set V)) (Access.pairedEnds Q) Q ∧
      Access.pairedEnds Q ⊆ (↑S : Set V) ∩ (↑L.terminals : Set V) ∧
      (∀ i : ↥L.modules, Even ((Access.pairedEnds Q ∩ i.val).ncard)) ∧
      ∃ p ∈ Q, p.graph.Adj x y

variable [Nonempty ↥L.modules] (A : Prepared L Y S)
    {D : Access.Reserved G (↑L.E : Set V) (Fin 411)}

lemma chains {X : Set V} (hy : Fresh A y) (hx : (↑(A.placed 0) : Set V) ⊆ X)
    (ht : (↑(L.insideSet Y ∪ S) : Set V) ⊆ X) :
    ∃ C : Chains A.next X L.owner A.Key, y ∉ C.active := by
  choose U hu hn using A.stretch
  refine ⟨⟨U,A.origin,A.destination,fun p ↦ Classical.choice (hu p).choice,
    ?_,?_,?_,hn,?_,?_ ,A.spans⟩,?_⟩
  · intro p q hpq
    exact (hu p).apart (hu q) (A.original_separate hpq) (A.original_apart p)
  · exact fun p i v hv hm ↦ ((hu p).closed i v hv hm).1
  · exact fun p ↦ (hu p).subset.trans (Set.union_subset ((A.original_placed p).trans hx) ht)
  · intro p
    have hh := Classical.choice (hu p).choice
    exact ⟨((hu p).subset hh.start).resolve_left (fun h ↦ (hn p).1 (A.original_out p h)),
      ((hu p).subset hh.stop).resolve_left (fun h ↦ (hn p).2 (A.original_out p h))⟩
  · exact fun p ↦ (hu p).internal (A.original_out p)
  · intro hm
    obtain ⟨p,hp⟩ := Set.mem_iUnion.mp hm
    rcases (hu p).subset hp with hor|ht'
    · exact hy.2.2 0 (A.original_placed p hor)
    · exact hy.2.1 ht'

lemma paths (he : G.Adj x y) (hx' : Fresh A x) (hy' : Fresh A y)
    (hd : ∀ i, (D.tree i).verts = (↑(A.placed i.succ) : Set V)) :
    MarkedPaths L S D x y := by
  intro X hx
  have hp : (↑(A.placed 0) : Set V) ⊆ X := by
    intro x h
    refine hx.2 ⟨A.placed_E _ h,?_⟩
    intro hh
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hh
    rw [hd] at hi
    exact disjoint_left.mp (A.placed_apart (Fin.succ_ne_zero i)) hi h
  have ht : (↑(L.insideSet Y ∪ S) : Set V) ⊆ X := by
    intro x h
    rcases mem_union.mp h with h|h
    · refine hx.2 ⟨L.inside_E Y h,?_⟩
      intro hh
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hh
      rw [hd] at hi
      exact disjoint_left.mp (A.placed_avoid _) hi (mem_union_left _ h)
    · exact hx.1 h
  have hm (v) (hv : Fresh A v) : v ∈ X := by
    refine hx.2 ⟨hv.1,?_⟩
    intro hh
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hh
    rw [hd] at hi
    exact hv.2.2 i.succ hi
  obtain ⟨C,hoff⟩ := chains A hy' hp ht
  obtain ⟨Q,hQ,hend,heven,hp'⟩ := arc_paths C ht he hx'.2.1 hy'.2.1 hoff
    (L.in_noncores hx'.1) (L.in_noncores hy'.1) (hm _ hx') (hm _ hy')
  have he : X ∩ (↑L.noncores : Set V) = X \ (↑L.terminals : Set V) := by
    ext x; simp [noncores]
  rw [he] at hQ
  refine ⟨Q,hQ,?_,?_,hp'⟩
  · intro x h
    obtain ⟨ht',hb⟩ := hend h
    have hh : x ∈ L.terminals := by
      by_contra hn
      exact hb ((noncore_iff (L := L)).mpr hn)
    exact ⟨(mem_union.mp ht').resolve_left (fun hm ↦ hb (L.in_noncores (L.inside_E Y hm))),hh⟩
  · intro i
    have hh : Access.pairedEnds Q ∩ i.val = Access.pairedEnds Q ∩ {x | L.owner x = i} := by
      ext x
      constructor
      · exact fun h ↦ ⟨h.1,L.owner_of i h.2⟩
      · rintro ⟨hx,he⟩
        have hm : x ∈ L.terminals := by
          by_contra hn
          exact (hend hx).2 ((noncore_iff (L := L)).mpr hn)
        obtain ⟨⟨j,u⟩,rfl⟩ := Join.Sample.mem_scope.mp hm
        have hj : L.owner (L.coreMap ⟨j,u⟩) = j.1 := L.owner_of j.1 u.val.property
        have hi : j.1 = i := hj.symm.trans he
        exact ⟨hx,hi ▸ u.val.property⟩
    rw [hh]
    exact heven i

include A in
theorem trees_and_paths [Nonempty V]
    (he : G.Adj x y) (hx : Fresh A x) (hy : Fresh A y) :
    ∃ D : Access.Reserved G (↑L.E : Set V) (Fin 411), L.HasPaths S D ∧ MarkedPaths L S D x y ∧
      ∀ i x, base n / 8000 * r.f ≤ ((L.factor.neighborSet x ∩ D.targets i).ncard : ℝ) := by
  obtain ⟨D,hd,ht⟩ := A.reserved
  refine ⟨D,A.paths hd,paths A he hx hy hd,?_⟩
  intro i x
  rw [ht,← Join.offers_card]
  exact A.host i x

def Marked {d k C t f q : ℕ} {γ ξ c : ℝ} (D : Construction G d k C t f q γ ξ c) (x y : V) :=
  MarkedPaths D.layout (D.layout.protectedColors D.colors) D.trees x y

end

end Chvatal.V49
