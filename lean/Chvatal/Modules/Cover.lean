import Chvatal.Modules.Alternate
import Chvatal.Access.Pairing

/-!
# Recovering the nontrivial paths

Decompose a graph of maximum degree two into paths joining
its odd vertices. A vertex of degree two on no such path
would have a reserve edge to another such vertex of lower
rank. Thus this decomposition covers every required vertex.
-/

namespace Chvatal.Modules

open Finset SimpleGraph ShortTrees Strands
open scoped Classical

noncomputable section

universe u

variable {V I J : Type u} [Fintype V] {G F : SimpleGraph V}
    {B T : Finset V} {C : Descent G B T} {owner : V → I} {X Y : Set V}

def oddSet (F : SimpleGraph V) := {x | deg F x % 2 = 1}

structure Cover (G : SimpleGraph V) (M E : Set V) (Q : Set (SwitchPath G)) : Prop where
  paired : Access.Pairs Q E
  internal : ∀ x, (∃ p ∈ Q, x ∈ p.vertices ∧ x ∉ p.ends) ↔ x ∈ M

lemma even_ends {owner : V → I} {i : I} (h : total F owner i % 2 = 0) :
    Even ((oddSet F ∩ {x | owner x = i}).ncard) := by
  let D := fiber owner i
  let Z := D.filter (fun x ↦ x ∈ oddSet F)
  have he : (↑Z : Set V) = oddSet F ∩ {x | owner x = i} := by
    ext x; simp [Z,D,fiber,and_comm]
  have hs : (∑ x ∈ D, deg F x) % 2 = Z.card % 2 := by
    have hh := sum_parity (f := deg F) (g := fun x ↦ if x ∈ oddSet F then 1 else 0) D
      (by
        intro x _
        by_cases hx : x ∈ oddSet F
        · rw [ite_eq_left hx]
          exact hx
        · rw [ite_eq_right hx]
          change deg F x % 2 ≠ 1 at hx
          omega)
    rw [← sum_filter] at hh
    simpa [Z] using hh
  rw [← he,Set.ncard_coe_finset,Nat.even_iff]
  exact hs.symm.trans h

namespace Chains

variable (A : Chains C X owner J) (b : J → Bool)

lemma vanish (ht : (↑T : Set V) ⊆ X) {x : V} (hx : x ∉ X) :
    deg (A.finalGraph b Y) x = 0 := by
  have he : (A.finalGraph b Y).neighborSet x = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ h ↦ hx (A.final_support b ht Y h)
  rw [deg,he,Set.ncard_empty]

lemma linear (ht : (↑T : Set V) ⊆ X) (hr : Reserve.Legal C X A.active Y) (x : V) :
    deg (A.finalGraph b Y) x ≤ 2 := by
  by_cases hx : x ∈ B
  · by_cases hx' : x ∈ X
    · exact (A.internal_degree b hr hx hx').le
    · rw [A.vanish b ht hx']; decide
  · exact (A.terminal_bound b _ hx).trans (by decide)

lemma ends_in (ht : (↑T : Set V) ⊆ X) (hr : Reserve.Legal C X A.active Y) :
    oddSet (A.finalGraph b Y) ⊆ (↑T : Set V) \ (↑B : Set V) := by
  intro x hx
  change deg (A.finalGraph b Y) x % 2 = 1 at hx
  have hp : 0 < deg (A.finalGraph b Y) x := by omega
  obtain ⟨y,hy⟩ := (Set.ncard_pos (s := (A.finalGraph b Y).neighborSet x)).mp hp
  have hh : x ∉ B := by
    intro h
    rw [A.internal_degree b hr h (A.final_support b ht _ hy)] at hx
    contradiction
  exact ⟨A.terminal_target b _ hh hy,hh⟩

lemma cover (ht : (↑T : Set V) ⊆ X) (hr : Reserve.Legal C X A.active Y) :
    ∃ Q : Set (SwitchPath G), Cover G (X ∩ (↑B : Set V)) (oddSet (A.finalGraph b Y)) Q := by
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
  refine ⟨Q,hQ,?_⟩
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

include A in
lemma paths [Fintype I] [Nonempty I] (ht : (↑T : Set V) ⊆ X) :
    ∃ Q : Set (SwitchPath G), Cover G (X ∩ (↑B : Set V)) (Access.pairedEnds Q) Q ∧
      Access.pairedEnds Q ⊆ (↑T : Set V) \ (↑B : Set V) ∧
      ∀ i, Even ((Access.pairedEnds Q ∩ {x | owner x = i}).ncard) := by
  obtain ⟨Y,hr⟩ := Reserve.select C X A.active
  obtain ⟨b,hb⟩ := A.balanced Y
  obtain ⟨Q,hQ⟩ := A.cover b ht hr
  refine ⟨Q,?_⟩
  rw [hQ.paired.ends]
  exact ⟨hQ,A.ends_in b ht hr,fun i ↦ even_ends (hb i)⟩

end Chains

end

end Chvatal.Modules

/-!
# Paths for every admissible remaining vertex set

The reserved trees determine exactly which vertices of the
first set need not be protected. The parity routes and the
reserved children avoid those trees. Thus all choices used
for the parity correction remain in the specified set.
-/

namespace Chvatal.Modules.Layout

open Finset SimpleGraph ShortTrees
open scoped Classical

noncomputable section

universe u

variable {V : Type u} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {H : ℕ → ℕ} {l n : ℕ} {r : Plan.{u}} {L : Layout G H l r}
    {Y : TreeColor n → Finset L.EVertex} {S : Finset V}

def Remaining (L : Layout G H l r) (S : Finset V)
    (D : Access.Reserved G (↑L.E : Set V) (Fin 411)) (X : Set V) :=
  (↑S : Set V) ⊆ X ∧ (↑L.E : Set V) \ (⋃ i, (D.tree i).verts) ⊆ X

def HasPaths (L : Layout G H l r) (S : Finset V)
    (D : Access.Reserved G (↑L.E : Set V) (Fin 411)) :=
  ∀ X : Set V, L.Remaining S D X →
    ∃ Q : Set (SwitchPath G),
      Cover G (X \ (↑L.terminals : Set V)) (Access.pairedEnds Q) Q ∧
      Access.pairedEnds Q ⊆ (↑S : Set V) ∩ (↑L.terminals : Set V) ∧
      ∀ i : ↥L.modules, Even ((Access.pairedEnds Q ∩ i.val).ncard)

namespace Prepared

variable [Nonempty ↥L.modules] (A : Prepared L Y S)
    {D : Access.Reserved G (↑L.E : Set V) (Fin 411)}

lemma paths (hd : ∀ i, (D.tree i).verts = (↑(A.placed i.succ) : Set V)) :
    L.HasPaths S D := by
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
  obtain ⟨C⟩ := A.chains hp ht
  obtain ⟨Q,hQ,hend,heven⟩ := C.paths ht
  have he : X ∩ (↑L.noncores : Set V) = X \ (↑L.terminals : Set V) := by
    ext x; simp [noncores]
  rw [he] at hQ
  refine ⟨Q,hQ,?_,?_⟩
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
theorem trees_and_paths [Nonempty V] :
    ∃ D : Access.Reserved G (↑L.E : Set V) (Fin 411), L.HasPaths S D ∧
      ∀ i x, base n / 8000 * r.f ≤ ((L.factor.neighborSet x ∩ D.targets i).ncard : ℝ) := by
  obtain ⟨D,hd,ht⟩ := A.reserved
  refine ⟨D,A.paths hd,?_⟩
  intro i x
  rw [ht,← Join.offers_card]
  exact A.host i x

end Prepared

end

end Chvatal.Modules.Layout
