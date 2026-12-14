import Chvatal.Access.Labels
import Chvatal.Access.Stages

/-!
# Joining the groups with the middle trees

Each group reserves distinct leaves for the 400 trees. Their interiors
are disjoint because they lie in distinct cores. The labelled paths
therefore form a single bundle.
-/

namespace Chvatal.Access

open SimpleGraph

universe u v

variable {V : Type u} {A : Type v} {G : SimpleGraph V} {X E : Set V} {U : A → Set V}

theorem LabelTrees.Connects.merge {T : LabelTrees G X A} {Q : Fin 400 → Set (SwitchPath G)}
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

def middle (i : Fin 400) : Fin 411 := ⟨i.val + 10, by omega⟩

lemma middle_inj : Function.Injective middle := by
  intro i j h
  have : i.val + 10 = j.val + 10 := congrArg Fin.val h
  omega

theorem full [Finite V] (P : ExitSystem G X E) : Full.{u,v} G X (P.area 10) 512 := by
  classical
  intro A _ U h large
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact ⟨∅, Bundle.empty, Joins.trivial _⟩
  let := Fintype.ofFinite V
  have enough (a : A) : Nonempty (Fin 400 ↪ U a) := by
    refine Function.Embedding.nonempty_of_card_le ?_
    rw [Fintype.card_fin, Set.fintypeCard_eq_ncard]
    exact le_trans (by decide : 400 ≤ 512 + 2) (large a)
  let f (a : A) := (enough a).some
  let L (i : Fin 400) : A ↪ V :=
    ⟨fun a ↦ f a i, fun a b he ↦ h.unique (f a i).property
      ((show (f a i).val = (f b i).val from he).symm ▸ (f b i).property)⟩
  let T : LabelTrees G X A :=
    ⟨fun i ↦ P.core (middle i), fun i ↦ P.tree (middle i), L,
      fun i a ↦ h.subset a (f a i).property⟩
  obtain ⟨Q, hQ⟩ := T.connected_paths
  refine ⟨_, hQ.merge h (fun i a ↦ (f a i).property)
    (fun a _ _ he ↦ (f a).injective (Subtype.ext he))
    (fun _ _ hn ↦ P.separate (middle_inj.ne hn)) ?_ (P.avoid.mono_right (P.subset 10))⟩
  intro i z hz
  exact ⟨middle i, Nat.le_add_left _ _, by change i.val + 10 < 410; omega, hz⟩

end ExitSystem

end Chvatal.Access
