import Chvatal.Assembly
import Chvatal.V49.Sequence
import Chvatal.V49.Modules.Paths
import Chvatal.V49.Preserve
import Chvatal.V49.Path.Consequences

/-!
# From a preserved path edge to the specified cycle

An edge of one of the initial paths survives all core extensions.
Connecting the loose ends and completing the switches preserves the
whole cover. Neither argument has to know which path was specified.
-/

namespace Chvatal.V49

open SimpleGraph Modules Assembly
open scoped Classical

noncomputable section

universe u

variable {V : Type u} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {d k C t f q : ℕ} {γ ξ c : ℝ} (D : Construction G d k C t f q γ ξ c)
    {x y : V}

lemma finish (mark : Marked D x y) (hs : Setup.{u} d k C t f q γ ξ c) (L : ∀ i : Idx D, Choices D i)
    (R : Set V) (hb : base D \ exitsArea D ⊆ R) (hsafe : safe D ⊆ R) :
    ∃ (H : SimpleGraph V) (T : ∀ i, Set (Contact D i)), H.Adj x y ∧ Strands.Original G R H ∧
      Strands.tips H R = ⋃ i, embed D i '' (Subtype.val '' T i) ∧
      ∀ i, Even (T i).ncard ∧ (T i).Pairwise fun x y ↦ ¬ (L i).rel x y := by
  have hp : protectedSet D ⊆ R := fun _ h ↦ hsafe (.inl h)
  obtain ⟨Q,hQ,he,hev,p,hp',hxy⟩ := mark R ⟨hp,hb⟩
  have ha : Pairwise fun i j ↦ Disjoint (Set.range (includeRest D R i))
      (Set.range (includeRest D R j)) :=
    fun i j hij ↦ (modules_apart D hij).mono (rest_in D R i) (rest_in D R j)
  have he' : Access.pairedEnds Q ⊆ ⋃ i, Set.range (includeRest D R i) := by
    rw [rest_union]
    exact fun _ hx ↦ ⟨hp (he hx).1,(he hx).2⟩
  have hev' (i : Idx D) : Even ((Access.pairedEnds Q ∩ Set.range (includeRest D R i)).ncard) := by
    have hh : Access.pairedEnds Q ∩ Set.range (includeRest D R i) = Access.pairedEnds Q ∩ i.val := by
      refine Set.Subset.antisymm (fun _ h ↦ ⟨h.1,rest_in D R i h.2⟩) ?_
      rintro x ⟨hx,hi⟩
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (he' hx)
      have hij : i = j := by
        by_contra hn
        exact Set.disjoint_left.mp (modules_apart D hn) hi (rest_in D R j hj)
      exact ⟨hx,hij.symm ▸ hj⟩
    rw [hh]
    exact hev i
  have hcov : Cover G (R \ (⋃ i, Set.range (includeRest D R i))) (Access.pairedEnds Q) Q := by
    rw [rest_union,show R \ (R ∩ (↑D.layout.terminals : Set V)) = R \ ↑D.layout.terminals by
      ext; simp]
    exact hQ
  obtain ⟨H,T,hkeep,hH,ht,ht'⟩ := extend_cover (includeRest D R) (fun i ↦ tint D R i 2)
    (fun i ↦ tint D R i 3) (fun i ↦ tint D R i 4)
    (fun i x y ↦ (L i).rel (toContact D R i x) (toContact D R i y))
    ha (rest_subset D R) hcov he'
    (fun i ↦ (protected_apart D R i).mono_left (fun _ hx ↦ (he hx).1)) hev'
    (fun i ↦ block D R i (hs.levels _) (L i) hsafe)
  refine ⟨H,fun i ↦ toContact D R i '' T i,hkeep p hp' hxy,hH,ht.trans ?_,?_⟩
  · apply Set.iUnion_congr
    intro i
    rw [Set.image_image,Set.image_image,Set.image_image]
    rfl
  · intro i
    rw [Set.ncard_image_of_injective _ (toContact D R i).injective]
    refine ⟨(ht' i).1,?_⟩
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ hxy
    exact (ht' i).2 hx hy (fun heq ↦ hxy (congrArg _ heq))

theorem assemble (mark : Marked D x y) (hs : Setup.{u} d k C t f q γ ξ c) :
    Through G x y := by
  let L (i : Idx D) := Classical.choice (choose_local D i (ready_at D hs i))
  obtain ⟨I,r,M,R,hdis,hroots,hrem,hb,hsafe⟩ := prepared D hs L
  obtain ⟨H,T,he,hH,hend,hT⟩ := finish D mark hs L R hb hsafe
  obtain ⟨K,hK⟩ := connections D L T hT
  exact hK.through M hH hend hdis hroots hrem he

end

end Chvatal.V49
