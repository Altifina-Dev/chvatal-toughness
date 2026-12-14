import Chvatal.Assembly.Rest

/-!
# Completing the cover across all modules

Each old path has both ends among the remaining core vertices.
Only their module matters for parity. Thus each stage of the
sequential construction can treat the paths already made as
prescribed edges, including paths joining two different cores.
-/

namespace Chvatal.Assembly

open SimpleGraph Modules Join.Sample
open scoped Classical

noncomputable section

universe u

variable {V : Type u} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {d k C t f q : ℕ} {γ ξ c : ℝ} (D : Construction G d k C t f q γ ξ c)
    (R : Set V)

lemma rest_in (i : Idx D) : Set.range (includeRest D R i) ⊆ i.val := by
  rintro _ ⟨x,rfl⟩
  exact (localMap D i x.val).property

lemma rest_subset (i : Idx D) : Set.range (includeRest D R i) ⊆ R := by
  rintro _ ⟨x,rfl⟩
  exact x.property

lemma rest_union :
    (⋃ i, Set.range (includeRest D R i)) = R ∩ (↑D.layout.terminals : Set V) := by
  ext x
  constructor
  · intro hx
    obtain ⟨i,⟨⟨j,y⟩,hp⟩,rfl⟩ := Set.mem_iUnion.mp hx
    exact ⟨hp,mem_scope.mpr ⟨⟨⟨i,j⟩,y⟩,rfl⟩⟩
  · rintro ⟨hx,ht⟩
    obtain ⟨⟨⟨i,j⟩,y⟩,rfl⟩ := mem_scope.mp ht
    exact Set.mem_iUnion.mpr ⟨i,⟨⟨j,y⟩,hx⟩,rfl⟩

lemma protected_apart (i : Idx D) :
    Disjoint (protectedSet D)
      (includeRest D R i '' (tint D R i 2 ∪ tint D R i 3 ∪ tint D R i 4)) := by
  refine Set.disjoint_left.mpr ?_
  rintro _ hp ⟨x,(hx|hx)|hx,rfl⟩
  · exact Set.disjoint_left.mp (band_protected D 2) hx hp
  · exact Set.disjoint_left.mp (band_protected D 3) hx hp
  · exact Set.disjoint_left.mp (band_protected D 4) hx hp

variable {R}

lemma Choices.finish (hs : Setup.{u} d k C t f q γ ξ c) (L : ∀ i : Idx D, Choices D i)
    (seq : Sequential.{u}) (R : Set V) (hb : base D \ exitsArea D ⊆ R) (hsafe : safe D ⊆ R) :
    ∃ (H : SimpleGraph V) (T : ∀ i, Set (Contact D i)), Strands.Original G R H ∧
      Strands.tips H R = ⋃ i, embed D i '' (Subtype.val '' T i) ∧
      ∀ i, Even (T i).ncard ∧ (T i).Pairwise fun x y ↦ ¬ (L i).rel x y := by
  have hp : protectedSet D ⊆ R := fun _ h ↦ hsafe (.inl h)
  obtain ⟨Q,hQ,he,hev⟩ := D.paths R ⟨hp,hb⟩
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
  obtain ⟨H,T,hH,ht,ht'⟩ := seq (includeRest D R) (fun i ↦ tint D R i 2)
    (fun i ↦ tint D R i 3) (fun i ↦ tint D R i 4)
    (fun i x y ↦ (L i).rel (toContact D R i x) (toContact D R i y))
    ha (rest_subset D R) hcov he'
    (fun i ↦ (protected_apart D R i).mono_left (fun _ hx ↦ (he hx).1)) hev'
    (fun i ↦ block D R i (hs.levels _) (L i) hsafe)
  refine ⟨H,fun i ↦ toContact D R i '' T i,hH,ht.trans ?_,?_⟩
  · apply Set.iUnion_congr
    intro i
    rw [Set.image_image,Set.image_image,Set.image_image]
    rfl
  · intro i
    rw [Set.ncard_image_of_injective _ (toContact D R i).injective]
    refine ⟨(ht' i).1,?_⟩
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ hxy
    exact (ht' i).2 hx hy (fun heq ↦ hxy (congrArg _ heq))

end

end Chvatal.Assembly
