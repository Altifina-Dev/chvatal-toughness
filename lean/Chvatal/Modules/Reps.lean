import Chvatal.Modules.Classes

/-!
# Representatives for the parity tree

For each label prepare disjoint blocks of candidate children.
The factor degree estimate bounds the number of vertices
whose possible representatives lie in a fixed set. This gives
Hall's inequality for the blocks, including blocks of distinct
labels.
-/

namespace Chvatal.Modules

open Finset SimpleGraph ShortTrees Join.Sample Probabilities
open scoped Classical

noncomputable section

universe u

variable {V I : Type u} [DecidableEq V] [Fintype V] [Fintype I] {G F : SimpleGraph V}
    {P : Finset V} {s f n : ℕ} {a : ℝ}

lemma choose_reps (hf : 0 < f) (ha : 0 < a) (hs : 1 ≤ (s:ℝ) * a)
    (hd : ∀ x, (F.neighborSet x).ncard = f)
    (hp : ∀ x, a * f ≤ ((offers F P x).card : ℝ))
    (e : I × Fin s ↪ V) :
    ∃ (rep : I ↪ ↥P) (z : I → Fin s), ∀ i, F.Adj (rep i).val (e (i,z i)) := by
  let O (i : I) := univ.biUnion (fun j : Fin s ↦ offers F P (e (i,j)))
  have hall (B : Finset I) : B.card ≤ (B.biUnion O).card := by
    let N := B.biUnion O
    let M := (B ×ˢ (univ : Finset (Fin s))).image e
    have hh := Join.blocked_bound (M := M) hf ha (fun x ↦ (hd x).le)
      (fun x _ ↦ hp x) N
    have he : Join.blocked F M P N = M := by
      apply filter_true_of_mem
      intro x hx
      obtain ⟨⟨i,j⟩,hij,rfl⟩ := mem_image.mp hx
      exact fun _ hy ↦ mem_biUnion.mpr ⟨i,(mem_product.mp hij).1,mem_biUnion.mpr
        ⟨j,mem_univ _,hy⟩⟩
    rw [he,le_div_iff₀ ha] at hh
    unfold M at hh
    rw [card_image_of_injective _ e.injective,card_product,card_univ,
      Fintype.card_fin,Nat.cast_mul,mul_assoc] at hh
    exact_mod_cast (le_mul_of_one_le_right (Nat.cast_nonneg B.card) hs).trans hh
  obtain ⟨g,hg,hg'⟩ := (all_card_le_biUnion_card_iff_existsInjective' O).mp hall
  have hh (i : I) : ∃ j : Fin s, g i ∈ P ∧ F.Adj (g i) (e (i,j)) := by
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp (hg' i)
    exact ⟨j,(mem_filter.mp hj).1,(mem_filter.mp hj).2.symm⟩
  choose z hz using hh
  let rep : I ↪ ↥P :=
    ⟨fun i ↦ ⟨g i,(hz i).1⟩, fun _ _ h ↦ hg (congrArg Subtype.val h)⟩
  exact ⟨rep,z,fun i ↦ (hz i).2⟩

omit [Fintype I] [Fintype V] [DecidableEq V] in
lemma split_candidates {D : I → Finset V}
    (hd : Pairwise (fun i j ↦ Disjoint (D i) (D j)))
    (hs : ∀ i, n*s ≤ (D i).card) :
    ∃ e : (I × Fin n) × Fin s ↪ V, ∀ i j k, e ((i,j),k) ∈ D i := by
  have he (i : I) : Nonempty ((Fin n × Fin s) ↪ ↥(D i)) := by
    apply Function.Embedding.nonempty_of_card_le
    simpa using hs i
  let g (i : I) := Classical.choice (he i)
  let f (z : (I × Fin n) × Fin s) := (g z.1.1 (z.1.2,z.2)).val
  have hf : Function.Injective f := by
    rintro ⟨⟨i,j⟩,k⟩ ⟨⟨i',j'⟩,k'⟩ h
    change (g i (j,k)).val = (g i' (j',k')).val at h
    have hi : i = i' := by
      by_contra hn
      exact disjoint_left.mp (hd hn) (g i (j,k)).property (h.symm ▸ (g i' (j',k')).property)
    subst i'
    have hh := Prod.mk.inj ((g i).injective (Subtype.ext h))
    exact Prod.ext (Prod.ext rfl hh.1) hh.2
  exact ⟨⟨f,hf⟩,fun i j k ↦ (g i (j,k)).property⟩

end

end Chvatal.Modules

/-!
# A preferred child in a core for the prescribed representatives

A single core factor neighborhood per module suffices if the
factor degree exceeds a constant fixed before the choice of f.
This avoids any rounding loss in the core-order estimate.
-/

namespace Chvatal.Modules.Layout

open Finset SimpleGraph ShortTrees Join.Sample Probabilities
open scoped Classical

noncomputable section

universe u

variable {V : Type u} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {H : ℕ → ℕ} {l n s : ℕ} {r : Plan.{u}} (L : Layout G H l r)

def terminals := scope L.coreMap

lemma terminals_available : L.terminals ⊆ L.available := by
  intro x hx
  obtain ⟨z,rfl⟩ := mem_scope.mp hx
  exact L.core_available z

def candidates (D : Finset V) (i : ↥L.modules) := (L.terminals ∩ D).filter (· ∈ i.val)

lemma candidates_disjoint (D : Finset V) :
    Pairwise (fun i j ↦ Disjoint (L.candidates D i) (L.candidates D j)) := by
  intro i j h
  refine disjoint_left.mpr ?_
  intro x hx hy
  exact Set.disjoint_left.mp (L.packed.disjoint i.property j.property (fun e ↦ h (Subtype.ext e)))
    (mem_filter.mp hx).2 (mem_filter.mp hy).2

variable {L} {C : Type*} [Fintype C] {p : C → ℝ} {a : ℝ} {R : ℕ} {Z : C → Finset V}

lemma Shades.candidates_size (h : L.Shades p Z R) (hp : Probabilities p a)
    (c : C) (i : ↥L.modules) : p c * r.f / 4 ≤ ((L.candidates (Z c) i).card : ℝ) := by
  obtain ⟨J,hJ⟩ := (L.inside i).nonempty
  obtain ⟨x,hx⟩ := ((L.inside i).packed.good J hJ).2.1
  let j : L.CoreIndex := ⟨i,⟨J,hJ⟩⟩
  let v : L.CoreVertex j := ⟨x,hx⟩
  let e := (inc L.CoreVertex j).trans L.coreMap
  apply (h.cores hp c j v).trans
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn e
  · intro y hy
    have hh := mem_part.mp (mem_part.mp (mem_filter.mp hy).1)
    exact mem_filter.mpr ⟨mem_inter.mpr ⟨in_scope _ _,hh⟩,y.val.property⟩
  · exact e.injective.injOn

structure Representatives (L : Layout G H l r) (P D : Finset V) (m : ℕ) where
  rep : ↥L.modules × Fin m ↪ ↥P
  child : ↥L.modules × Fin m ↪ V
  edge : ∀ i, G.Adj (rep i).val (child i)
  target : ∀ i, child i ∈ L.candidates D i.1

abbrev paritySet (Y : TreeColor n → Finset L.EVertex) :=
  (Y (.inr true)).image (inclusion L.E)

lemma representatives {Y : TreeColor n → Finset L.EVertex}
    (h : L.Classes (mass n) Y (.inr false)) (hz : L.Shades p Z R) (hp : Probabilities p a)
    (c : C) (hs : 1 ≤ (s:ℝ) * (base n / 8000))
    (hf : (((n+1)*s : ℕ) : ℝ) ≤ p c * r.f / 4) :
    Nonempty (L.Representatives (paritySet (L := L) Y) (Z c) (n+1)) := by
  have hc : ∀ i, (n+1)*s ≤ (L.candidates (Z c) i).card :=
    fun i ↦ Nat.cast_le.mp (hf.trans (hz.candidates_size hp c i))
  obtain ⟨e,he⟩ := split_candidates (L.candidates_disjoint _) hc
  have hb : ∀ x, base n / 8000 * r.f ≤ ((offers L.factor (paritySet (L := L) Y) x).card : ℝ) := by
    intro x
    have hh := h.host (.inr true) x
    unfold paritySet
    linarith only [hh,mul_le_mul_of_nonneg_right ((masses n).lower (.inr true))
      (Nat.cast_nonneg r.f)]
  have hpos := base_pos n
  obtain ⟨rep,z,hz'⟩ := choose_reps r.factor_positive (by positivity) hs L.degree hb e
  let child : ↥L.modules × Fin (n+1) ↪ V :=
    ⟨fun i ↦ e (i,z i),fun _ _ h ↦ (Prod.mk.inj (e.injective h)).1⟩
  exact ⟨⟨rep,child,fun i ↦ L.sub (hz' i),fun i ↦ he _ _ _⟩⟩

end

end Chvatal.Modules.Layout

/-!
# Combining the child assignments

Disjoint target sets allow assignments to be put together.
Even overlapping lists of parents cause no difficulty since
only one assignment is needed at each parent.
-/

namespace Chvatal.Modules

open Finset SimpleGraph ShortTrees Join.Sample Probabilities
open scoped Classical

noncomputable section

universe u

variable {V I : Type u} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {X Y X' Y' T : Finset V} {m : ℕ}

namespace Children

omit [Fintype V] [DecidableEq V] in
lemma mono (h : Children G X Y m) (hx : X' ⊆ X) (hy : Y ⊆ Y') :
    Children G X' Y' m := by
  obtain ⟨J,hd,hj⟩ := h
  exact ⟨J,fun _ hi _ hi' ↦ hd (hx hi) (hx hi'),fun x h ↦
    ⟨(hj x (hx h)).1,(hj x (hx h)).2.trans (filter_subset_filter _ hy)⟩⟩

omit [Fintype V] in
lemma union (h : Children G X Y m) (h' : Children G X' Y' m) (hy : Disjoint Y Y') :
    Children G (X ∪ X') (Y ∪ Y') m := by
  obtain ⟨J,hd,hj⟩ := h
  obtain ⟨K,hd',hk⟩ := h'
  let A (x : V) := if x ∈ X then J x else K x
  have hh (x : V) (hx : x ∈ X) (y : V) (hy' : y ∈ X') : Disjoint (J x) (K y) :=
    hy.mono ((hj x hx).2.trans (filter_subset _ _)) ((hk y hy').2.trans (filter_subset _ _))
  refine ⟨A,?_,?_⟩
  · intro x hx y hz hn
    obtain hx : x ∈ X ∨ x ∈ X' := mem_union.mp hx
    obtain hz : y ∈ X ∨ y ∈ X' := mem_union.mp hz
    change Disjoint (A x) (A y)
    unfold A
    split <;> rename_i h₁ <;> split <;> rename_i h₂
    · exact hd h₁ h₂ hn
    · exact hh _ h₁ _ (hz.resolve_left h₂)
    · exact (hh _ h₂ _ (hx.resolve_left h₁)).symm
    · exact hd' (hx.resolve_left h₁) (hz.resolve_left h₂) hn
  · intro x hx
    unfold A
    split
    · rename_i h
      exact ⟨(hj x h).1,(hj x h).2.trans (filter_subset_filter _ subset_union_left)⟩
    · rename_i h
      have hh' := hk x ((mem_union.mp hx).resolve_left h)
      exact ⟨hh'.1,hh'.2.trans (filter_subset_filter _ subset_union_right)⟩

variable [Fintype I]

omit [Fintype V] in
lemma many {B P : I → Finset V}
    (h : ∀ i, Children G (B i) (P i) m)
    (hd : Pairwise (fun i j ↦ Disjoint (P i) (P j))) :
    Children G (univ.biUnion B) (univ.biUnion P) m := by
  suffices hh : ∀ D : Finset I, Children G (D.biUnion B) (D.biUnion P) m from hh _
  intro D
  induction D using Finset.induction_on with
  | empty =>
    simp only [biUnion_empty]
    exact ⟨fun _ ↦ ∅,by simp,by simp⟩
  | @insert i D hi ih =>
    rw [biUnion_insert,biUnion_insert]
    refine (h i).union ih (disjoint_left.mpr ?_)
    intro x hx hy
    obtain ⟨j,hj,hj'⟩ := mem_biUnion.mp hy
    exact disjoint_left.mp (hd (show i ≠ j from fun he ↦ hi (he.symm ▸ hj))) hx hj'

omit [Fintype V] in
lemma lift {D : Set V} {X Y : Finset ↥D}
    (h : Children (G.induce D) X Y m) :
    Children G (X.image Subtype.val) (Y.image Subtype.val) m := by
  obtain ⟨J,hd,hj⟩ := h
  let A (x : V) := if hx : x ∈ D then (J ⟨x,hx⟩).image Subtype.val else ∅
  have he (x : ↥D) : A x.val = (J x).image Subtype.val := by simp [A,x.property]
  refine ⟨A,?_,?_⟩
  · intro x hx y hy hn
    obtain ⟨x',hx',rfl⟩ := mem_image.mp hx
    obtain ⟨y',hy',rfl⟩ := mem_image.mp hy
    change Disjoint (A x'.val) (A y'.val)
    rw [he,he]
    refine disjoint_left.mpr ?_
    intro z hz hz'
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    obtain ⟨v,hv,heq⟩ := mem_image.mp hz'
    exact disjoint_left.mp (hd hx' hy' (fun h ↦ hn (congrArg Subtype.val h))) hu
      ((show v = u from Subtype.ext heq) ▸ hv)
  · intro x hx
    obtain ⟨x',hx',rfl⟩ := mem_image.mp hx
    rw [he,card_image_of_injective _ Subtype.val_injective]
    refine ⟨(hj _ hx').1,?_⟩
    intro y hy
    obtain ⟨y',hy',rfl⟩ := mem_image.mp hy
    obtain ⟨hy'',hadj⟩ := mem_filter.mp ((hj _ hx').2 hy')
    exact mem_filter.mpr ⟨mem_image_of_mem _ hy'',hadj⟩

end Children

end

end Chvatal.Modules

/-!
# Five children for each vertex outside the cores

Combine the two assignments in each module and then take
their union over all modules. The two remaining assignments
use the reserved class within the first set and one outside
color. No assignment uses the parity class.
-/

namespace Chvatal.Modules.Layout

open Finset SimpleGraph ShortTrees Join.Sample Probabilities
open scoped Classical

noncomputable section

universe u

variable {V : Type u} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {H : ℕ → ℕ} {l n : ℕ} {r : Plan.{u}} (L : Layout G H l r)

def modulePlus (i : ↥L.modules) := part (inc (Vertices L.modules) i) L.plusSet

def moduleMarks (i : ↥L.modules) :=
  (L.inside i).marks.image (inclusion (L.modulePlus i))

def moduleFree (i : ↥L.modules) := L.modulePlus i \ L.moduleMarks i

def ambient (i : ↥L.modules) (X : Finset (Vertices L.modules i)) := X.image Subtype.val

def safe := univ.biUnion fun i ↦ L.ambient i (L.moduleFree i)

def localColor (Z : Finset V) (i : ↥L.modules) :=
  part (inc (Vertices L.modules) i) (part (place L.packed.disjoint) Z)

def localParents (i : ↥L.modules) := (L.inside i).left ∪ L.modulePlus i
def localTargets (Z : Finset V) (i : ↥L.modules) := L.moduleFree i ∪ L.localColor Z i

lemma mem_removed (i : ↥L.modules) (x : Vertices L.modules i)
    (hx : x ∈ L.modulePlus i) : x.val ∈ L.removed :=
  mem_image.mpr ⟨inc (Vertices L.modules) i x,mem_part.mp hx,rfl⟩

lemma safe_removed : L.safe ⊆ L.removed := by
  intro x hx
  obtain ⟨i,_,hx⟩ := mem_biUnion.mp hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  exact L.mem_removed i y (mem_sdiff.mp hy).1

lemma removed_E : Disjoint L.removed L.E := by
  refine disjoint_left.mpr ?_
  intro x hx
  obtain ⟨⟨i,y⟩,_,rfl⟩ := mem_image.mp hx
  exact (L.packed.good _ i.property).1 y.property

lemma on_modules (Z : Finset V)
    (h : ∀ i, Children (G.induce i.val) (L.localParents i) (L.localTargets Z i) 5) :
    Children G (univ.biUnion fun i ↦ L.ambient i (L.localParents i)) (L.safe ∪ Z) 5 := by
  have hh : Pairwise (fun i j ↦ Disjoint
      (L.ambient i (L.localTargets Z i)) (L.ambient j (L.localTargets Z j))) := by
    intro i j hn
    refine disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    obtain ⟨v,_,he⟩ := mem_image.mp hy
    exact Set.disjoint_left.mp (L.packed.disjoint i.property j.property (fun e ↦ hn (Subtype.ext e)))
      u.property (he ▸ v.property)
  refine (Children.many (B := fun i ↦ L.ambient i (L.localParents i))
    (fun i ↦ (h i).lift) hh).mono (by rfl) ?_
  intro x hx
  obtain ⟨i,_,hx⟩ := mem_biUnion.mp hx
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  rcases mem_union.mp hu with hu|hu
  · exact mem_union_left _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_image_of_mem _ hu⟩)
  · exact mem_union_right _ (mem_part.mp (mem_part.mp hu))

lemma parent_cover :
    univ \ L.terminals ⊆ (L.left ∪ L.E) ∪
      (univ.biUnion fun i ↦ L.ambient i (L.localParents i)) := by
  intro x hx
  by_cases he : x ∈ L.E
  · exact mem_union_left _ (mem_union_right _ he)
  by_cases hm : x ∈ ⋃₀ L.modules
  case neg =>
    have hh : x ∈ (↑L.left : Set V) := by rw [L.remainder]; exact ⟨he,hm⟩
    exact mem_union_left _ (mem_union_left _ hh)
  obtain ⟨D,hD,hxD⟩ := hm
  let i : ↥L.modules := ⟨D,hD⟩
  let u : Vertices L.modules i := ⟨x,hxD⟩
  refine mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_image.mpr ⟨u,?_,rfl⟩⟩)
  by_cases hp : u ∈ L.modulePlus i
  · exact mem_union_right _ hp
  apply mem_union_left
  change u ∈ (↑(L.inside i).left : Set (Vertices L.modules i))
  rw [(L.inside i).remainder]
  refine ⟨hp,?_⟩
  rintro ⟨C,hC,hu⟩
  let j : L.CoreIndex := ⟨i,⟨C,hC⟩⟩
  exact (mem_sdiff.mp hx).2 (mem_scope.mpr ⟨⟨j,⟨u,hu⟩⟩,rfl⟩)

def insideSet (Y : TreeColor n → Finset L.EVertex) :=
  (Y (.inr false)).image (inclusion L.E)

def targets (Y : TreeColor n → Finset L.EVertex) (A B : Finset V) :=
  (L.insideSet Y ∪ A) ∪ (L.safe ∪ B)

lemma available_disjoint {D : Finset V} (hd : D ⊆ L.available) :
    Disjoint D L.E ∧ Disjoint D L.removed := by
  refine ⟨disjoint_left.mpr ?_,disjoint_left.mpr ?_⟩
  · exact fun _ hx hy ↦ (mem_sdiff.mp (hd hx)).2 (mem_union_left _ hy)
  · exact fun _ hx hy ↦ (mem_sdiff.mp (hd hx)).2 (mem_union_right _ hy)

lemma inside_E (Y : TreeColor n → Finset L.EVertex) : L.insideSet Y ⊆ L.E := by
  intro x hx
  obtain ⟨u,_,rfl⟩ := mem_image.mp hx
  exact u.property

variable {L} {C : Type*} [Fintype C] {p : C → ℝ} {a : ℝ} {R : ℕ} {Z : C → Finset V}
    {b c : C} {Y : TreeColor n → Finset L.EVertex}

lemma Shades.five (h : L.Shades p Z R) (hp : Probabilities p a)
    (hb : p b = 1/8) (hc : p c = 1/8) (hne : b ≠ c)
    (hy : L.Classes (mass n) Y (.inr false)) :
    Children G (univ \ L.terminals) (L.targets Y (Z b) (Z c)) 5 := by
  have h₁ := L.available_disjoint (h.1.1 b)
  have h₂ := L.available_disjoint (h.1.1 c)
  have hh := hy.children.union (h.host_children hp hb)
    (h₁.1.symm.mono_left (L.inside_E Y))
  have hm := L.on_modules (Z c) (fun i ↦ by
    refine (L.inside i).inner.children.union (h.module_children hp hc i)
      (disjoint_left.mpr ?_)
    exact fun x hx hx' ↦ disjoint_left.mp h₂.2 (mem_part.mp (mem_part.mp hx'))
      (L.mem_removed i x (mem_sdiff.mp hx).1))
  refine (hh.union hm ?_).mono L.parent_cover (by rfl)
  exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr
    ⟨L.removed_E.symm.mono (L.inside_E Y) L.safe_removed,h₂.1.symm.mono_left (L.inside_E Y)⟩,
    disjoint_union_right.mpr ⟨h₁.2.mono_right L.safe_removed,h.1.2.1 hne⟩⟩

end

end Chvatal.Modules.Layout

/-!
# Descending children with prescribed first edges

The peeling argument leaves four children at each vertex.
Replace child zero of each prescribed representative by its
extra child. These extra children already lie in cores, so
the same rank still decreases on all edges between parents.
-/

namespace Chvatal.Modules

open Finset SimpleGraph ShortTrees Join.Sample Probabilities
open scoped Classical

noncomputable section

universe u

variable {V I : Type u} [DecidableEq V] {G : SimpleGraph V} {T B D : Finset V}

lemma Children.rank (h : Children G B T 5) : Nonempty (ShortTrees.Children G T B 4) := by
  obtain ⟨J,hd,hj⟩ := h
  obtain ⟨r, hrank⟩ := exists_rank (s := 4) hd (fun _ hx ↦ (hj _ hx).1)
  let A (x : V) := (J x).filter (fun y ↦ y ∈ B → r y < r x)
  have he : ∀ x ∈ B, Nonempty (Fin 4 ↪ ↥(A x)) := by
    intro x hx
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin, Fintype.card_coe]
    exact hrank x hx
  let f (i : Fin 4) (x : V) := if hx : x ∈ B then
    ((Classical.choice (he x hx)) i).val else x
  have hf : ∀ i x, x ∈ B → f i x ∈ A x := by
    intro i x hx
    unfold f
    rw [dite_eq_left hx]
    exact Subtype.property _
  refine ⟨f, r, ?_, ?_, ?_⟩
  · intro i x hx
    exact (mem_filter.mp ((hj x hx).2 (mem_filter.mp (hf i x hx)).1)).symm
  · intro i j x y hx hy heq
    have hxy : x = y := by
      by_contra hn
      have hi := (mem_filter.mp (hf i x hx)).1
      have hj' := (mem_filter.mp (hf j y hy)).1
      exact disjoint_left.mp (hd hx hy hn) hi (heq ▸ hj')
    subst y
    simp only [f, dite_eq_left hx] at heq
    exact ⟨(Classical.choice (he x hx)).injective (Subtype.ext heq), rfl⟩
  · exact fun i x hx ↦ (mem_filter.mp (hf i x hx)).2

lemma preferred (h : Children G B T 5) (e z : I ↪ V)
    (hz : ∀ i, z i ∈ D ∧ z i ∉ B ∧ G.Adj (e i) (z i))
    (hT : Disjoint T D) :
    ∃ C : ShortTrees.Children G (T ∪ D) B 4, ∀ i, C.child 0 (e i) = z i := by
  let A := Classical.choice h.rank
  let M (j : Fin 4) (x : V) := j = 0 ∧ ∃ i, e i = x
  let f (j : Fin 4) (x : V) := if hm : M j x then z hm.2.choose else A.child j x
  have hh (j x) (hm : M j x) :
      f j x ∈ D ∧ f j x ∉ B ∧ G.Adj x (f j x) := by
    rw [show f j x = z hm.2.choose from dite_eq_left hm]
    have h' := hz hm.2.choose
    rwa [hm.2.choose_spec] at h'
  have hn (j x) (hm : ¬ M j x) : f j x = A.child j x := dite_eq_right hm
  refine ⟨⟨f,A.rank,?_,?_,?_⟩,?_⟩
  · intro j x hx
    by_cases hm : M j x
    · exact ⟨(hh j x hm).2.2,mem_union_right _ (hh j x hm).1⟩
    rw [hn _ _ hm]
    exact ⟨(A.good j x hx).1,mem_union_left _ (A.good j x hx).2⟩
  · intro j k x y hx hy he
    by_cases hm : M j x
    · by_cases hm' : M k y
      · have he' : z hm.2.choose = z hm'.2.choose := by
          simpa only [f,dite_eq_left hm,dite_eq_left hm'] using he
        exact ⟨hm.1.trans hm'.1.symm,hm.2.choose_spec.symm.trans
          ((congrArg e (z.injective he')).trans hm'.2.choose_spec)⟩
      · rw [hn _ _ hm'] at he
        exact (disjoint_left.mp hT (A.good k y hy).2 (he ▸ (hh j x hm).1)).elim
    · rw [hn _ _ hm] at he
      by_cases hm' : M k y
      · exact (disjoint_left.mp hT (A.good j x hx).2 (he.symm ▸ (hh k y hm').1)).elim
      rw [hn _ _ hm'] at he
      exact A.inj _ _ _ _ hx hy he
  · intro j x hx hy
    by_cases hm : M j x
    · exact ((hh _ _ hm).2.1 hy).elim
    rw [hn _ _ hm] at hy ⊢
    exact A.down j x hx hy
  · intro i
    change f 0 (e i) = z i
    have hm : M 0 (e i) := ⟨rfl,i,rfl⟩
    unfold f
    rw [dite_eq_left hm,e.injective hm.2.choose_spec]

end

end Chvatal.Modules

/-!
# Labels for the final partition

The preferred child of a representative already belongs to
a core. The endpoint of its preferred path therefore has
the prescribed label. These representatives also encode
all labels by vertices in the starting set.
-/

namespace Chvatal.Modules

open Finset SimpleGraph ShortTrees Join.Sample Probabilities
open scoped Classical

noncomputable section

universe u

variable {V I : Type u} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {H : ℕ → ℕ} {l n : ℕ} {r : Plan.{u}} {L : Layout G H l r}

structure Labels (P : Finset V) (m : ℕ) (g : V → I) where
  code : I × Fin m ↪ V
  mem : ∀ i, code i ∈ P
  right : ∀ i, g (code i) = i.1

namespace Labels

variable {P : Finset V} {g : V → I} (D : Labels P (n+1) g)

def block (x : V) := D.code (g x,0)

omit [DecidableEq V] [Fintype V] in
lemma block_eq (x y : V) : D.block x = D.block y ↔ g x = g y := by
  constructor
  · intro h
    exact (Prod.mk.inj (D.code.injective h)).1
  · intro h
    simp [block,h]

omit [Fintype V] in
lemma large : Large P (n+1) D.block := by
  intro x _
  let f (j : Fin (n+1)) := D.code (g x,j)
  have he : univ.image f ⊆ P.filter (fun y ↦ D.block y = D.block x) := by
    intro z hz
    obtain ⟨j,_,rfl⟩ := mem_image.mp hz
    exact mem_filter.mpr ⟨D.mem _,(D.block_eq _ _).mpr (D.right _)⟩
  have hh := card_le_card he
  rwa [card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj (D.code.injective h)).2),
    card_univ,Fintype.card_fin] at hh

end Labels

namespace Layout

variable [Nonempty ↥L.modules]

def owner (L : Layout G H l r) [Nonempty ↥L.modules] (x : V) : ↥L.modules :=
  if h : ∃ i : ↥L.modules, x ∈ i.val then h.choose else Classical.arbitrary _

lemma owner_of {x : V} (i : ↥L.modules) (h : x ∈ i.val) : L.owner x = i := by
  have hh : ∃ j : ↥L.modules, x ∈ j.val := ⟨i,h⟩
  rw [owner,dite_eq_left hh]
  apply Subtype.ext
  by_contra hn
  exact Set.disjoint_left.mp (L.packed.disjoint hh.choose.property i.property hn) hh.choose_spec h

def noncores (L : Layout G H l r) := univ \ L.terminals

omit [Nonempty ↥L.modules] in
lemma noncore_iff {x : V} : x ∈ L.noncores ↔ x ∉ L.terminals := by simp [noncores]

variable {P : Finset L.EVertex} {D T : Finset V}

omit [Nonempty ↥L.modules] in
lemma in_noncores {x : V} (hx : x ∈ L.E) : x ∈ L.noncores := by
  rw [noncore_iff]
  exact fun h ↦ (mem_sdiff.mp (L.terminals_available h)).2 (mem_union_left _ hx)

def label (C : ShortTrees.Children G T L.noncores 4) (x : L.EVertex) :=
  L.owner (C.root 0 x.val)

lemma use_reps (A : Representatives (L := L) (P.image (inclusion L.E)) D (n+1))
    (h : Children G L.noncores T 5) (hd : Disjoint T D) :
    ∃ C : ShortTrees.Children G (T ∪ D) L.noncores 4,
      Nonempty (Labels P (n+1) (label C)) := by
  let e : ↥L.modules × Fin (n+1) ↪ V :=
    A.rep.trans ⟨Subtype.val,Subtype.val_injective⟩
  have hz (i) : A.child i ∈ D ∧ A.child i ∉ L.noncores ∧ G.Adj (e i) (A.child i) := by
    have hh := mem_inter.mp (mem_filter.mp (A.target i)).1
    exact ⟨hh.2,fun h ↦ noncore_iff.mp h hh.1,A.edge i⟩
  obtain ⟨C,hC⟩ := preferred h e A.child hz hd
  have hrep (i) : ∃ y ∈ P, y.val = e i := mem_image.mp (A.rep i).property
  choose f hf he using hrep
  have hfi : Function.Injective f := by
    intro i j hh
    exact e.injective ((he i).symm.trans ((congrArg Subtype.val hh).trans (he j)))
  refine ⟨C,⟨⟨⟨f,hfi⟩,hf,?_⟩⟩⟩
  intro i
  have hx : e i ∈ L.noncores := by rw [← he]; exact L.in_noncores (f i).property
  have hh : C.root 0 (e i) = A.child i := by
    unfold ShortTrees.Children.root
    rw [(follow_law (C.down 0) _).1 hx,hC,(follow_law (C.down 0) _).2 (hz i).2.1]
  change L.owner (C.root 0 (f i).val) = i.1
  rw [he,hh]
  exact L.owner_of i.1 (mem_filter.mp (A.target i)).2

end Layout

end

end Chvatal.Modules
