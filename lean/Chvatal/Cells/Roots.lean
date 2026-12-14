import Chvatal.Cells.Private

/-!
# Lifting the private trees to the host

Embed a module by its inclusion map. The tree on the image has the
same underlying graph up to isomorphism. Its vertex set and leaves
are the corresponding images.
-/

noncomputable section

namespace Chvatal.Cells

open SimpleGraph Chvatal.Access
open scoped Classical

variable {V Y : Type*} {G : SimpleGraph V} {H : SimpleGraph Y}
    {Q P : Set V} {n : ℝ} (f : G →g H) (hi : Function.Injective f)

def subtreeIso (hi : Function.Injective f) (T : G.Subgraph) : T.coe ≃g (T.map f).coe := by
  let e (x : T.verts) : (T.map f).verts := ⟨f x.val,Set.mem_image_of_mem _ x.property⟩
  have he : Function.Bijective e := by
    refine ⟨fun _ _ h => Subtype.ext (hi (congrArg Subtype.val h)),?_⟩
    rintro ⟨y,x,hx,rfl⟩
    exact ⟨⟨x,hx⟩,rfl⟩
  refine ⟨Equiv.ofBijective e he,?_⟩
  intro x y
  constructor
  · rintro ⟨u,v,h,hu,hv⟩
    obtain rfl : u = x.val := hi hu
    obtain rfl : v = y.val := hi hv
    exact h
  · exact fun h => ⟨x.val,y.val,h,rfl,rfl⟩

def liftTree (hi : Function.Injective f) (T : Rooted G) : Rooted H where
  tree := T.tree.map f
  isTree := (subtreeIso f hi T.tree).isTree_iff.mp T.isTree
  root := ⟨f T.root.val,Set.mem_image_of_mem _ T.root.property⟩

theorem liftTree_leaves (T : Rooted G) :
    (liftTree f hi T).leaves = f '' T.leaves := by
  have h (x) : (liftTree f hi T).tree.neighborSet (f x) = f '' T.tree.neighborSet x := by
    ext y
    constructor
    · rintro ⟨u,v,h,hu,rfl⟩
      obtain rfl : u = x := hi hu
      exact ⟨v,h,rfl⟩
    · rintro ⟨y,h,rfl⟩
      exact ⟨x,y,h,rfl,rfl⟩
  ext y
  constructor
  · rintro ⟨⟨x,hx,rfl⟩,hd⟩
    rw [h,Set.ncard_image_of_injective _ hi] at hd
    exact ⟨x,⟨hx,hd⟩,rfl⟩
  · rintro ⟨x,⟨hx,hd⟩,rfl⟩
    refine ⟨Set.mem_image_of_mem _ hx,?_⟩
    rwa [h,Set.ncard_image_of_injective _ hi]

include hi in
theorem PrivateTrees.map (h : PrivateTrees G Q P n) :
    PrivateTrees H (f '' Q) (f '' P) n := by
  obtain ⟨T,hr,hd,hs,hl⟩ := h
  have hex (x : ↥(f '' Q)) : ∃ q : Q, f q.val = x.val := by
    obtain ⟨q,hq,he⟩ := x.property
    exact ⟨⟨q,hq⟩,he⟩
  choose g hg using hex
  have hgi : Function.Injective g := fun x y he =>
    Subtype.ext ((hg x).symm.trans ((congrArg (fun q : Q => f q.val) he).trans (hg y)))
  refine ⟨fun x => liftTree f hi (T (g x)), fun x => (congrArg f (hr _)).trans (hg x), ?_,?_,?_⟩
  · intro q r hqr
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,hyx⟩
    exact Set.disjoint_left.mp (hd (hgi.ne hqr)) hx (hi hyx ▸ hy)
  · intro x
    have hh := Set.image_mono (f := f) (hs (g x))
    rw [Set.image_insert_eq, hg] at hh
    exact hh
  · intro q
    rw [liftTree_leaves,Set.ncard_image_of_injective _ hi]
    exact hl _

theorem PrivateTrees.lift {J : SimpleGraph V} {G : SimpleGraph Y} {e : V ↪ Y}
    (h : PrivateTrees J Q P n) (hle : J.map e ≤ G) :
    PrivateTrees G (e '' Q) (e '' P) n :=
  h.map (⟨e,fun h => hle (map_adj_apply.mpr h)⟩ : J →g G) e.injective

end Chvatal.Cells
