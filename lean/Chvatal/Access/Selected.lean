import Chvatal.Access.Copies

/-!
# Splitting the terminals

Edges selected in the network give a subgraph in each original tree.
At the ordinary vertices this operation preserves the selected degree.
Colors on the subgraphs agreeing at the terminals give a single color
on the selected network.
-/

namespace Chvatal.Access.LabelTrees

open SimpleGraph

variable {V A : Type*} {G : SimpleGraph V} {X : Set V} {S : Set (Edge V)}
    {T : LabelTrees G X A}

def project (S : Set (Edge V)) (i : Fin 400) : SimpleGraph V :=
  fromEdgeSet {e | (i, e) ∈ S}

lemma project_sub (hs : S ⊆ T.net.active) (i : Fin 400) :
    project S i ≤ (T.tree i).graph := fun _ _ he ↦ hs he.1

lemma degree (hs : S ⊆ T.net.active) (i : Fin 400) (x : V)
    (hx : x ∉ Set.range (T.leaf i)) :
    ((project S i).neighborSet x).ncard = (S ∩ T.net.inc (.inl (i, x))).ncard := by
  let f (z : V) := (i, s(x, z))
  have hi : Function.Injective f := by
    intro u v eq
    exact Sym2.congr_right.mp (congrArg Prod.snd eq)
  have he : f '' (project S i).neighborSet x = S ∩ T.net.inc (.inl (i, x)) := by
    ext ⟨j, e⟩
    constructor
    · rintro ⟨u, hu, eq⟩
      change (i, s(x, u)) = (j, e) at eq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      have hm : T.mark i x = .inl (i, x) := by simp [mark, hx]
      exact ⟨hu.1, hs hu.1, x, Sym2.mem_mk_left _ _, hm⟩
    · rintro ⟨he, he'⟩
      obtain ⟨h, u, hu, h'⟩ := T.at_copy he'
      subst j e
      exact ⟨u, ⟨he, hu.ne⟩, rfl⟩
  rw [← he, Set.ncard_image_of_injective _ hi]

lemma color (hs : S ⊆ T.net.active)
    (connect : ∀ c, (∀ e ∈ S, Network.Same c (T.net.ends e)) → Network.Same c T.net.term)
    (d : Fin 400 → V → Bool) (c : A → Bool)
    (leaves : ∀ i a, d i (T.leaf i a) = c a)
    (adj : ∀ i x y, (project S i).Adj x y → d i x = d i y)
    (a b : A) : c a = c b := by
  let f : Vertex V A → Bool := Sum.elim (fun p ↦ d p.1 p.2) c
  have hm (i x) : f (T.mark i x) = d i x := by
    by_cases h : x ∈ Set.range (T.leaf i)
    · obtain ⟨u, rfl⟩ := h
      rw [T.mark_leaf, leaves]
      rfl
    · simp [mark, h, f]
  refine connect f ?_ _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  rintro ⟨i, e⟩ he
  induction e using Sym2.ind with
  | _ x z =>
    have h : (T.tree i).graph.Adj x z := hs he
    have eq := adj i x z ⟨he, h.ne⟩
    rw [T.ends]
    rintro u (rfl | rfl) v (rfl | rfl) <;> simp only [hm] <;> first | rfl | exact eq | exact eq.symm

end Chvatal.Access.LabelTrees
