import Chvatal.Sequence.Acyclic
import Chvatal.Sequence.Prescription
import Chvatal.LocalHall.Restriction

/-! # Pulling the local completion back to the host -/

namespace Chvatal.Sequence

open SimpleGraph Strands
open scoped Classical

variable {V W : Type*} {G H : SimpleGraph V} {e : W ↪ V} {K : SimpleGraph W}

lemma compression (H : SimpleGraph V) (e : W ↪ V) :
    Compress H ((matching H e).map e) (Set.range e) := by
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ h hn
  exact map_adj_apply.mpr ⟨h,fun he ↦ hn (congrArg e he)⟩

lemma within_map (K : SimpleGraph W) (e : W ↪ V) : Within (K.map e) (Set.range e) := by
  intro x y he
  obtain ⟨a,b,_,rfl,rfl⟩ := (map_adj _ _ _ _).mp he
  exact ⟨a,rfl⟩

def fresh (H : SimpleGraph V) (e : W ↪ V) (K : SimpleGraph W) :=
  K \ matching H e

def result (H : SimpleGraph V) (e : W ↪ V) (K : SimpleGraph W) :=
  H ⊔ (fresh H e K).map e

lemma fresh_sub (h : K ≤ G.comap e ⊔ matching H e) : (fresh H e K).map e ≤ G := by
  intro x y he
  obtain ⟨a,b,h',rfl,rfl⟩ := (map_adj _ _ _ _).mp he
  exact (h h'.1).resolve_right h'.2

lemma new_edges {x y : V} (he : ((fresh H e K).map e).Adj x y) :
    ¬ ((matching H e).map e).Adj x y := by
  obtain ⟨a,b,h',rfl,rfl⟩ := (map_adj _ _ _ _).mp he
  exact fun h ↦ h'.2 (map_adj_apply.mp h)

lemma result_acyclic [Finite V] (ha : H.IsAcyclic) (hk : K.IsAcyclic)
    (hp : matching H e ≤ K) : (result H e K).IsAcyclic := by
  apply (compression H e).restore ha (within_map _ _) (fun _ _ h ↦ new_edges h)
  apply (LocalHall.map_acyclic e hk).anti
  intro x y h
  rcases h with h|h
  · obtain ⟨a,b,he,rfl,rfl⟩ := (map_adj _ _ _ _).mp h
    exact map_adj_apply.mpr (hp he)
  · obtain ⟨a,b,he,rfl,rfl⟩ := (map_adj _ _ _ _).mp h
    exact map_adj_apply.mpr he.1

lemma result_elsewhere {x : V} (hx : x ∉ Set.range e) :
    (result H e K).neighborSet x = H.neighborSet x := by
  ext y
  exact ⟨fun h ↦ h.elim id (fun e ↦ (hx (within_map _ _ e)).elim),fun h ↦ Or.inl h⟩

lemma result_degree [Finite V] [Finite W] (x : W) :
    ((result H e K).neighborSet (e x)).ncard =
      (H.neighborSet (e x)).ncard + ((fresh H e K).neighborSet x).ncard := by
  unfold result
  rw [neighborSet_sup,Set.ncard_union_eq,neighborSet_map,Set.ncard_image_of_injective _ e.injective]
  apply Set.disjoint_left.mpr
  intro y he hf
  exact new_edges hf (compression H e (e x) ⟨_,rfl⟩ y (within_map _ _ (Adj.symm hf))
    (Adj.reachable he) (Adj.ne he))

end Chvatal.Sequence
