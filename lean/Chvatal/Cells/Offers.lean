import Chvatal.Cells.System

/-!
# Matching the second ends after the choices are fixed

A possible activation is indexed by its second position. For each such
index keep the entire family of strands used by the activation. The
matching chooses an index for each active contact with pairwise disjoint
families. The conflict relation and all fixed vertices are independent
of the even set of contacts.
-/

noncomputable section

namespace Chvatal.Cells

open Function Finset SimpleGraph
open scoped Classical

variable {V X S E : Type*} {U : Set V} {s a l : ℕ}

/-- The positions and strand incidences supplied by the activation
argument. The bounds are on positions, before pulling back to contacts. -/
structure Positions (U : Set V) (X S : Type*) (s a l : ℕ) where
  x : X → V
  possible : X → Set U
  many : ∀ u, s ^ 8 ≤ (possible u).ncard
  different : ∀ u, ∀ z ∈ possible u, x u ≠ z.val
  strands : S → Set V
  apart : Pairwise fun i j => Disjoint (strands i) (strands j)
  size : ∀ i, (strands i).ncard ≤ l
  touch : X → U → Set S
  hasX : ∀ u, ∀ z ∈ possible u, ∃ i ∈ touch u z, x u ∈ strands i
  hasZ : ∀ u, ∀ z ∈ possible u, ∃ i ∈ touch u z, z.val ∈ strands i
  count : ∀ u, ∀ z ∈ possible u, (touch u z).ncard ≤ a
  near : V → Set X
  incidence : ∀ v, (near v).ncard ≤ s ^ 120
  reaches : ∀ u, ∀ z ∈ possible u, u ∈ near z.val
  meets : ∀ u, ∀ z ∈ possible u, ∀ i ∈ touch u z, ∃ v ∈ strands i, u ∈ near v

namespace Positions

variable (P : Positions U X S s a l)

def endpoint (u : X) (z : U) : Bool → V
  | false => P.x u
  | true => z.val

def Matched (J : SimpleGraph V) (Q : Set V) (pos : E → X) (T : Set E) : Prop :=
  ∃ (z : T → U) (N : J.Subgraph),
    (∀ v : T, z v ∈ P.possible (pos v)) ∧
    (Pairwise fun v w : T => Disjoint (P.touch (pos v) (z v)) (P.touch (pos w) (z w))) ∧
    Injective (fun p : T × Bool => P.endpoint (pos p.1) (z p.1) p.2) ∧
    N.IsMatching ∧ N.verts = Q ∪ Set.range (fun v : T => (z v).val) ∧
    ∀ v : T, ∃ y ∈ Q, N.Adj (z v).val y

def Compatible (J : SimpleGraph V) (Q : Set V) (pos : E → X) (b : ℕ) : Prop :=
  ∃ conflict : E → E → Prop, (∀ v, conflict v v) ∧ (∀ ⦃v w⦄, conflict v w → conflict w v) ∧
    (∀ v, {w | conflict v w}.ncard ≤ b) ∧
    ∀ T : Set E, Even T.ncard → (T.Pairwise fun v w => ¬ conflict v w) → P.Matched J Q pos T

variable [Finite V] [Finite E] [Finite X] [Finite S]

theorem compatible {Y : Type*} [Finite Y] {H : SimpleGraph Y} {J : SimpleGraph V}
    {C : RetainedCells J H} (A : ContactOffers C X S) (ht : Tough H 2) (he : Even (Nat.card Y))
    (hx : A.x = P.x) (z : X → Bool → U) (hz : ∀ u b, z u b ∈ P.possible u)
    (hz' : ∀ u b, A.z (u,b) = (z u b).val)
    (htouch : ∀ u b, A.touch (u,b) = P.touch u (z u b))
    {r k t : ℕ} (hd : ∀ p, (A.touch p).ncard ≤ a)
    (hr : ∀ i, {u | i ∈ A.affected u}.ncard ≤ r)
    (hk : ∀ i, {u | i ∈ A.labels u}.ncard ≤ k)
    (pos : E → X) (hp : ∀ u, {v | pos v = u}.ncard ≤ t) :
    P.Compatible J C.Q pos ((2 * a * r + 2 * k) * t) := by
  refine ⟨fun v w => A.Conflict (pos v) (pos w), fun _ => A.conflict_refl _,
    fun _ _ h => A.conflict_symm h, A.ncard_conflicts pos hd hr hk hp, ?_⟩
  intro T hT hfree
  obtain ⟨pick, N, hap, hinj, hN, hvert, hadj⟩ := A.matchCompatible ht he pos T hT hfree
  refine ⟨fun v => z (pos v) (pick v), N, fun _ => hz _ _, ?_, ?_, hN, ?_, ?_⟩
  · intro v w h
    rw [← htouch, ← htouch]
    exact hap h
  · have hh (u : X) (b c : Bool) : P.endpoint u (z u b) c = A.endpoint u b c := by
      cases c <;> simp only [endpoint, ContactOffers.endpoint, hx, hz']
    intro i j hij
    apply hinj
    simpa only [hh] using hij
  · simpa only [hz'] using hvert
  · intro v
    obtain ⟨y, hy, hv⟩ := hadj v
    exact ⟨y, Set.mem_iUnion.mpr ⟨_, Or.inl hy⟩, (hz' _ _) ▸ hv⟩

end Positions

namespace Links.Division

variable [Fintype V] [Fintype X] [Finite E] [Finite S] {F J : SimpleGraph V}
    {R Z : Set V} {d f K t : ℕ} {L : Links F R Z d} {B : V → Finset V}
    (A : L.Division s B)

theorem offers (P : Positions U X S s a l) (pos : E → X)
    (ht : ∀ u, {v | pos v = u}.ncard ≤ t)
    (hout : ∀ i, Disjoint (P.strands i) (R ∪ Z))
    (h : A.Accepts J X K) (hle : F ≤ J) (hf : 0 < f)
    (hdeg : ∀ r ∈ R, (F.neighborSet r).ncard ≤ f)
    (hl : ∀ u ∈ U, f ≤ (R ∩ F.neighborSet u).ncard * K)
    (hpos : 0 < 10 * D₀ d * s * K) (hlarge : 10 * D₀ d * K ≤ s) :
    ∃ Q : Set V, Even Q.ncard ∧ Q ⊆ R ∪ Z ∧
      (∀ i, ((Q ∩ ↑(B i)).ncard : ℝ) ≤ 2 * (s : ℝ) ^ (19.98 : ℝ)) ∧
      P.Compatible J Q pos ((2 * a * (l * s ^ 120) + 2 * (10 * D₀ d * s * (K * s ^ 120))) * t) := by
  have hsize (i : A.Label) : {v | A.label v = i}.ncard ≤ 10 * D₀ d * s :=
    (A.fiber i).le.trans (A.size _ i.property).2
  have hn (u : X) : s ^ 6 * (10 * D₀ d * s * K) ≤ (P.possible u).ncard := by
    refine le_trans ?_ (P.many u)
    rw [mul_right_comm _ s K]
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hlarge)).trans_eq (by ring)
  have hc (z : U) : {u | z ∈ P.possible u}.ncard ≤ s ^ 120 :=
    (Set.ncard_le_ncard (fun u hu => P.reaches u z hu)).trans (P.incidence _)
  obtain ⟨assign, z, hadj, _, hz, hi, hfreq, hcell⟩ :=
    prepareMarkLists U R A.label P.possible hf hdeg hl hsize hpos hn hc
  let e (u : X) : Fin (s ^ 6) ↪ R :=
    ⟨fun j => assign (z u j), fun _ _ he => hi u (congrArg A.label he)⟩
  obtain ⟨H, C, sample, htough, heven, hsub, hball, hkeep, hhit⟩ := h e hfreq
  let touch (u : X) (j : Fin (s ^ 6)) := P.touch u (z u j)
  have hr := ContactOffers.strand_incidence_bound P.strands touch P.near P.size P.incidence
    (fun u j => P.meets _ _ (hz u j))
  obtain ⟨O, pick, hx, _, hsave, hd, hr', hk⟩ :=
    ContactOffers.saveOffers (C := C) U R assign A.label z P.x sample P.strands touch
      (fun u => hle (hadj u)) hi hcell hkeep hhit (fun u j => P.different _ _ (hz u j))
      P.apart (fun i => (hout i).mono_right hsub)
      (fun u j => P.hasX _ _ (hz u j)) (fun u j => P.hasZ _ _ (hz u j))
      (fun u j => P.count _ _ (hz u j)) hr
  refine ⟨C.Q, heven, hsub, hball, P.compatible O htough A.even_labels hx
    (fun u b => z u (pick u b)) (fun _ _ => hz _ _) ?_ ?_ hd hr' hk pos ht⟩
  · exact fun u b => (hsave u b).2.1
  · exact fun u b => (hsave u b).2.2.2

end Links.Division

end Chvatal.Cells
