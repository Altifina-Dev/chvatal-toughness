import Chvatal.Access.OneLevel

/-!
# Choosing in decreasing order of levels

First enlarge the conflicts at the current level. The recursive choice at
higher levels then leaves at most one chosen option capable of forbidding
any members of a given current set. The integer recurrence tracks the
effect of enlarging the conflicts on all later levels.
-/

namespace Chvatal.Access.Levels

open scoped Classical

variable {I A : Type*} (D : I → Set A) (lev : I → ℕ) (R : A → A → Prop)

def pool (j : ℕ) : Set A := {x | ∃ b, lev b = j ∧ x ∈ D b}

def affected (j : ℕ) (x : A) : Set I :=
  {b | lev b = j ∧ ∃ u ∈ D b, R x u}

def related (j : ℕ) (x : A) : Set A := {y | y ∈ pool D lev j ∧ R x y}

def enlarge (j : ℕ) (x y : A) : Prop :=
  R x y ∨ ∃ b ∈ affected D lev R j x, ∃ v ∈ D b, R v y

def width (n k : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => k
  | j + 1 => fun i ↦ width n k j i * (1 + width n k j j * n j)

def Compatible (j : ℕ) (f : I → A) : Prop :=
  ∀ b c, j ≤ lev b → j ≤ lev c → b ≠ c → ¬ R (f b) (f c)

variable {D lev R} {n k : ℕ → ℕ} {l j i : ℕ}

lemma enlarge_symm (symm : ∀ u v, R u v → R v u) (D : I → Set A) (lev : I → ℕ)
    (j : ℕ) : ∀ x y, enlarge D lev R j x y → enlarge D lev R j y x := by
  rintro x y (h | ⟨b, ⟨hb, u, hu, he⟩, v, hv, he'⟩)
  · exact .inl (symm _ _ h)
  · exact .inr ⟨b, ⟨hb, v, hv, symm _ _ he'⟩, u, hu, symm _ _ he⟩

variable [Fintype I] [Fintype A]

omit [Fintype I] in
lemma affected_le (disj : Pairwise fun i j ↦ Disjoint (D i) (D j)) (lev : I → ℕ)
    (R : A → A → Prop) (j : ℕ) (x : A) :
    (affected D lev R j x).ncard ≤ (related D lev R j x).ncard := by
  let T := affected D lev R j x
  have he (b : T) : ∃ u ∈ D b, R x u := b.property.2
  choose g hmem hr using he
  have hg : Function.Injective g := by
    intro b c h
    apply Subtype.ext
    by_contra hne
    exact Set.disjoint_left.mp (disj hne) (hmem b) (h.symm ▸ hmem c)
  have hc : (Set.range g).ncard = T.ncard := by
    rw [Set.ncard_range_of_injective hg, Nat.card_coe_set_eq]
  rw [← hc]
  exact Set.ncard_le_ncard (by
    rintro u ⟨b, rfl⟩
    exact ⟨⟨b, b.property.1, hmem b⟩, hr b⟩)

lemma enlarged_bound (disj : Pairwise fun i j ↦ Disjoint (D i) (D j))
    (size : ∀ b, (D b).ncard = n (lev b))
    (hj : ∀ x, (related D lev R j x).ncard ≤ width n k j j)
    (hi : ∀ x, (related D lev R i x).ncard ≤ width n k j i) (x : A) :
    (related D lev (enlarge D lev R j) i x).ncard ≤ width n k (j+1) i := by
  let U (b : I) := {y | ∃ v ∈ D b, y ∈ related D lev R i v}
  have hu (b) (hb : b ∈ affected D lev R j x) :
      (U b).ncard ≤ n j * width n k j i :=
    cover (D b) (related D lev R i) (by rw [size, hb.1]) (fun v _ ↦ hi v)
  have he := cover (affected D lev R j x) U ((affected_le disj lev R j x).trans (hj x)) hu
  have hs : related D lev (enlarge D lev R j) i x ⊆ related D lev R i x ∪
      {y | ∃ b ∈ affected D lev R j x, y ∈ U b} := by
    rintro y ⟨hy, h | ⟨b, hb, v, hv, he⟩⟩
    · exact .inl ⟨hy, h⟩
    · exact .inr ⟨b, hb, v, hv, hy, he⟩
  refine (Set.ncard_le_ncard hs).trans ((Set.ncard_union_le _ _).trans
    ((Nat.add_le_add (hi x) he).trans_eq ?_))
  rw [width]
  ring

def remaining (D : I → Set A) (lev : I → ℕ) (R : A → A → Prop) (j : ℕ)
    (f : I → A) (b : I) : Set A :=
  {u | u ∈ D b ∧ ∀ c, j < lev c → ¬ R (f c) u}

omit [Fintype I] in
lemma excluded (f : I → A) (h : Compatible lev (enlarge D lev R j) (j+1) f)
    (symm : ∀ u v, R u v → R v u)
    (b : I) (hb : lev b = j)
    (cap : ∀ x, (related D lev R j x).ncard ≤ width n k j j) :
    (D b \ remaining D lev R j f b).ncard ≤ width n k j j := by
  let T := {c | j < lev c ∧ ∃ u ∈ D b, R (f c) u}
  have unique (c d : I) (hc : c ∈ T) (hd : d ∈ T) : c = d := by
    by_contra hne
    obtain ⟨u, hu, e⟩ := hc.2
    obtain ⟨v, hv, e'⟩ := hd.2
    exact h c d hc.1 hd.1 hne (.inr ⟨b, ⟨hb, u, hu, e⟩, v, hv, symm _ _ e'⟩)
  have some_high (u) (hu : u ∈ D b \ remaining D lev R j f b) :
      ∃ c ∈ T, R (f c) u := by
    by_contra hn
    exact hu.2 ⟨hu.1, fun c hc e ↦ hn ⟨c, ⟨hc, u, hu.1, e⟩, e⟩⟩
  rcases (D b \ remaining D lev R j f b).eq_empty_or_nonempty with he | ⟨u, hu⟩
  · rw [he, Set.ncard_empty]; exact Nat.zero_le _
  obtain ⟨c, hc, _⟩ := some_high u hu
  refine le_trans (Set.ncard_le_ncard ?_) (cap (f c))
  intro v hv
  obtain ⟨d, hd, he⟩ := some_high v hv
  exact ⟨⟨b, hb, hv.1⟩, unique d c hd hc ▸ he⟩

lemma descend (symm : ∀ u v, R u v → R v u)
    (disj : Pairwise fun i j ↦ Disjoint (D i) (D j))
    (size : ∀ b, (D b).ncard = n (lev b))
    (hn : 0 < n j) (limit : 128 * width n k j j ≤ n j)
    (cap : ∀ x, (related D lev R j x).ncard ≤ width n k j j)
    (f : I → A) (hf : ∀ b, f b ∈ D b)
    (h : Compatible lev (enlarge D lev R j) (j+1) f) :
    ∃ g : I → A, (∀ b, g b ∈ D b) ∧ Compatible lev R j g := by
  let B := {b | lev b = j}
  let E (b : B) := remaining D lev R j f b.val
  have hs (b : B) : E b ⊆ D b := fun _ h ↦ h.1
  have he (b : B) : (D b).ncard = n j := by rw [size, b.property]
  have low (b : B) : n j ≤ 2 * (E b).ncard := by
    have hex : (D b \ E b).ncard ≤ width n k j j := excluded f h symm b b.property cap
    have := Set.ncard_le_ncard_sdiff_add_ncard (D b) (E b)
    rw [he] at this
    omega
  have sep : Pairwise fun b c ↦ Disjoint (E b) (E c) :=
    fun b c hbc ↦ (disj (fun h ↦ hbc (Subtype.ext h))).mono (hs b) (hs c)
  have few (u) : {v | v ∈ OneLevel.pool E ∧ R u v}.ncard ≤ width n k j j := by
    refine le_trans (Set.ncard_le_ncard ?_) (cap u)
    rintro v ⟨⟨b, hb⟩, e⟩
    exact ⟨⟨b, b.property, hs b hb⟩, e⟩
  obtain ⟨q, hq, hp⟩ := OneLevel.choose symm sep hn low
    (fun b ↦ (Set.ncard_le_ncard (hs b)).trans_eq (he b)) few limit
  let g (b) := if hb : lev b = j then q ⟨b, hb⟩ else f b
  refine ⟨g, fun b ↦ ?_, fun b c hb hc hbc ↦ ?_⟩
  · unfold g
    split
    · rename_i h
      exact hs ⟨b, h⟩ (hq ⟨b, h⟩)
    · exact hf b
  · unfold g
    split <;> split
    · exact hp (fun h ↦ hbc (congrArg Subtype.val h))
    · exact fun e ↦ (hq _).2 c (by omega) (symm _ _ e)
    · exact fun e ↦ (hq _).2 b (by omega) e
    · exact fun e ↦ h b c (by omega) (by omega) hbc (.inl e)

theorem choose (symm : ∀ u v, R u v → R v u)
    (disj : Pairwise fun i j ↦ Disjoint (D i) (D j))
    (levels : ∀ b, lev b < l) (size : ∀ b, (D b).ncard = n (lev b))
    (hn : ∀ j < l, 0 < n j) (limit : ∀ j < l, 128 * width n k j j ≤ n j)
    (cap : ∀ i < l, ∀ x, (related D lev R i x).ncard ≤ k i) :
    ∃ f : I → A, (∀ b, f b ∈ D b) ∧ Pairwise fun b c ↦ ¬ R (f b) (f c) := by
  have exists_mem (b) : ∃ u, u ∈ D b :=
    (Set.ncard_pos (Set.toFinite _)).mp (by rw [size]; exact hn _ (levels b))
  choose f₀ hf₀ using exists_mem
  have go (m j : ℕ) (H : A → A → Prop) (he : j + m = l)
      (hs : ∀ u v, H u v → H v u)
      (hc : ∀ i, j ≤ i → i < l → ∀ x, (related D lev H i x).ncard ≤ width n k j i) :
      ∃ f : I → A, (∀ b, f b ∈ D b) ∧ Compatible lev H j f := by
    induction m generalizing j H with
    | zero =>
      exact ⟨f₀, hf₀, fun b _ hb ↦ by have := levels b; omega⟩
    | succ m ih =>
      have hj : j < l := by omega
      obtain ⟨f, hf, h⟩ := ih (j+1) (enlarge D lev H j) (by omega) (enlarge_symm hs D lev j)
        (fun i hi hi' ↦ enlarged_bound disj size (hc j le_rfl hj) (hc i (by omega) hi'))
      exact descend hs disj size (hn _ hj) (limit _ hj) (hc j le_rfl hj) f hf h
  obtain ⟨f, hf, h⟩ := go l 0 R (Nat.zero_add _) symm (fun i _ hi x ↦ cap i hi x)
  exact ⟨f, hf, fun b c ↦ h b c (Nat.zero_le _) (Nat.zero_le _)⟩

end Chvatal.Access.Levels
