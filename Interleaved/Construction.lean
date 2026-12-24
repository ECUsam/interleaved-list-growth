import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Finset.Union
import Mathlib.Tactic.Ring

/-!
# A code attaining the lower bound at t = 4

Rows are indexed by i : Fin r. The two common positions of each i
and its m private positions form the column type. In row type i,
use any pair j other than i, or the pair i plus one private position.
The first component of each symbol keeps row types disjoint.
-/

open Finset
namespace Interleaved.Four
variable {r m : ℕ}

abbrev Col (r m : ℕ) := (Fin r × Bool) ⊕ (Fin r × Fin m)
abbrev Choice (r m : ℕ) := Fin r ⊕ Fin m
abbrev Letter (r m : ℕ) := Fin r × Option (Choice r m)
abbrev Word (r m : ℕ) := Col r m → Letter r m

def pair (i : Fin r) : Finset (Col r m) :=
  {Sum.inl (i, false), Sum.inl (i, true)}

def supp (i : Fin r) : Choice r m → Finset (Col r m)
  | .inl j => pair j
  | .inr k => insert (.inr (i, k)) (pair i)

def word (i : Fin r) (a : Choice r m) : Word r m :=
  fun p => (i, if p ∈ supp i a then some a else none)

def choices (i : Fin r) : Finset (Choice r m) := univ.erase (.inl i)

def family (i : Fin r) : Finset (Word r m) :=
  (choices i).image (word i)

def code (r m : ℕ) : Finset (Word r m) :=
  univ.biUnion (fun i => family i)

def err (x y : Word r m) : Finset (Col r m) :=
  univ.filter fun p => x p ≠ y p

def ball (y : Word r m) : Finset (Word r m) :=
  (code r m).filter fun x => (err x y).card ≤ 3

def center (i : Fin r) : Word r m := fun _ => (i, none)

lemma word_err (i : Fin r) {a b : Choice r m} (h : a ≠ b) :
    err (word i a) (word i b) = supp i a ∪ supp i b := by
  ext p
  by_cases ha : p ∈ supp i a <;> by_cases hb : p ∈ supp i b <;>
    simp [err, word, ha, hb, h]

lemma card_pair_union {i j : Fin r} (h : i ≠ j) :
    ((pair i : Finset (Col r m)) ∪ pair j).card = 4 := by
  simp [pair, insert_union, singleton_union, h.symm, h]

lemma card_triple_union (i : Fin r) {a b : Fin m} (h : a ≠ b) :
    (supp i (Sum.inr a) ∪ supp i (Sum.inr b)).card = 4 := by
  simp [supp, union_insert, pair, h.symm]

lemma word_sep (i : Fin r) {a b : Choice r m} (ha : a ∈ choices i)
    (hb : b ∈ choices i) (h : a ≠ b) :
    4 ≤ (err (word i a) (word i b)).card := by
  rw [word_err i h]
  cases a with
  | inl j =>
    cases b with
    | inl k =>
      exact (card_pair_union (m := m) (show j ≠ k by simpa using h)).ge
    | inr k =>
      have hji : j ≠ i := by simpa [choices] using ha
      rw [← card_pair_union (m := m) hji]
      exact card_le_card (union_subset_union (Subset.refl _) (subset_insert _ _))
  | inr j =>
    cases b with
    | inl k =>
      have hki : k ≠ i := by simpa [choices] using hb
      rw [union_comm, ← card_pair_union (m := m) hki]
      exact card_le_card (union_subset_union (Subset.refl _) (subset_insert _ _))
    | inr k =>
      exact (card_triple_union i (show j ≠ k by simpa using h)).ge

lemma family_card (i : Fin r) :
    (family i : Finset (Word r m)).card = r + m - 1 := by
  have hinj : Set.InjOn (word i : Choice r m → Word r m) (choices (m := m) i : Finset (Choice r m)) := by
    intro a ha b hb heq
    by_contra hab
    have hs := word_sep i ha hb hab
    rw [heq] at hs
    simp [err] at hs
  rw [family, card_image_iff.mpr hinj, choices, card_erase_of_mem (mem_univ _)]
  simp [Choice]

lemma family_mem {i : Fin r} {a : Choice r m} (ha : a ∈ choices i) :
    word i a ∈ code r m := by
  exact mem_biUnion.mpr ⟨i, mem_univ _, mem_image.mpr ⟨a, ha, rfl⟩⟩

lemma many_cols (hr : 2 ≤ r) (hm : 2 ≤ m) : 7 ≤ Fintype.card (Col r m) := by
  have h : 2 * 2 ≤ r * m := Nat.mul_le_mul hr hm
  simp [Col]
  omega

lemma between_types {i j : Fin r} (hi : i ≠ j) {x y : Word r m}
    (hx : x ∈ family i) (hy : y ∈ family j) : err x y = univ := by
  obtain ⟨a, _, rfl⟩ := mem_image.mp hx
  obtain ⟨b, _, rfl⟩ := mem_image.mp hy
  ext p
  simp [err, word, hi]

/-- Pairs and private triples give distance at least four even within a type. -/
theorem min_dist (hr : 2 ≤ r) (hm : 2 ≤ m) {x y : Word r m}
    (hx : x ∈ code r m) (hy : y ∈ code r m) (h : x ≠ y) : 4 ≤ (err x y).card := by
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp hx
  obtain ⟨j, _, hj⟩ := mem_biUnion.mp hy
  by_cases h' : i = j
  · subst j
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hi
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hj
    exact word_sep i ha hb (fun e => h (congrArg (word i) e))
  rw [between_types h' hi hj, card_univ]
  exact le_trans (by decide : 4 ≤ 7) (many_cols hr hm)

theorem dist_attained (hr : 2 ≤ r) (hm : 2 ≤ m) :
    ∃ x ∈ code r m, ∃ y ∈ code r m, (err x y).card = 4 := by
  let i : Fin r := ⟨0, by omega⟩
  let a : Fin m := ⟨0, by omega⟩
  let b : Fin m := ⟨1, by omega⟩
  have h : a ≠ b := by simp [a, b]
  refine ⟨word i (.inr a), family_mem (by simp [choices]),
          word i (.inr b), family_mem (by simp [choices]), ?_⟩
  rw [word_err i (by simpa using h), card_triple_union i h]

/-- Every scalar ball meets at most one row type. -/
theorem scalar_upper (hr : 2 ≤ r) (hm : 2 ≤ m) (z : Word r m) :
    (ball z).card ≤ r + m - 1 := by
  by_cases h : (ball z).Nonempty
  · obtain ⟨x, hx⟩ := h
    obtain ⟨xC, hx⟩ := mem_filter.mp hx
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp xC
    rw [← family_card (m := m) i]
    apply card_le_card
    intro y hy
    obtain ⟨yC, hy⟩ := mem_filter.mp hy
    obtain ⟨j, _, hj⟩ := mem_biUnion.mp yC
    by_cases hij : i = j
    · exact hij.symm ▸ hj
    have cover : err x y ⊆ err x z ∪ err y z := by
      intro p hp
      simp only [err, mem_filter, mem_union, mem_univ, true_and] at hp ⊢
      by_cases h' : x p = z p
      · exact Or.inr (fun e => hp (h'.trans e.symm))
      exact Or.inl h'
    have hle := (card_le_card cover).trans (card_union_le _ _)
    rw [between_types hij hi hj, card_univ] at hle
    have := many_cols hr hm
    omega
  rw [not_nonempty_iff_eq_empty.mp h, card_empty]
  exact Nat.zero_le _

theorem scalar_attained (hr : 2 ≤ r) (hm : 2 ≤ m) (i : Fin r) :
    (ball (center i : Word r m)).card = r + m - 1 := by
  apply le_antisymm (scalar_upper hr hm _)
  rw [← family_card (m := m) i]
  apply card_le_card
  intro x hx
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
  refine mem_filter.mpr ⟨family_mem ha, ?_⟩
  have he : err (word i a) (center i) = supp i a := by
    ext p
    by_cases h : p ∈ supp i a <;> simp [err, word, center, h]
  rw [he]
  cases a <;> simp [supp, pair]

/-- Choose the triple in row j, and the same pair in every other row. -/
def array (p : Fin r × Fin m) (i : Fin r) : Word r m :=
  word i (if i = p.1 then .inr p.2 else .inl p.1)

def candidates (r m : ℕ) : Finset (Fin r → Word r m) :=
  univ.image array

lemma array_mem (p : Fin r × Fin m) (i : Fin r) : array p i ∈ code r m := by
  apply family_mem
  by_cases h : i = p.1
  · simp [choices, h]
  simp [choices, h, Ne.symm h]

lemma array_err (p : Fin r × Fin m) :
    (univ.filter fun j => ∃ i, array p i j ≠ center i j) =
      supp p.1 (Sum.inr p.2) := by
  ext j
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨i, h⟩
    by_cases hi : i = p.1
    · simpa [array, word, center, hi] using h
    have hj : j ∈ (pair p.1 : Finset (Col r m)) := by
      simpa [array, word, center, hi, supp] using h
    exact mem_insert_of_mem hj
  · intro h
    exact ⟨p.1, by simp [array, word, center, h]⟩

lemma array_inj : Function.Injective (array (r := r) (m := m)) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ he
  have h := congrArg (fun f => f i (Sum.inr (i, a))) he
  by_cases hij : i = j
  · subst j
    by_cases hab : a = b
    · simp [hab]
    simp [array, word, supp, pair, hab] at h
  simp [array, word, supp, pair, hij] at h

theorem candidates_card : (candidates r m).card = r * m := by
  rw [candidates, card_image_of_injective _ array_inj, card_univ]
  simp

theorem candidates_valid {x : Fin r → Word r m} (hx : x ∈ candidates r m) :
    (∀ i, x i ∈ code r m) ∧ (univ.filter fun j => ∃ i, x i j ≠ center i j).card = 3 := by
  obtain ⟨p, _, rfl⟩ := mem_image.mp hx
  exact ⟨array_mem p, by rw [array_err]; simp [supp, pair]⟩

/-- All bad columns relative to the designated received array. -/
def columns (x : Fin r → Word r m) : Finset (Col r m) :=
  univ.filter fun j => ∃ i, x i j ≠ center i j

private lemma row_choice (hr : 2 ≤ r) (hm : 2 ≤ m) {x : Fin r → Word r m}
    (hx : ∀ i, x i ∈ code r m) (hw : (columns x).card ≤ 3) (i : Fin r) :
    ∃ a ∈ choices i, x i = word i a ∧ supp i a ⊆ columns x := by
  obtain ⟨j, _, hj⟩ := mem_biUnion.mp (hx i)
  obtain ⟨a, ha, he⟩ := mem_image.mp hj
  have hji : j = i := by
    by_contra hne
    have hs : (univ : Finset (Col r m)) ⊆ columns x := by
      intro p _
      exact mem_filter.mpr ⟨mem_univ _, i, by rw [← he]; simp [word, center, hne]⟩
    have h := card_le_card hs
    rw [card_univ] at h
    have := many_cols hr hm
    omega
  subst j
  refine ⟨a, ha, he.symm, ?_⟩
  intro p hp
  exact mem_filter.mpr ⟨mem_univ _, i, by rw [← he]; simp [word, center, hp]⟩

/-- At the chosen center, every radius-three candidate occurs in the construction.
Two distinct common pairs would already cost four columns. The only row
that cannot use the unique common pair by itself must use its private triple. -/
theorem candidates_iff (hr : 2 ≤ r) (hm : 2 ≤ m) (x : Fin r → Word r m) :
    x ∈ candidates r m ↔ (∀ i, x i ∈ code r m) ∧ (columns x).card ≤ 3 := by
  constructor
  · intro hx
    exact ⟨(candidates_valid hx).1, (candidates_valid hx).2.le⟩
  rintro ⟨hx, hw⟩
  have row := row_choice hr hm hx hw
  have hp : ∃ j, pair j ⊆ columns x := by
    let i : Fin r := ⟨0, by omega⟩
    obtain ⟨a, _, _, ha⟩ := row i
    cases a with
    | inl j => exact ⟨j, ha⟩
    | inr k => exact ⟨i, Subset.trans (subset_insert _ _) ha⟩
  obtain ⟨j, hj⟩ := hp
  have unique (i : Fin r) (hi : pair i ⊆ columns x) : i = j := by
    by_contra h
    have hle := card_le_card (union_subset hi hj)
    rw [card_pair_union h] at hle
    omega
  have triple : ∃ k : Fin m, x j = word j (Sum.inr k) := by
    obtain ⟨a, ha, he, hs⟩ := row j
    cases a with
    | inl i =>
      have h := unique i hs
      simp [choices, h] at ha
    | inr k => exact ⟨k, he⟩
  obtain ⟨k, hk⟩ := triple
  refine mem_image.mpr ⟨(j, k), mem_univ _, ?_⟩
  funext i
  by_cases hij : i = j
  · subst i
    simpa [array] using hk.symm
  obtain ⟨a, _, he, hs⟩ := row i
  cases a with
  | inl l =>
    have h := unique l hs
    simpa [array, hij, h] using he.symm
  | inr l =>
    exact False.elim (hij (unique i (Subset.trans (subset_insert _ _) hs)))

/-- Balanced choice of the number of types and private positions per type. -/
lemma balanced (L : ℕ) :
    ((L+1)/2) * ((L+2)/2) = (L+1)^2/4 := by
  let k := (L+1)/2
  have h : L+1 = 2*k ∨ L+1 = 2*k+1 := by omega
  rcases h with h | h
  · have hm : (L+2)/2 = k := by omega
    rw [hm]
    have hs : (L+1)^2 = 4 * (k*k) := by rw [h]; ring
    rw [hs, Nat.mul_div_cancel_left _ (by decide : 0 < 4)]
  · have hm : (L+2)/2 = k+1 := by omega
    rw [hm]
    have hs : (L+1)^2 = 4 * (k*(k+1)) + 1 := by rw [h]; ring
    rw [hs]
    change k*(k+1) = _
    omega

/-- Theorem 4, lower bound. For every L ≥ 3, the displayed finite code
has minimum distance exactly four and maximum scalar list size exactly L
at radius three. The explicit interleaved list has the claimed size, with
every candidate at column distance exactly three from the same center. -/
theorem lower_bound (L : ℕ) (hL : 3 ≤ L) :
    let r := (L + 1) / 2
    let m := (L + 2) / 2
    let C := code r m
    let P := candidates r m
    let Y : Fin r → Word r m := center
    (∀ x ∈ C, ∀ y ∈ C, x ≠ y → 4 ≤ (univ.filter fun j => x j ≠ y j).card) ∧
    (∃ x ∈ C, ∃ y ∈ C, (univ.filter fun j => x j ≠ y j).card = 4) ∧
    (∀ z : Word r m, (C.filter fun x => (univ.filter fun j => x j ≠ z j).card ≤ 3).card ≤ L) ∧
    (∃ z : Word r m, (C.filter fun x => (univ.filter fun j => x j ≠ z j).card ≤ 3).card = L) ∧
    (∀ x ∈ P, (∀ i, x i ∈ C) ∧ (univ.filter fun j => ∃ i, x i j ≠ Y i j).card = 3) ∧
    P.card = (L + 1)^2 / 4 := by
  let r := (L + 1) / 2
  let m := (L + 2) / 2
  have hr : 2 ≤ r := by omega
  have hm : 2 ≤ m := by omega
  have e : r + m - 1 = L := by omega
  exact ⟨fun _ hx _ hy => min_dist hr hm hx hy, dist_attained hr hm,
    fun z => (scalar_upper hr hm z).trans_eq e,
    ⟨center ⟨0, by omega⟩, (scalar_attained hr hm _).trans e⟩,
    fun _ hx => candidates_valid hx, candidates_card.trans (balanced L)⟩

end Interleaved.Four
