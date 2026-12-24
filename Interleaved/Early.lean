import Interleaved.Weighted
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Finset.Union

/-!
# Attainment at the two earliest parameters

Take gap one, so that the parameter is the distance. At distance two we
use the binary unit vectors. At distance three we use two row types with
disjoint alphabets. Each type has a default singleton and L-1 alternatives.
-/

namespace Interleaved.Early
open Finset
open scoped Classical

/-- Concrete witnesses for equality, with a maximum taken over all centers. -/
def Attains {I J A : Type*} [Fintype J] (C : Finset (J → A)) (Y : I → J → A)
    (P : Finset (I → J → A)) (d L : ℕ) : Prop :=
  (∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ (errors x y).card) ∧
  (∃ x ∈ C, ∃ y ∈ C, (errors x y).card = d) ∧
  (∀ z, (C.filter fun x => (errors z x).card + 1 ≤ d).card ≤ L) ∧
  (∃ z, (C.filter fun x => (errors z x).card + 1 ≤ d).card = L) ∧
  (∀ x ∈ P, ∀ i, x i ∈ C) ∧
  (∀ x ∈ P, (columns Y x).card + 1 ≤ d) ∧
  P.card = F (L - 1) d

/-- All candidate families, even at other widths, have at most the witness size. -/
theorem Attains.optimal {I J A : Type*} [Fintype J] {C : Finset (J → A)}
    {Y : I → J → A} {P : Finset (I → J → A)} {d L : ℕ}
    (h : Attains C Y P d L) (hL : 2 ≤ L) {K : Type*} (Z : K → J → A)
    (Q : Finset (K → J → A)) (hc : ∀ x ∈ Q, ∀ i, x i ∈ C)
    (hq : ∀ x ∈ Q, (columns Z x).card + 1 ≤ d) : Q.card ≤ P.card := by
  obtain ⟨hd, _, hl, _, _, _, hp⟩ := h
  rw [hp]
  let D := ofCode C Z Q (Nat.zero_lt_succ 0) hd hl hc hq
  simpa using D.card_bound hL Q (Subset.refl _) ∅ (fun _ _ => empty_subset _)

namespace Two
variable {L : ℕ}

def unitWord (i : Fin L) (j : Fin L) : Bool := decide (i = j)

def code (L : ℕ) := (univ : Finset (Fin L)).image unitWord

def array (i : Fin L) (_ : Bool) := unitWord i

def candidates (L : ℕ) := (univ : Finset (Fin L)).image array

lemma sep {i k : Fin L} (h : i ≠ k) :
    (errors (unitWord i) (unitWord k)).card = 2 := by
  have eq : errors (unitWord i) (unitWord k) = {i, k} := by
    ext j
    by_cases hi : i = j
    · subst j
      simp [errors, unitWord, h.symm]
    by_cases hk : k = j
    · subst j
      simp [errors, unitWord, h]
    simp [errors, unitWord, hi, hk, Ne.symm hi, Ne.symm hk]
  rw [eq]
  simp [h]

lemma inj : Function.Injective (unitWord (L := L)) := by
  intro i k he
  have h := congrFun he i
  simpa [unitWord, eq_comm] using h

lemma valid (i : Fin L) :
    (errors (fun _ => false) (unitWord i)).card = 1 := by
  have h : errors (fun _ => false) (unitWord i) = {i} := by
    ext j
    simp [errors, unitWord, eq_comm]
  rw [h, card_singleton]

theorem attained (L : ℕ) (hL : 2 ≤ L) :
    Attains (code L) (fun _ _ => false) (candidates L) 2 L := by
  have hc : (code L).card = L := by rw [code, card_image_of_injective _ inj]; simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy h
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    obtain ⟨k, _, rfl⟩ := mem_image.mp hy
    exact (sep (i := i) (k := k) (fun e => h (congrArg unitWord e))).ge
  · let i : Fin L := ⟨0, by omega⟩
    let k : Fin L := ⟨1, by omega⟩
    exact ⟨unitWord i, mem_image_of_mem _ (mem_univ _),
      unitWord k, mem_image_of_mem _ (mem_univ _), sep (by simp [i, k])⟩
  · intro z
    exact (card_filter_le _ _).trans_eq hc
  · refine ⟨fun _ => false, ?_⟩
    rw [filter_true_of_mem, hc]
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    rw [valid]
  · intro x hx b
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact mem_image_of_mem _ (mem_univ _)
  · intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    have h : columns (fun _ _ => false) (array i) = errors (fun _ => false) (unitWord i) := by
      ext j
      simp [columns, errors, array]
    rw [h, valid]
  · have hi : Function.Injective (array (L := L)) :=
      fun _ _ h => inj (congrFun h false)
    rw [candidates, card_image_of_injective _ hi, card_univ, Fintype.card_fin, F_two]
    omega

end Two

namespace Three

abbrev Col (c : ℕ) := Bool ⊕ (Bool × Fin c)
abbrev Letter (c : ℕ) := Bool × Option (Option (Fin c))
abbrev Word (c : ℕ) := Col c → Letter c

variable {c : ℕ}

def supp (i : Bool) : Option (Fin c) → Finset (Col c)
  | none => {.inl i}
  | some k => {.inl (!i), .inr (i, k)}

def word (i : Bool) (a : Option (Fin c)) : Word c :=
  fun p => (i, if p ∈ supp i a then some a else none)

def center (i : Bool) : Word c := fun _ => (i, none)

def family (i : Bool) : Finset (Word c) := univ.image (word i)

def code (c : ℕ) : Finset (Word c) := univ.biUnion family

lemma family_mem (i : Bool) (a : Option (Fin c)) : word i a ∈ code c :=
  mem_biUnion.mpr ⟨i, mem_univ _, mem_image_of_mem _ (mem_univ _)⟩

lemma within (i : Bool) {a b : Option (Fin c)} (h : a ≠ b) :
    (errors (word i a) (word i b)).card = 3 := by
  have he : errors (word i a) (word i b) = supp i a ∪ supp i b := by
    ext p
    by_cases ha : p ∈ supp i a <;> by_cases hb : p ∈ supp i b <;>
      simp [errors, word, ha, hb, h.symm]
  rw [he]
  cases a with
  | none =>
    cases b with
    | none => exact False.elim (h rfl)
    | some k => cases i <;> simp [supp, singleton_union]
  | some k =>
    cases b with
    | none => rw [union_comm]; cases i <;> simp [supp, singleton_union]
    | some l =>
      have hkl : l ≠ k := fun e => h (congrArg some e.symm)
      simp [supp, union_insert, hkl.symm]

lemma inj (i : Bool) : Function.Injective (word (c := c) i) := by
  intro a b he
  by_contra h
  have hs := within i h
  rw [he] at hs
  simp [errors] at hs

lemma family_card (i : Bool) : (family (c := c) i).card = c + 1 := by
  rw [family, card_image_of_injective _ (inj i)]
  simp

lemma between {i j : Bool} (hi : i ≠ j) {x y : Word c}
    (hx : x ∈ family i) (hy : y ∈ family j) : errors x y = univ := by
  obtain ⟨a, _, rfl⟩ := mem_image.mp hx
  obtain ⟨b, _, rfl⟩ := mem_image.mp hy
  ext p
  simp [errors, word, hi.symm]

lemma many_cols (hc : 2 ≤ c) : 5 ≤ Fintype.card (Col c) := by
  simp [Col]
  omega

theorem min_dist (hc : 2 ≤ c) {x y : Word c}
    (hx : x ∈ code c) (hy : y ∈ code c) (h : x ≠ y) : 3 ≤ (errors x y).card := by
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp hx
  obtain ⟨j, _, hj⟩ := mem_biUnion.mp hy
  by_cases h' : i = j
  · subst j
    obtain ⟨a, _, rfl⟩ := mem_image.mp hi
    obtain ⟨b, _, rfl⟩ := mem_image.mp hj
    exact (within i (a := a) (b := b) (fun e => h (congrArg (word i) e))).ge
  rw [between h' hi hj, card_univ]
  exact le_trans (by decide : 3 ≤ 5) (many_cols hc)

theorem scalar_upper (hc : 2 ≤ c) (z : Word c) :
    ((code c).filter fun x => (errors z x).card + 1 ≤ 3).card ≤ c + 1 := by
  let B := (code c).filter fun x => (errors z x).card + 1 ≤ 3
  change B.card ≤ _
  by_cases h : B.Nonempty
  · obtain ⟨x, hx⟩ := h
    obtain ⟨xC, hx⟩ := mem_filter.mp hx
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp xC
    rw [← family_card (c := c) i]
    apply card_le_card
    intro y hy
    obtain ⟨yC, hy⟩ := mem_filter.mp hy
    obtain ⟨j, _, hj⟩ := mem_biUnion.mp yC
    by_cases hij : i = j
    · exact hij.symm ▸ hj
    have cover : errors x y ⊆ errors z x ∪ errors z y := by
      intro p hp
      simp only [errors, mem_filter, mem_union, mem_univ, true_and] at hp ⊢
      by_cases h' : x p = z p
      · exact Or.inr (fun e => hp (e.trans h'.symm))
      exact Or.inl h'
    have hle := (card_le_card cover).trans (card_union_le _ _)
    rw [between hij hi hj, card_univ] at hle
    have := many_cols hc
    omega
  rw [not_nonempty_iff_eq_empty.mp h, card_empty]
  exact Nat.zero_le _

lemma center_err (i : Bool) (a : Option (Fin c)) :
    errors (center i) (word i a) = supp i a := by
  ext p
  by_cases h : p ∈ supp i a <;> simp [errors, word, center, h]

theorem scalar_attained (hc : 2 ≤ c) (i : Bool) :
    ((code c).filter fun x => (errors (center i) x).card + 1 ≤ 3).card = c + 1 := by
  apply le_antisymm (scalar_upper hc _)
  rw [← family_card (c := c) i]
  apply card_le_card
  intro x hx
  obtain ⟨a, _, rfl⟩ := mem_image.mp hx
  refine mem_filter.mpr ⟨family_mem _ _, ?_⟩
  rw [center_err]
  cases a <;> simp [supp]

/-- Either both rows use their default, or exactly one uses an alternative. -/
def choice (i : Bool) : Option (Bool × Fin c) → Option (Fin c)
  | none => none
  | some (j, k) => if i = j then some k else none

def array (p : Option (Bool × Fin c)) (i : Bool) : Word c := word i (choice i p)

def candidates (c : ℕ) : Finset (Bool → Word c) := univ.image array

lemma array_inj : Function.Injective (array (c := c)) := by
  intro p q he
  have val (i : Bool) : choice i p = choice i q := inj i (congrFun he i)
  cases p with
  | none =>
    cases q with
    | none => rfl
    | some q => simpa [choice] using val q.1
  | some p =>
    have h := val p.1
    cases q with
    | none => simp [choice] at h
    | some q =>
      by_cases hi : p.1 = q.1
      · have hk : p.2 = q.2 := by simpa [choice, hi] using h
        exact congrArg some (Prod.ext hi hk)
      simp [choice, hi] at h

lemma array_err (p : Option (Bool × Fin c)) :
    (columns center (array p)).card = 2 := by
  have eq : columns center (array p) = supp false (choice false p) ∪ supp true (choice true p) := by
    rw [← center_err, ← center_err]
    ext j
    simp [columns, errors, array, Bool.exists_bool]
  rw [eq]
  cases p with
  | none => simp [choice, supp]
  | some p =>
    obtain ⟨i, k⟩ := p
    cases i <;> simp [choice, supp]

theorem attained (L : ℕ) (hL : 3 ≤ L) :
    Attains (code (L - 1)) center (candidates (L - 1)) 3 L := by
  let c := L - 1
  have hc : 2 ≤ c := by omega
  have e : c + 1 = L := by omega
  refine ⟨fun _ hx _ hy => min_dist hc hx hy, ?_, fun z => (scalar_upper hc z).trans_eq e,
    ⟨center false, (scalar_attained hc false).trans e⟩, ?_, ?_, ?_⟩
  · let k : Fin c := ⟨0, by omega⟩
    exact ⟨word false none, family_mem _ _, word false (some k), family_mem _ _,
      within false (by simp)⟩
  · intro x hx i
    obtain ⟨p, _, rfl⟩ := mem_image.mp hx
    exact family_mem _ _
  · intro x hx
    obtain ⟨p, _, rfl⟩ := mem_image.mp hx
    rw [array_err]
  · rw [candidates, card_image_of_injective _ array_inj, card_univ, F_three]
    simp [Nat.add_comm]

end Three

end Interleaved.Early
