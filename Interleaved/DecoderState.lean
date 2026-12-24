import Interleaved.DecoderRows

/-!
# Semantics of a partial decoding

`R` indexes the unassigned rows. The array `p` stores choices outside `R`.
The erasure set `T` is carried explicitly so the invariant also handles
initial erasures. Every terminal case checks the union of column errors.
-/

namespace Interleaved.Decoder
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000

/-- The output and the two kinds of oracle calls are accounted for separately. -/
structure Result (α : Type*) where
  out : Finset α
  fullCalls : ℕ
  boundedCalls : ℕ

variable {I J A : Type*} [Fintype J] {C : Finset (J → A)} {d g L : ℕ}
  {O : Oracle J A} {T : Finset J} {Y X p : I → J → A} {R : Finset I}

def Fits (C : Finset (J → A)) (Y : I → J → A) (d g : ℕ)
    (R : Finset I) (p : I → J → A) (T : Finset J) (X : I → J → A) : Prop :=
  (∀ i ∈ R, X i ∈ C) ∧ (∀ i ∉ R, X i = p i) ∧ (T ∪ columns Y X).card + g ≤ d

lemma row_subset (Y X : I → J → A) (i : I) : errors (Y i) (X i) ⊆ columns Y X :=
  fun _ hj => mem_filter.mpr ⟨mem_univ _,i,(mem_filter.mp hj).2⟩

lemma Fits.row (h : Fits C Y d g R p T X) (i : I) :
    (T ∪ errors (Y i) (X i)).card + g ≤ d :=
  (Nat.add_le_add_right (card_le_card (union_subset_union (Subset.refl T)
    (row_subset Y X i))) g).trans h.2.2

variable [LinearOrder I]

lemma split_iff (S : Spec O C d g L) {i : I} (hi : i ∈ R) :
    Fits C Y d g R p T X ↔ ∃ b ∈ branches O d g T (Y i),
      Fits C Y d g (R.erase i) (Function.update p i b) (T ∪ errors (Y i) b) X := by
  constructor
  · intro h
    refine ⟨X i,(branches_iff S).mpr ⟨h.1 i hi,h.row i⟩,
      fun j hj => h.1 j (mem_of_mem_erase hj),?_,?_⟩
    · intro j hj
      by_cases he : j = i
      · simp [he]
      · rw [Function.update_of_ne he]
        exact h.2.1 j (fun h' => hj (mem_erase.mpr ⟨he,h'⟩))
    · rw [union_assoc, union_eq_right.mpr (row_subset Y X i)]
      exact h.2.2
  · rintro ⟨b,hb,h⟩
    refine ⟨?_,?_,?_⟩
    · intro j hj
      by_cases he : j = i
      · subst j
        rw [h.2.1 i (notMem_erase _ _), Function.update_self]
        exact ((branches_iff S).mp hb).1
      · exact h.1 j (mem_erase.mpr ⟨he,hj⟩)
    · intro j hj
      have he : j ≠ i := by rintro rfl; exact hj hi
      rw [h.2.1 j (fun h' => hj (mem_of_mem_erase h')), Function.update_of_ne he]
    · exact (Nat.add_le_add_right
        (card_le_card (union_subset_union subset_union_left (Subset.refl _))) g).trans h.2.2

def failures (O : Oracle J A) (Y : I → J → A) (d g : ℕ) (R : Finset I) (T : Finset J) :=
  R.filter fun i => probe O d g T (Y i) = ∅

variable [Fintype I]

/-- Each factor of the product has size at most one by `probe_unique`. -/
def leaf (O : Oracle J A) (Y : I → J → A) (d g : ℕ)
    (R : Finset I) (p : I → J → A) (T : Finset J) : Result (I → J → A) :=
  ⟨(Fintype.piFinset (fun i => if i ∈ R then probe O d g T (Y i) else {p i})).filter
    (fun X => (T ∪ columns Y X).card + g ≤ d), 0, R.card⟩

theorem leaf_iff (S : Spec O C d g L) (ht : T.card + g ≤ d)
    (he : ¬(T.card + 2*g ≤ d ∧ (failures O Y d g R T).Nonempty)) :
    X ∈ (leaf O Y d g R p T).out ↔ Fits C Y d g R p T X := by
  simp only [leaf,mem_filter,Fintype.mem_piFinset]
  constructor
  · rintro ⟨h,hb⟩
    refine ⟨?_,?_,hb⟩
    · intro i hi
      have hx := h i
      rw [ite_eq_left hi] at hx
      exact (probe_feasible S ht hx).1
    · intro i hi
      have hx := h i
      rw [ite_eq_right hi,mem_singleton] at hx
      exact hx
  · intro h
    refine ⟨?_,h.2.2⟩
    intro i
    by_cases hi : i ∈ R
    · rw [ite_eq_left hi]
      by_cases hlarge : T.card + 2*g ≤ d
      · have hne : probe O d g T (Y i) ≠ ∅ :=
          fun h' => he ⟨hlarge,i,mem_filter.mpr ⟨hi,h'⟩⟩
        obtain ⟨b,hb⟩ := nonempty_iff_ne_empty.mpr hne
        rwa [← forced S ht hb (h.1 i hi) (h.row i)]
      · apply (probe_iff S ht).mpr
        have hrow := h.row i
        exact ⟨h.1 i hi,by unfold radius; omega⟩
    · rw [ite_eq_right hi,mem_singleton]
      exact h.2.1 i hi

end
end Interleaved.Decoder
