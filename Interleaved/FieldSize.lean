import Interleaved.Projection
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Submodule.Basic

/-!
# Equality of maxima under the field-size condition

At every positive interleaving width, a constant array of rows at a
maximizing scalar center attains the upper bound of Proposition 11.
-/

namespace Interleaved.Projection
open Finset
open scoped Classical
noncomputable section

variable {K I J : Type*} [Field K] [Fintype I] {C : Submodule K (J → K)}

/-- The projection used in Proposition 11 is a linear combination of rows. -/
lemma mix_mem (a : I → K) (X : I → J → K) (hX : ∀ i, X i ∈ C) : mix a X ∈ C := by
  have eq : mix a X = ∑ i, a i • X i := by
    funext j
    simp [mix, Finset.sum_apply]
  rw [eq]
  exact C.sum_mem fun i _ => C.smul_mem (a i) (hX i)

variable [Fintype K] [Fintype J] [Nonempty I] {d w L : ℕ} {z : J → K}

/-- Proposition 11 with a submodule and the exact scalar maximum. -/
theorem field_size_exact (hw : w < d)
    (hDist : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ (errors x y).card)
    (hL : ∀ u, (univ.filter fun x => x ∈ C ∧ (errors u x).card ≤ w).card ≤ L)
    (hz : (univ.filter fun x => x ∈ C ∧ (errors z x).card ≤ w).card = L)
    (hlarge : (L+1)*w < 2 * Fintype.card K * (d-w)) :
    (∀ Y : I → J → K,
      (univ.filter fun X => (∀ i, X i ∈ C) ∧ (columns Y X).card ≤ w).card ≤ L) ∧
    ∃ Y : I → J → K,
      (univ.filter fun X => (∀ i, X i ∈ C) ∧ (columns Y X).card ≤ w).card = L := by
  let D := univ.filter fun x => x ∈ C
  have memD (x : J → K) : x ∈ D ↔ x ∈ C := by simp [D]
  have upper (Y : I → J → K) :
      (univ.filter fun X => (∀ i, X i ∈ C) ∧ (columns Y X).card ≤ w).card ≤ L := by
    apply field_size (C := D) (Y := Y) hw _ _ _ _ _ hlarge
    · simpa only [memD] using hDist
    · simpa only [D,filter_filter] using hL
    · exact fun X hX i => (memD _).mpr ((mem_filter.mp hX).2.1 i)
    · exact fun X hX => (mem_filter.mp hX).2.2
    · exact fun a X hX => (memD _).mpr (mix_mem a X fun i => (memD _).mp (hX i))
  let copy (x : J → K) : I → J → K := fun _ => x
  have hinj : Function.Injective copy := by
    obtain ⟨i⟩ := ‹Nonempty I›
    exact fun _ _ he => congrFun he i
  refine ⟨upper,copy z,le_antisymm (upper _) ?_⟩
  rw [←hz,←card_image_of_injective _ hinj]
  apply card_le_card
  intro X hX
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hX
  obtain ⟨_,hc,hc'⟩ := mem_filter.mp hx
  have eq : columns (copy z) (copy x) = errors z x := by
    ext j
    simp [col_iff,copy,errors]
  exact mem_filter.mpr ⟨mem_univ _,fun _ => hc,eq.symm ▸ hc'⟩

end
end Interleaved.Projection
