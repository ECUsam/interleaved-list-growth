import Interleaved.Weighted
import Interleaved.Upper

/-!
# Strictness at four

Select a block of maximum support size over all active rows. If every
block in its row has parameter at most two, each block has at most L
members, and the selected one has at most two by the degree lemma.
Only support *sizes* are maximized, so the row type need not be finite.
-/

namespace Interleaved.Model

open Finset
open scoped Classical

variable {α ι β γ : Type*} {d g L : ℕ} (D : Model α ι β γ d g L)

private def activeRow (i : ι) : Prop :=
  ∃ u ∈ D.P, ∃ v ∈ D.P, D.row i u ≠ D.row i v

private theorem max_support (hp : 1 < D.P.card) :
    ∃ i x, D.activeRow i ∧ x ∈ D.P ∧
      ∀ j, D.activeRow j → ∀ y ∈ D.P, (D.E j y).card ≤ (D.E i x).card := by
  let sizes := (range (d+1)).filter fun n =>
    ∃ i x, D.activeRow i ∧ x ∈ D.P ∧ n = (D.E i x).card
  have mem : ∀ i, D.activeRow i → ∀ x ∈ D.P, (D.E i x).card ∈ sizes := by
    intro i hi x hx
    have bound : (D.E i x).card ≤ (D.err x).card := card_le_card (D.part i x)
    have := D.budget x hx
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), i, x, hi, hx, rfl⟩
  obtain ⟨u, hu, v, hv, ne⟩ := one_lt_card.mp hp
  obtain ⟨k, hk⟩ := D.separate u hu v hv ne
  have hn : sizes.Nonempty := ⟨_, mem k ⟨u, hu, v, hv, hk⟩ u hu⟩
  obtain ⟨n, hmem, hm⟩ := sizes.exists_max_image id hn
  obtain ⟨i, x, hi, hx, rfl⟩ := (mem_filter.mp hmem).2
  exact ⟨i, x, hi, hx, fun j hj y hy => hm _ (mem j hj y hy)⟩

private theorem tiny_block (i : ι) (x : α)
    (large : ∀ z ∈ D.P, d < (D.E i z).card + 3*g)
    (hm : ∀ j, D.activeRow j → ∀ y ∈ D.P, (D.E j y).card ≤ (D.E i x).card)
    (ht : d < 5*g) : (D.block i x).card ≤ 2 := by
  by_cases small : (D.block i x).card ≤ 1
  · omega
  obtain ⟨u, hu, v, hv, ne⟩ := one_lt_card.mp (Nat.lt_of_not_ge small)
  have hup := (mem_filter.mp hu).1
  have hvp := (mem_filter.mp hv).1
  obtain ⟨j, hj⟩ := D.separate u hup v hvp ne
  have inj := D.split_inj hu hv hj large
  have low := D.low_degree (i := i) (j := j) (x := x) (S := D.block i x)
    (filter_subset _ _) (fun _ ha _ hb he => inj ha hb (Prod.mk.inj he).2)
    (fun y hy => hm j ⟨u, hup, v, hvp, hj⟩ y (mem_filter.mp hy).1) ht
  have eq : ((D.block i x).filter fun y => D.row i y = D.row i x) = D.block i x :=
    filter_eq_self.mpr fun _ hy => (mem_filter.mp hy).2
  rw [eq] at low
  exact low

/-- The `L²` value of the balanced abstract tree at parameter four cannot
be attained by a genuine list, including when `L = 3` or `4`. -/
theorem strict_four (hl : 3 ≤ L) (ht : d < 5*g) : D.P.card < L^2 := by
  have hsq : 3*L ≤ L^2 := by
    rw [sq]
    exact Nat.mul_le_mul_right L hl
  by_cases few : D.P.card ≤ 1
  · omega
  obtain ⟨i, x, hi, hx, hm⟩ := D.max_support (Nat.lt_of_not_ge few)
  by_cases large : ∀ z ∈ D.P, d < (D.E i z).card + 3*g
  · have tiny := D.tiny_block i x large hm ht
    calc
      D.P.card = ∑ b ∈ D.P.image (D.row i), (D.P.filter fun z => D.row i z = b).card :=
        card_eq_sum_card_image _ _
      _ < ∑ _ ∈ D.P.image (D.row i), L := by
        apply sum_lt_sum
        · intro b hb
          obtain ⟨z, hz, rfl⟩ := mem_image.mp hb
          have hb := D.card_bound (by omega) (D.block i z) (filter_subset _ _)
            (D.E i z) (fun _ hy => D.sub_of_eq (mem_filter.mp hy).2.symm)
          have hg := D.gap
          have hn : (d-(D.E i z).card)/g < 3 :=
            (Nat.div_lt_iff_lt_mul hg).mpr (by have := large z hz; omega)
          have h := hb.trans (F_mono (by omega) (show (d-(D.E i z).card)/g ≤ 2 by omega))
          rw [F_two] at h
          exact h.trans (by omega)
        · exact ⟨_, mem_image_of_mem (D.row i) hx, tiny.trans_lt (by omega)⟩
      _ ≤ L^2 := by
        rw [sum_const, Nat.nsmul_eq_mul, pow_two]
        exact Nat.mul_le_mul_right L (D.scalar i)
  · push Not at large
    obtain ⟨z, hz, small⟩ := large
    obtain ⟨u, hu, v, hv, hne⟩ := hi
    obtain ⟨w, hw, hzw⟩ : ∃ w ∈ D.P, D.row i z ≠ D.row i w := by
      by_cases e : D.row i z = D.row i u
      · exact ⟨v, hv, fun h => hne (e.symm.trans h)⟩
      · exact ⟨u, hu, e⟩
    have hzw' : d ≤ (D.E i z).card + (D.E i w).card :=
      (D.distance i z hz w hw hzw).trans (card_union_le _ _)
    have hww : (D.E i w).card + g ≤ d :=
      le_trans (Nat.add_le_add_right (card_le_card (D.part i w)) g) (D.budget w hw)
    have hb := D.three_bound (by omega) (D.block i z) (filter_subset _ _) (D.E i z)
      (fun y hy => D.sub_of_eq (mem_filter.mp hy).2.symm) (by omega)
    let R := D.P.filter fun y => ¬ D.row i y = D.row i z
    have hr : R.card ≤ L := by
      rw [← card_image_of_injOn (D.outside_inj hz small ht)]
      exact (card_le_card (image_subset_image (filter_subset _ _))).trans (D.scalar i)
    have count : (D.block i z).card + R.card = D.P.card := card_filter_add_card_filter_not _
    omega

end Interleaved.Model
