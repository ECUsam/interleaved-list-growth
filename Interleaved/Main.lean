import Interleaved.Power
import Interleaved.Strict
import Interleaved.Upper
import Interleaved.Two

/-!
# Statements for interleaved codes at Hamming radius w

Rows range over I, columns over J, and symbols over A. The candidates P may be
the entire list at Y or any finite subfamily. No hypothesis on a decoding tree
or on the structure of the row partitions is needed.
-/
namespace Interleaved
open Finset
open scoped Classical
set_option maxHeartbeats 800000

/-- The original Hamming-distance hypotheses.  No linearity is assumed. -/
structure Instance {I J A : Type*} [Fintype J] (C : Finset (J → A)) (Y : I → J → A)
    (P : Finset (I → J → A)) (d w L : ℕ) : Prop where
  radius : w < d
  distance : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ (errors x y).card
  scalar : ∀ z, (C.filter fun x => (errors z x).card ≤ w).card ≤ L
  rows : ∀ x ∈ P, ∀ i, x i ∈ C
  close : ∀ x ∈ P, (columns Y x).card ≤ w

namespace Instance
variable {I J A : Type*} [Fintype J] {C : Finset (J → A)} {Y : I → J → A}
    {P : Finset (I → J → A)} {d w L : ℕ} (H : Instance C Y P d w L)

noncomputable def model : Model (I → J → A) I (J → A) J d (d-w) L :=
  ofCode C Y P (Nat.sub_pos_of_lt H.radius) H.distance
    (fun z => by
      apply le_trans _ (H.scalar z)
      apply card_le_card
      intro x hx
      obtain ⟨hx,he⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hx,by have := H.radius; omega⟩)
    H.rows (fun x hx => by have := H.close x hx; have := H.radius; omega)

include H

/-- Theorem 1, equation (1), including the real power estimate. -/
theorem weighted_bound (hl : 2 ≤ L) :
    let g := d - w
    let t := d / g
    P.card ≤ ∑ x ∈ P, F (L - 1) ((d - (columns Y x).card) / g) ∧
    (∑ x ∈ P, F (L - 1) ((d - (columns Y x).card) / g)) ≤ F (L - 1) t ∧
    (F (L - 1) t : ℝ) ≤ (t : ℝ) ^ Real.logb 2 (L : ℝ) := by
  have hc : 1 ≤ L-1 := by omega
  refine ⟨?_, ?_, ?_⟩
  · have hu : P.card = ∑ _x ∈ P, (1 : ℕ) := by simp
    rw [hu]
    apply sum_le_sum
    intro x hx
    have hz : 1 ≤ (d - (columns Y x).card) / (d-w) :=
      (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt H.radius)).mpr
        (by have := H.close x hx; omega)
    exact (F_one _).symm.le.trans (F_mono hc hz)
  · have hw := H.model.weighted hl P (Subset.refl _) ∅ (fun _ _ => empty_subset _)
    rw [card_empty,Nat.sub_zero] at hw
    exact hw
  · have h := F_le_rpow hc (d / (d-w))
    have e : 1 + ((L-1 : ℕ) : ℝ) = (L : ℝ) := by exact_mod_cast (show 1 + (L-1) = L by omega)
    rw [e] at h
    exact h

theorem list_bound (hl : 2 ≤ L) : P.card ≤ F (L-1) (d / (d-w)) :=
  (H.weighted_bound hl).1.trans (H.weighted_bound hl).2.1

/-- Interleaving preserves a scalar upper bound strictly below the threshold. -/
theorem below_threshold (hl : 2 ≤ L) (hw : 3*w < 2*d) : P.card ≤ L := by
  have hg := Nat.sub_pos_of_lt H.radius
  have ht : d / (d-w) < 3 := (Nat.div_lt_iff_lt_mul hg).mpr (by omega)
  have h := (H.list_bound hl).trans (F_mono (by omega) (show d / (d-w) ≤ 2 by omega))
  rw [F_two] at h
  omega

/-- Proposition 3. The hypotheses still only give upper and lower bounds. -/
theorem strict_list_bound (hl : 3 ≤ L) (ht : 4 ≤ d / (d-w)) :
    P.card < F (L-1) (d / (d-w)) :=
  H.model.strict_bound hl ((Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt H.radius)).mp ht)

/-- Theorem 4, upper bound. The lower witness is Four.lower_bound. -/
theorem four_upper (hl : 3 ≤ L) (ht : d / (d-w) = 4) :
    P.card ≤ (L+4)^2 / 4 := by
  have h := (Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt H.radius)).mp
    (show d / (d-w) < 5 by omega)
  have hh := H.model.four_aux hl h (H.model.three_bound (by omega))
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
  rw [Nat.mul_comm]
  exact hh

end Instance
end Interleaved
