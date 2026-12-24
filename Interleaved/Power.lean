import Interleaved.Potential
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# The power-law bound in Theorem 1

When `a ≥ b ≥ 0`, the pair `(a,b)` lies on the line segment joining `(a+b,0)`
to the equal split. The cost `a^p + c * b^p` agrees at these endpoints.
-/

namespace Interleaved

private theorem cost_le {a b c p : ℝ} (hb : 0 ≤ b) (hab : b ≤ a)
    (hc : 0 ≤ c) (hp : 1 ≤ p) (h2 : (2 : ℝ) ^ p = 1 + c) :
    a ^ p + c * b ^ p ≤ (a + b) ^ p := by
  have hp0 : p ≠ 0 := by linarith
  by_cases h : a + b = 0
  · have ha : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    simp [ha, hb0, Real.zero_rpow hp0]
  let m := (a + b) / 2
  have hn : 0 ≤ a + b := by linarith
  have hm : 0 < m := half_pos (lt_of_le_of_ne hn (Ne.symm h))
  let t := b / m
  have ht : 0 ≤ t := div_nonneg hb hm.le
  have ht' : 0 ≤ 1 - t := by
    apply sub_nonneg.mpr
    apply (div_le_iff₀ hm).mpr
    dsimp [m]
    linarith
  have hsum : t + (1 - t) = 1 := by ring
  have htm : t * m = b := div_mul_cancel₀ b hm.ne'
  have hta : t * m + (1 - t) * (a + b) = a := by
    dsimp [m] at htm ⊢
    linarith
  have left := (convexOn_rpow hp).2 (Set.mem_Ici.mpr hm.le)
    (Set.mem_Ici.mpr hn) ht ht' hsum
  have right := (convexOn_rpow hp).2 (Set.mem_Ici.mpr hm.le)
    (Set.mem_Ici.mpr (le_refl (0 : ℝ))) ht ht' hsum
  simp only [smul_eq_mul, hta] at left
  simp only [smul_eq_mul, htm, mul_zero, add_zero, Real.zero_rpow hp0] at right
  have endpoints : (1 + c) * m ^ p = (a + b) ^ p := by
    rw [← h2, ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hm.le,
      show 2 * m = a + b by dsimp [m]; ring]
  calc
    _ ≤ t * m ^ p + (1 - t) * (a + b) ^ p + c * (t * m ^ p) :=
      add_le_add left (mul_le_mul_of_nonneg_left right hc)
    _ = t * ((1 + c) * m ^ p) + (1 - t) * (a + b) ^ p := by ring
    _ = _ := by rw [endpoints]; ring

/-- The integer envelope lies below the power law with base-two exponent. -/
theorem F_le_rpow {c : ℕ} (hc : 1 ≤ c) (n : ℕ) :
    (F c n : ℝ) ≤ (n : ℝ) ^ Real.logb 2 (1 + (c : ℝ)) := by
  let p : ℝ := Real.logb 2 (1 + (c : ℝ))
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hpos : 0 < 1 + (c : ℝ) := by linarith
  have hp : 1 ≤ p := by
    apply (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hpos).mpr
    rw [Real.rpow_one]
    linarith
  have h2 : (2 : ℝ) ^ p = 1 + (c : ℝ) := Real.rpow_logb (by norm_num) (by norm_num) hpos
  change (F c n : ℝ) ≤ (n : ℝ) ^ p
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | _ | n
    · simp [Real.zero_rpow (show p ≠ 0 by linarith)]
    · simp
    · let a := (n + 2 + 1) / 2
      let b := (n + 2) / 2
      have ha : a < n + 2 := by dsimp [a]; omega
      have hb : b < n + 2 := by dsimp [b]; omega
      have hab : b ≤ a := by dsimp [a,b]; omega
      have hsum : (a : ℝ) + b = (↑(n + 2 : ℕ) : ℝ) := by
        exact_mod_cast (show a + b = n + 2 by dsimp [a,b]; omega)
      rw [F_balanced c (n + 2), Nat.cast_add, Nat.cast_mul]
      calc
        _ ≤ (a : ℝ) ^ p + c * (b : ℝ) ^ p :=
          add_le_add (ih a ha) (mul_le_mul_of_nonneg_left (ih b hb) (Nat.cast_nonneg c))
        _ ≤ ((a : ℝ) + b) ^ p :=
          cost_le (Nat.cast_nonneg b) (by exact_mod_cast hab) (Nat.cast_nonneg c) hp h2
        _ = _ := by rw [hsum]

end Interleaved
