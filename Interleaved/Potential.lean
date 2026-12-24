import Mathlib.Data.Nat.BitIndices
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-!
# The integer potential for list growth

The parameter `c` is one less than the scalar list bound.
The number of ones in the binary expansion of `j` is `j.bitIndices.length`.
-/

namespace Interleaved

open Finset

/-- The total weight of an initial segment in binary order. -/
def F (c n : ℕ) : ℕ := ∑ j ∈ range n, c ^ j.bitIndices.length

@[simp] theorem F_zero (c : ℕ) : F c 0 = 0 := by simp [F]

@[simp] theorem F_one (c : ℕ) : F c 1 = 1 := by simp [F]

theorem F_succ (c n : ℕ) : F c (n + 1) = F c n + c ^ n.bitIndices.length :=
  sum_range_succ _ _

theorem F_strictMono {c : ℕ} (hc : 1 ≤ c) : StrictMono (F c) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [F_succ]
  exact Nat.lt_add_of_pos_right (Nat.pow_pos hc)

theorem F_mono {c : ℕ} (hc : 1 ≤ c) : Monotone (F c) :=
  (F_strictMono hc).monotone

theorem F_even (c n : ℕ) : F c (2 * n) = (1 + c) * F c n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, F_succ, F_succ, ih, F_succ c n]
    simp only [Nat.bitIndices_two_mul_add_one, Nat.bitIndices_two_mul, List.length_map,
      List.length_cons, pow_succ]
    ring

theorem F_odd (c n : ℕ) : F c (2 * n + 1) = F c (n + 1) + c * F c n := by
  rw [F_succ c (2 * n), F_even, F_succ c n, Nat.bitIndices_two_mul, List.length_map]
  ring

@[simp] theorem F_two (c : ℕ) : F c 2 = 1 + c := by
  simpa using F_even c 1

@[simp] theorem F_three (c : ℕ) : F c 3 = 1 + 2 * c := by
  change F c (2 * 1 + 1) = _
  rw [F_odd, F_two, F_one]
  ring

theorem F_pow_two (c r : ℕ) : F c (2 ^ r) = (1 + c) ^ r := by
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ', F_even, ih, pow_succ']

@[simp] theorem F_four (c : ℕ) : F c 4 = (1 + c) ^ 2 :=
  F_pow_two c 2

theorem F_unit (n : ℕ) : F 1 n = n := by simp [F]

private theorem parity (a : ℕ) : (∃ u, a = 2 * u) ∨ (∃ u, a = 2 * u + 1) := by
  by_cases h : a % 2 = 0
  · exact Or.inl ⟨a / 2, by omega⟩
  · exact Or.inr ⟨a / 2, by omega⟩

/-- The split giving one larger child and `c` smaller children is exact. -/
theorem F_balanced (c n : ℕ) : F c n = F c ((n + 1) / 2) + c * F c (n / 2) := by
  rcases parity n with ⟨u, rfl⟩ | ⟨u, rfl⟩
  · rw [F_even, show (2 * u + 1) / 2 = u by omega, show 2 * u / 2 = u by omega]
    ring
  · rw [F_odd, show (2 * u + 1 + 1) / 2 = u + 1 by omega, show (2 * u + 1) / 2 = u by omega]

/-- The weighted binary splitting inequality (Lemma 2). -/
theorem F_split {c a b : ℕ} (hc : 1 ≤ c) (hab : b ≤ a) :
    F c a + c * F c b ≤ F c (a + b) := by
  generalize hs : a + b = s
  induction s using Nat.strongRecOn generalizing a b with
  | ind s ih =>
    by_cases hb : b = 0
    · subst b
      subst s
      simp
    by_cases he : b = a
    · subst b
      rw [show s = 2 * a by omega, F_even, add_mul, one_mul]
    have split {x y : ℕ} (h : y ≤ x) (hxy : x + y < s) :
        F c x + c * F c y ≤ F c (x + y) :=
      ih (x + y) hxy (a := x) (b := y) h rfl
    rcases parity a with ⟨u, rfl⟩ | ⟨u, rfl⟩ <;>
      rcases parity b with ⟨v, rfl⟩ | ⟨v, rfl⟩
    · rw [show s = 2 * (u + v) by omega, F_even, F_even, F_even]
      calc
        _ = (1 + c) * (F c u + c * F c v) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (split (x := u) (y := v) (by omega) (by omega))
    · rw [show s = 2 * (u + v) + 1 by omega, F_even, F_odd, F_odd]
      calc
        _ = (F c u + c * F c (v + 1)) + c * (F c u + c * F c v) := by ring
        _ ≤ _ := Nat.add_le_add
          (ih (u + v + 1) (by omega) (a := u) (b := v + 1) (by omega) (by omega))
          (Nat.mul_le_mul_left _ (split (x := u) (y := v) (by omega) (by omega)))
    · rw [show s = 2 * (u + v) + 1 by omega, F_odd, F_even, F_odd]
      calc
        _ = (F c (u + 1) + c * F c v) + c * (F c u + c * F c v) := by ring
        _ ≤ _ := Nat.add_le_add
          (ih (u + v + 1) (by omega) (a := u + 1) (b := v) (by omega) (by omega))
          (Nat.mul_le_mul_left _ (split (x := u) (y := v) (by omega) (by omega)))
    · rw [show s = 2 * (u + v + 1) by omega, F_odd, F_odd, F_even]
      have h₁ := ih (u + v + 1) (by omega) (a := u + 1) (b := v) (by omega) (by omega)
      have h₂ := ih (u + v + 1) (by omega) (a := u) (b := v + 1) (by omega) (by omega)
      have hstep : c * c ^ v.bitIndices.length ≤ c * (c * c ^ v.bitIndices.length) :=
        Nat.mul_le_mul_left c (Nat.le_mul_of_pos_left _ hc)
      calc
        _ = (F c (u + 1) + c * F c v) + c * (F c u + c * F c v) +
            c * c ^ v.bitIndices.length := by rw [F_succ c v]; ring
        _ ≤ (F c (u + 1) + c * F c v) + c * (F c u + c * F c v) +
            c * (c * c ^ v.bitIndices.length) := Nat.add_le_add (Nat.le_refl _) hstep
        _ = (F c (u + 1) + c * F c v) + c * (F c u + c * F c (v + 1)) := by
          rw [F_succ c v]; ring
        _ ≤ F c (u + v + 1) + c * F c (u + v + 1) :=
          Nat.add_le_add h₁ (Nat.mul_le_mul_left _ h₂)
        _ = _ := by ring

end Interleaved
