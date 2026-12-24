import Interleaved.Potential
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Improved envelope

Corollary 5. The six nonzero initial values are the polynomials for
`F c n` up to three and `F c n - 1` from four to six. The explicit
form makes the finite splitting check independent of natural subtraction.
-/

namespace Interleaved

/-- The envelope, with `c = L - 1`. -/
def G (c n : ℕ) : ℕ :=
  match n with
  | 0 => 0
  | 1 => 1
  | 2 => 1 + c
  | 3 => 1 + 2*c
  | 4 => 2*c + c^2
  | 5 => 3*c + c^2
  | 6 => 3*c + 2*c^2
  | m + 7 => G c ((m+8)/2) + c * G c ((m+7)/2)
termination_by n
decreasing_by all_goals omega

theorem G_base (c n : ℕ) (hn : n ≤ 3) : G c n = F c n := by
  interval_cases n <;> simp [G]

@[simp] theorem G_zero (c : ℕ) : G c 0 = 0 := by rw [G]
@[simp] theorem G_one (c : ℕ) : G c 1 = 1 := by rw [G]

theorem G_low (c n : ℕ) (h4 : 4 ≤ n) (h7 : n ≤ 7) : G c n = F c n - 1 := by
  have five : F c 5 = F c 3 + c * F c 2 := F_odd c 2
  have six : F c 6 = (1+c) * F c 3 := F_even c 3
  have seven : F c 7 = F c 4 + c * F c 3 := F_odd c 3
  suffices G c n + 1 = F c n by omega
  interval_cases n <;> norm_num [G, five, six, seven] <;> ring

theorem G_balanced (c n : ℕ) (hn : 7 ≤ n) :
    G c n = G c ((n+1)/2) + c * G c (n/2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [G]

private lemma G_le_balanced (c n : ℕ) :
    G c n ≤ G c ((n+1)/2) + c * G c (n/2) := by
  by_cases hn : 7 ≤ n
  · exact (G_balanced c n hn).le
  have hs : n ≤ 6 := by omega
  interval_cases n <;> norm_num [G] <;> ring_nf <;> omega

theorem G_mono {c : ℕ} (hc : 2 ≤ c) : Monotone (G c) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : 7 ≤ n
    · have adj : ∀ x y, x < n → x ≤ y → y ≤ x + 1 → G c x ≤ G c y := by
        intro x y ht hl hu
        rcases (show y = x ∨ y = x + 1 by omega) with rfl | rfl
        · exact le_rfl
        · exact ih x ht
      rw [G_balanced c n hn, G_balanced c (n+1) (by omega)]
      exact Nat.add_le_add (adj _ _ (by omega) (by omega) (by omega))
        (Nat.mul_le_mul_left _ (adj _ _ (by omega) (by omega) (by omega)))
    have hs : n ≤ 6 := by omega
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hc
    interval_cases n <;> norm_num [G] <;> ring_nf <;> omega

/- The small table in the paper, checked symbolically for every c = 2 + k. -/
set_option maxHeartbeats 3500000 in
private theorem G_small_split {c n b : ℕ} (hc : 2 ≤ c) (h7 : 7 ≤ n)
    (h13 : n ≤ 13) (hb : b ≤ n/2) :
    G c (n-b) + c * G c b ≤ G c n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hc
  interval_cases n <;> norm_num at hb <;> interval_cases b <;>
    norm_num [G] <;> ring_nf <;> omega

private theorem even_upper (c n : ℕ) : G c (2*n) ≤ (1+c) * G c n := by
  apply (G_le_balanced c (2*n)).trans
  rw [show (2*n+1)/2 = n by omega, show 2*n/2 = n by omega, add_mul, one_mul]

private theorem odd_upper (c n : ℕ) : G c (2*n+1) ≤ G c (n+1) + c * G c n := by
  apply (G_le_balanced c (2*n+1)).trans
  rw [show (2*n+1+1)/2 = n+1 by omega, show (2*n+1)/2 = n by omega]

private theorem even_exact (c n : ℕ) (hn : 7 ≤ 2*n) :
    G c (2*n) = (1+c) * G c n := by
  rw [G_balanced c _ hn, show (2*n+1)/2 = n by omega, show 2*n/2 = n by omega,
    add_mul, one_mul]

private theorem odd_exact (c n : ℕ) (hn : 7 ≤ 2*n+1) :
    G c (2*n+1) = G c (n+1) + c * G c n := by
  rw [G_balanced c _ hn, show (2*n+1+1)/2 = n+1 by omega, show (2*n+1)/2 = n by omega]

private theorem parityG (a : ℕ) : (∃ u, a = 2*u) ∨ (∃ u, a = 2*u+1) := by
  by_cases h : a % 2 = 0
  · exact Or.inl ⟨a/2, by omega⟩
  · exact Or.inr ⟨a/2, by omega⟩

/-- Parity induction above the finite table. Only the target needs to obey
the exact recurrence. Each input is bounded above by its balanced split. -/
theorem G_split {c a b : ℕ} (hc : 2 ≤ c) (hab : b ≤ a) (hn : 7 ≤ a+b) :
    G c a + c * G c b ≤ G c (a+b) := by
  generalize hs : a+b = s
  induction s using Nat.strongRecOn generalizing a b with
  | ind s ih =>
    by_cases hsmall : s ≤ 13
    · have h := G_small_split (b := b) hc (show 7 ≤ s by omega) hsmall (by omega)
      rw [show s-b = a by omega] at h
      exact h
    by_cases he : b = a
    · subst b
      rw [show s = 2*a by omega, even_exact c a (by omega), add_mul, one_mul]
    have split {x y t : ℕ} (h : y ≤ x) (heq : x+y = t) (ht : 7 ≤ t) (hlt : t < s) :
        G c x + c * G c y ≤ G c t :=
      ih t hlt (a := x) (b := y) h (by omega) heq
    rcases parityG a with ⟨u, rfl⟩ | ⟨u, rfl⟩ <;>
      rcases parityG b with ⟨v, rfl⟩ | ⟨v, rfl⟩
    · apply (Nat.add_le_add (even_upper c u) (Nat.mul_le_mul_left _ (even_upper c v))).trans
      rw [show s = 2*(u+v) by omega, even_exact c _ (by omega)]
      calc
        _ = (1+c) * (G c u + c * G c v) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (split (by omega) rfl (by omega) (by omega))
    · apply (Nat.add_le_add (even_upper c u) (Nat.mul_le_mul_left _ (odd_upper c v))).trans
      rw [show s = 2*(u+v)+1 by omega, odd_exact c _ (by omega)]
      calc
        _ = (G c u + c * G c (v+1)) + c * (G c u + c * G c v) := by ring
        _ ≤ _ := Nat.add_le_add (split (by omega) (by omega) (by omega) (by omega))
          (Nat.mul_le_mul_left _ (split (by omega) rfl (by omega) (by omega)))
    · apply (Nat.add_le_add (odd_upper c u) (Nat.mul_le_mul_left _ (even_upper c v))).trans
      rw [show s = 2*(u+v)+1 by omega, odd_exact c _ (by omega)]
      calc
        _ = (G c (u+1) + c * G c v) + c * (G c u + c * G c v) := by ring
        _ ≤ _ := Nat.add_le_add (split (by omega) (by omega) (by omega) (by omega))
          (Nat.mul_le_mul_left _ (split (by omega) rfl (by omega) (by omega)))
    · apply (Nat.add_le_add (odd_upper c u) (Nat.mul_le_mul_left _ (odd_upper c v))).trans
      rw [show s = 2*(u+v+1) by omega, even_exact c _ (by omega)]
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (G_mono hc (Nat.le_succ v))
      have hstep : c*k ≤ c*(c*k) := Nat.mul_le_mul_left c (Nat.le_mul_of_pos_left k (by omega))
      calc
        _ = (G c (u+1) + c * G c v) + c * (G c u + c * G c v) + c*k := by rw [hk]; ring
        _ ≤ (G c (u+1) + c * G c v) + c * (G c u + c * G c v) + c*(c*k) :=
          Nat.add_le_add (Nat.le_refl _) hstep
        _ = (G c (u+1) + c * G c v) + c * (G c u + c * G c (v+1)) := by rw [hk]; ring
        _ ≤ G c (u+v+1) + c * G c (u+v+1) :=
          Nat.add_le_add (split (by omega) (by omega) (by omega) (by omega))
            (Nat.mul_le_mul_left _ (split (by omega) (by omega) (by omega) (by omega)))
        _ = _ := by ring

/-- Uniform proportional estimate in cross-multiplied integral form. -/
theorem G_uniform {c n : ℕ} (hc : 2 ≤ c) (hn : 4 ≤ n) :
    F c 7 * G c n ≤ (F c 7 - 1) * F c n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h7 : n ≤ 7
    · rw [G_low c n hn h7]
      have hmin : 1 ≤ F c n := (F_one c).symm.le.trans (F_mono (by omega) (by omega))
      have hmax : F c n ≤ F c 7 := F_mono (by omega) h7
      rw [Nat.mul_sub_left_distrib, Nat.sub_mul, one_mul, mul_one]
      omega
    have h₁ := ih ((n+1)/2) (by omega) (by omega)
    have h₂ := ih (n/2) (by omega) (by omega)
    rw [G_balanced c n (by omega), F_balanced c n]
    calc
      _ = F c 7 * G c ((n+1)/2) + c * (F c 7 * G c (n/2)) := by ring
      _ ≤ _ := Nat.add_le_add h₁ (Nat.mul_le_mul_left c h₂)
      _ = _ := by ring

/-- Exact loss on dyadic parameters. -/
theorem G_pow_two {c r : ℕ} (_hc : 2 ≤ c) (hr : 2 ≤ r) :
    G c (2^r) = (1+c)^r - (1+c)^(r-2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  clear hr
  rw [Nat.add_sub_cancel]
  induction k with
  | zero =>
    rw [show 0+2 = 2 by rfl, show 2^2 = (4:ℕ) by decide, G_low c 4 (by decide) (by decide)]
    simp
  | succ k ih =>
    have hk : 4 ≤ 2^(k+2) := by
      exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ k+2 by omega)
    rw [show k+1+2 = (k+2)+1 by omega, pow_succ', even_exact c _ (by omega), ih,
      Nat.mul_sub_left_distrib, pow_succ' (1+c) (k+2), pow_succ' (1+c) k]

end Interleaved
