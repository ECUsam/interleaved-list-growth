import Interleaved.Weighted
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Counting full scalar calls in a pruned decoding tree

Only genuine children are needed in the recursion. The missing children
are charged one unit each, even if a full call returns the empty list.
-/
namespace Interleaved.Decoder
open Finset
open scoped Classical
set_option maxHeartbeats 800000

/-- One full call followed by recursive calls. The rank of every child
strictly decreases, so even a missing child fits the split at rank one. -/
theorem pay {β : Type*} (B : Finset β) (v f : β → ℕ) {c n : ℕ}
    (hc : 1 ≤ c) (hn : 2 ≤ n) (hcard : B.card ≤ c + 1)
    (htop : ∀ b ∈ B, 1 ≤ v b ∧ v b < n)
    (hp : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → v a + v b ≤ n)
    (hcost : ∀ b ∈ B, c * f b + 1 ≤ F c (v b)) :
    c * (1 + ∑ b ∈ B, f b) + 1 ≤ F c n := by
  rcases B.eq_empty_or_nonempty with rfl|hne
  · have := F_mono hc hn
    rw [F_two] at this
    simpa [Nat.add_comm] using this
  obtain ⟨a,ha,hmax⟩ := B.exists_max_image v hne
  let u := min (v a) (n - v a)
  have hu : u ≤ v a := min_le_left _ _
  have hn' := htop a ha
  have nu : v a + u ≤ n := by
    have : u ≤ n - v a := min_le_right _ _
    omega
  have pu : 1 ≤ u := le_min hn'.1 (by omega)
  have fu := F_mono hc pu
  rw [F_one] at fu
  have hrest : c * (∑ b ∈ B.erase a, f b) ≤ c * (F c u - 1) := by
    rw [mul_sum]
    calc
      _ ≤ ∑ _b ∈ B.erase a, (F c u - 1) := by
        apply sum_le_sum
        intro b hb
        obtain ⟨hne',hm⟩ := mem_erase.mp hb
        have he : v b ≤ u := le_min (hmax b hm) (by have := hp b hm a ha hne'; omega)
        have := (hcost b hm).trans (F_mono hc he)
        omega
      _ = (B.erase a).card * (F c u - 1) := by rw [sum_const, Nat.nsmul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ (by rw [card_erase_of_mem ha]; omega)
  rw [← B.add_sum_erase f ha, Nat.mul_add, Nat.mul_add, Nat.mul_one]
  have hsplit := (F_split hc hu).trans (F_mono hc nu)
  have hroot := hcost a ha
  have he : c * (F c u - 1) + c = c * F c u := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel fu]
  omega

/-- Count each errors-and-erasures query at a node only once. -/
theorem pay_bounded {β : Type*} (S : Finset β) (f b : β → ℕ) {L k n : ℕ}
    (hk : k ≤ n) (hc : S.card ≤ L)
    (cost : ∀ x ∈ S, b x ≤ n * (1 + L * f x)) :
    k + ∑ x ∈ S, b x ≤ n * (1 + L * (1 + ∑ x ∈ S, f x)) := by
  calc
    _ ≤ n + ∑ x ∈ S, n * (1 + L * f x) := Nat.add_le_add hk (sum_le_sum cost)
    _ = n + n * (S.card + L * ∑ x ∈ S, f x) := by
        rw [← mul_sum, sum_add_distrib, ← mul_sum]
        simp
    _ ≤ n + n * (L + L * ∑ x ∈ S, f x) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right hc _)) _
    _ = _ := by simp only [Nat.mul_add, Nat.mul_one]

end Interleaved.Decoder
