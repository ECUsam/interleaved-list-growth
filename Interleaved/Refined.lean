import Interleaved.Strict
import Interleaved.Envelope

/-!
# Applying the improved potential to real lists

At ranks four through six strictness saves one leaf. From rank seven up we
use the improved split inequality. Induction is on distance, since cutting
any active row strictly decreases the remaining distance lower bound.
-/

namespace Interleaved
open Finset
open scoped Classical
set_option maxHeartbeats 1200000

private lemma improved_children {β : Type*} (B : Finset β) (v : β → ℕ)
    {c n : ℕ} (hc : 2 ≤ c) (hn : 7 ≤ n) (hcard : B.card ≤ c + 1)
    (htop : ∀ b ∈ B, v b ≤ n)
    (hp : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → v a + v b ≤ n) :
    ∑ b ∈ B, G c (v b) ≤ G c n := by
  rcases B.eq_empty_or_nonempty with rfl|hne
  · simp
  obtain ⟨a,ha,hmax⟩ := B.exists_max_image v hne
  let u := min (v a) (n - v a)
  have hu : u ≤ v a := min_le_left _ _
  have hsum : v a + u ≤ n := by
    have := htop a ha
    have : u ≤ n - v a := min_le_right _ _
    omega
  have hrest : ∑ b ∈ B.erase a, G c (v b) ≤ c * G c u := calc
    _ ≤ ∑ _b ∈ B.erase a, G c u := by
      apply sum_le_sum
      intro b hb
      obtain ⟨hb,hm⟩ := mem_erase.mp hb
      apply G_mono hc
      exact le_min (hmax b hm) (by have := hp b hm a ha hb; omega)
    _ = (B.erase a).card * G c u := by rw [sum_const, Nat.nsmul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (by rw [card_erase_of_mem ha]; omega)
  rw [← B.add_sum_erase (fun b => G c (v b)) ha]
  have h := G_split (a := n-u) (b := u) hc (by omega) (by omega)
  rw [show n-u+u=n by omega] at h
  exact (Nat.add_le_add (G_mono hc (show v a ≤ n-u by omega)) hrest).trans h

namespace Model
variable {α ι β γ : Type*} {d g L : ℕ} (D : Model α ι β γ d g L)

theorem refined (hl : 3 ≤ L) : D.P.card ≤ G (L-1) (d/g) := by
  have hc : 2 ≤ L-1 := by omega
  induction d using Nat.strongRecOn with
  | ind d ih =>
    have hg := D.gap
    by_cases low : d/g ≤ 3
    · rw [G_base _ _ low]
      have h := D.card_bound (by omega) D.P (Subset.refl _) ∅ (fun _ _ => empty_subset _)
      rw [card_empty,Nat.sub_zero] at h
      exact h
    by_cases mid : d/g ≤ 6
    · rw [G_low _ _ (by omega) (by omega)]
      have := D.strict_bound hl ((Nat.le_div_iff_mul_le hg).mp (by omega : 4 ≤ d/g))
      omega
    by_cases short : D.P.card ≤ 1
    · have h := G_mono hc (show 1 ≤ d/g by omega)
      rw [G_base _ _ (by decide),F_one] at h
      exact short.trans h
    obtain ⟨i,hi⟩ := D.active (by omega)
    have hp : ∀ a ∈ D.vals i, ∀ b ∈ D.vals i, a ≠ b →
        D.rankAt i a + D.rankAt i b ≤ d/g := by
      intro a ha b hb hne
      have hd := (D.distAt i ha hb hne).trans (card_union_le _ _)
      have := D.budgetAt i a ha
      have := D.budgetAt i b hb
      apply (Nat.le_div_iff_mul_le hg).mpr
      dsimp [rankAt]
      rw [Nat.mul_comm, Nat.mul_add]
      exact (Nat.add_le_add (Nat.mul_div_le _ _) (Nat.mul_div_le _ _)).trans (by omega)
    have hcount : (∑ b ∈ D.vals i, (D.fib i b).card) = D.P.card := by
      simpa [fib] using sum_fiberwise_of_maps_to (s := D.P) (t := D.vals i)
        (g := D.row i) (fun a ha => mem_image_of_mem _ ha) (fun _ => (1 : ℕ))
    rw [← hcount]
    refine le_trans ?_ (improved_children (D.vals i) (D.rankAt i) hc (by omega)
      ((D.scalar i).trans (by omega)) (fun _ _ => Nat.div_le_div_right (Nat.sub_le _ _)) hp)
    apply sum_le_sum
    intro b hb
    have hmore : 0 < ((D.vals i).erase b).card := by rw [card_erase_of_mem hb]; omega
    obtain ⟨a,ha⟩ := card_pos.mp hmore
    obtain ⟨hne,ha⟩ := mem_erase.mp ha
    have hd := (D.distAt i ha hb hne).trans (card_union_le _ _)
    have hba := D.budgetAt i a ha
    have hsm : d - (D.bad i b).card < d := by omega
    exact ih _ hsm (D.cut i b)

theorem uniform_loss (hl : 3 ≤ L) (ht : 4 ≤ d/g) :
    F (L-1) 7 * D.P.card ≤ (F (L-1) 7 - 1) * F (L-1) (d/g) :=
  (Nat.mul_le_mul_left _ (D.refined hl)).trans (G_uniform (by omega) ht)

theorem dyadic_loss (hl : 3 ≤ L) {r : ℕ} (hr : 2 ≤ r) (ht : d/g = 2^r) :
    D.P.card ≤ L^r - L^(r-2) := by
  have h := D.refined hl
  rw [ht, G_pow_two (by omega) hr, show 1 + (L-1) = L by omega] at h
  exact h
end Model
end Interleaved
