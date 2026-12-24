import Interleaved.RepeatUpper
import Interleaved.RepeatTernary

/-!
# Lemma 7. Exact maximum for a repeated Hamming code

The upper bound is `upper`. Here we construct the centers attaining it,
using block-constant centers in the ordinary case and equal halves in
the ternary exception.
-/

namespace Interleaved.Repeat
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000

variable {J A : Type*} [Fintype J] [Fintype A] {q g : ℕ} {C P : Finset (J → A)}

omit [Fintype A] in
lemma mix (z w : J → A) (hg : 2 ∣ g) :
    ∃ r : J × Fin g → A, ∀ y, (errors z y).card + (errors w y).card ≤ 4 →
      (errors r (rep g y)).card ≤ 2*g := by
  obtain ⟨s,rfl⟩ := hg
  obtain ⟨T,_,hT⟩ := exists_subset_card_eq
    (s := (univ : Finset (Fin (2*s)))) (n := s) (by simp;omega)
  have hTc : Tᶜ.card = s := by rw [card_compl,hT,Fintype.card_fin];omega
  let r : J × Fin (2*s) → A := fun u => if u.2 ∈ T then z u.1 else w u.1
  refine ⟨r,fun y hy => ?_⟩
  rw [dist_layers,← sum_add_sum_compl T]
  have hz : (∑ t ∈ T, (errors (layer r t) y).card) = s * (errors z y).card := by
    have he : ∀ t ∈ T, (errors (layer r t) y).card = (errors z y).card := by
      intro t ht
      have hl : layer r t = z := by funext i;simp [r,layer,ht]
      rw [hl]
    rw [sum_congr rfl he]
    simp [hT]
  have hw : (∑ t ∈ Tᶜ, (errors (layer r t) y).card) = s * (errors w y).card := by
    have he : ∀ t ∈ Tᶜ, (errors (layer r t) y).card = (errors w y).card := by
      intro t ht
      have hl : layer r t = w := by funext i;simp [r,layer,mem_compl.mp ht]
      rw [hl]
    rw [sum_congr rfl he]
    simp [hTc]
  rw [hz,hw,← Nat.mul_add]
  exact (Nat.mul_le_mul_left s hy).trans (by omega)

lemma ordinary (h : Perfect C q) (g : ℕ) :
    ∃ r : J × Fin g → A, 1 + q.choose 2 ≤
      (C.filter fun x => (errors r (rep g x)).card ≤ 2*g).card := by
  obtain ⟨j⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card J by rw [h.length];omega)
  obtain ⟨z,x,hx,he⟩ := one_away h j
  have hn : x ∉ shell C z := by simp [shell,he]
  have ht : 1 + q.choose 2 ≤ (insert x (shell C z)).card := by
    rw [card_insert_of_notMem hn]
    have := shell_ge h hx he
    omega
  refine ⟨rep g z,ht.trans (card_le_card ?_)⟩
  intro y hy
  have hd : y ∈ C ∧ (errors z y).card ≤ 2 := by
    rcases mem_insert.mp hy with e|h'
    · subst y; exact ⟨hx,by rw [he,card_singleton];omega⟩
    obtain ⟨hy,he'⟩ := mem_filter.mp h'
    exact ⟨hy,he'.le⟩
  refine mem_filter.mpr ⟨hd.1,?_⟩
  rw [dist_layers]
  have hz : ∀ t : Fin g, layer (rep g z) t = z := fun _ => rfl
  simp only [hz]
  simpa [mul_comm] using Nat.mul_le_mul_left g hd.2

/-- Lemma 7, attainability of the upper bound. -/
theorem attained (h : Perfect C q) (hg : 0 < g) :
    ∃ z : J × Fin g → A, (C.filter fun x => (errors z (rep g x)).card ≤ 2*g).card =
      target q g := by
  suffices ∃ z : J × Fin g → A, target q g ≤
      (C.filter fun x => (errors z (rep g x)).card ≤ 2*g).card by
    obtain ⟨z,hz⟩ := this
    exact ⟨z,(upper h hg z).antisymm hz⟩
  by_cases he : q = 3 ∧ 2 ∣ g
  · obtain ⟨rfl,hd⟩ := he
    obtain ⟨z,w,S,sub,hs,hw⟩ := ternary h
    obtain ⟨r,hr⟩ := mix z w hd
    refine ⟨r,le_trans (b := S.card) (by rw [hs];simp [target,hd]) (card_le_card ?_)⟩
    intro y hy
    exact mem_filter.mpr ⟨sub hy,hr y (hw y hy)⟩
  simpa [target,he] using ordinary h g

end
end Interleaved.Repeat
