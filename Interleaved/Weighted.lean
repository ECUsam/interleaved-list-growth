import Interleaved.Geometry
import Interleaved.Potential

/-!
# The weighted integer bound

An induction on the actual candidate family suffices. At every step we can
select any row separating two surviving candidates. The set T consists of
columns already known to be erroneous for all survivors.
-/

namespace Interleaved
open Finset
open scoped Classical
set_option maxHeartbeats 800000

/-- Charge one largest child directly. Every other child has parameter
at most both the largest child's parameter and its complement. -/
theorem children_bound {β : Type*} (B : Finset β) (v : β → ℕ) {c n : ℕ}
    (hc : 1 ≤ c) (hcard : B.card ≤ c + 1)
    (htop : ∀ b ∈ B, v b ≤ n)
    (hp : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → v a + v b ≤ n) :
    ∑ b ∈ B, F c (v b) ≤ F c n := by
  rcases B.eq_empty_or_nonempty with rfl|hne
  · simp
  obtain ⟨a,ha,hmax⟩ := B.exists_max_image v hne
  let u := min (v a) (n - v a)
  have hu : u ≤ v a := min_le_left _ _
  have hn : v a + u ≤ n := by
    have := htop a ha
    have : u ≤ n - v a := min_le_right _ _
    omega
  have hrest : ∑ b ∈ B.erase a, F c (v b) ≤ c * F c u := calc
    _ ≤ ∑ _b ∈ B.erase a, F c u := by
      apply sum_le_sum
      intro b hb
      obtain ⟨hb,hm⟩ := mem_erase.mp hb
      apply F_mono hc
      exact le_min (hmax b hm) (by have := hp b hm a ha hb; omega)
    _ = (B.erase a).card * F c u := by rw [sum_const, Nat.nsmul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (by rw [card_erase_of_mem ha]; omega)
  rw [← B.add_sum_erase (fun b => F c (v b)) ha]
  exact (Nat.add_le_add_left hrest _).trans ((F_split hc hu).trans (F_mono hc hn))

namespace Model
variable {α ι β γ : Type*} {d g L : ℕ} (D : Model α ι β γ d g L)

/-- An arbitrary sublist may have a prescribed common error set T. -/
theorem weighted (hl : 2 ≤ L) (S : Finset α) (hs : S ⊆ D.P)
    (T : Finset γ) (hT : ∀ x ∈ S, T ⊆ D.err x) :
    ∑ x ∈ S, F (L-1) ((d - (D.err x).card)/g) ≤ F (L-1) ((d-T.card)/g) := by
  have hc : 1 ≤ L-1 := by omega
  induction S using Finset.strongInductionOn generalizing T with
  | _ S ih =>
    by_cases few : S.card ≤ 1
    · rcases S.eq_empty_or_nonempty with rfl|hne
      · simp
      have hone := le_antisymm few (card_pos.mpr hne)
      obtain ⟨x,rfl⟩ := card_eq_one.mp hone
      rw [sum_singleton]
      exact F_mono hc (Nat.div_le_div_right
        (Nat.sub_le_sub_left (card_le_card (hT x (mem_singleton_self _))) d))
    obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp (Nat.lt_of_not_ge few)
    obtain ⟨i,hi⟩ := D.separate x (hs hx) y (hs hy) hxy
    let B := S.image (D.row i)
    let v := fun b => (d - (T ∪ D.bad i b).card) / g
    have hcard : B.card ≤ L - 1 + 1 :=
      (card_le_card (image_mono (D.row i) hs)).trans ((D.scalar i).trans (by omega))
    have hp : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → v a + v b ≤ (d-T.card)/g := by
      intro a ha b hb hab
      obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hb
      have hpair := child_pair (A := T) (D.distance i p (hs hp) q (hs hq) hab)
      have ep := (card_le_card (union_subset (hT p hp) (D.part i p))).trans
        (show (D.err p).card ≤ d from le_trans (Nat.le_add_right _ _) (D.budget p (hs hp)))
      have eq := (card_le_card (union_subset (hT q hq) (D.part i q))).trans
        (show (D.err q).card ≤ d from le_trans (Nat.le_add_right _ _) (D.budget q (hs hq)))
      apply (Nat.le_div_iff_mul_le D.gap).mpr
      dsimp [v]
      rw [Nat.mul_comm, Nat.mul_add]
      exact (Nat.add_le_add (Nat.mul_div_le _ _) (Nat.mul_div_le _ _)).trans (by omega)
    have htop : ∀ b ∈ B, v b ≤ (d - T.card)/g := by
      intro b _
      exact Nat.div_le_div_right (Nat.sub_le_sub_left
        (card_le_card (show T ⊆ T ∪ D.bad i b from subset_union_left)) d)
    rw [← sum_fiberwise_of_maps_to (s := S) (t := B) (g := D.row i)
      (fun a ha => mem_image_of_mem _ ha)]
    apply le_trans _ (children_bound B v hc hcard htop hp)
    apply sum_le_sum
    intro b _
    have hsub : S.filter (fun a => D.row i a = b) ⊂ S := by
      apply (ssubset_iff_of_subset (filter_subset _ _)).mpr
      by_cases e : D.row i x = b
      · exact ⟨y,hy,fun h => hi (e.trans (mem_filter.mp h).2.symm)⟩
      · exact ⟨x,hx,fun h => e (mem_filter.mp h).2⟩
    apply ih _ hsub (Subset.trans (filter_subset _ _) hs) (T ∪ D.bad i b)
    intro a ha
    obtain ⟨haS,rfl⟩ := mem_filter.mp ha
    exact union_subset (hT a haS) (D.part i a)

theorem card_bound (hl : 2 ≤ L) (S : Finset α) (hs : S ⊆ D.P)
    (T : Finset γ) (hT : ∀ x ∈ S, T ⊆ D.err x) :
    S.card ≤ F (L-1) ((d-T.card)/g) := by
  apply le_trans _ (D.weighted hl S hs T hT)
  have hu : S.card = ∑ _x ∈ S, (1 : ℕ) := by simp
  rw [hu]
  apply sum_le_sum
  intro x hx
  have hz : 1 ≤ (d - (D.err x).card)/g :=
    (Nat.le_div_iff_mul_le D.gap).mpr (by have := D.budget x (hs hx); omega)
  exact (F_one (L-1)).symm.le.trans (F_mono (by omega) hz)

lemma three_bound (hl : 2 ≤ L) (S : Finset α) (hs : S ⊆ D.P)
    (T : Finset γ) (hT : ∀ x ∈ S, T ⊆ D.err x) (ht : T.card + 4*g > d) :
    S.card ≤ 2*L-1 := by
  have hg := D.gap
  have hn : (d-T.card)/g < 4 := (Nat.div_lt_iff_lt_mul hg).mpr (by omega)
  have h := (D.card_bound hl S hs T hT).trans (F_mono (by omega) (show (d-T.card)/g ≤ 3 by omega))
  rw [F_three] at h
  omega
end Model
end Interleaved
