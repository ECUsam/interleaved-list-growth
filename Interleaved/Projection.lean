import Interleaved.Weighted
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Indicator
import Mathlib.Tactic.Ring

/-!
# Projection and field size

Proposition 11. It suffices to take an arbitrary sublist of size L+1.
Every projection identifies at least one pair. Count the disappearing
columns of the two members of that pair in the opposite order.
-/

namespace Interleaved.Projection
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000

variable {I J K : Type*} [Field K] [Fintype J]
omit [Field K] in
lemma col_iff {Y X : I → J → K} {j : J} :
    j ∈ columns Y X ↔ ∃ i, X i j ≠ Y i j := by simp [columns]

variable [Fintype I]
def mix (a : I → K) (X : I → J → K) (j : J) := ∑ i, a i * X i j

lemma subset_col (a : I → K) (Y X : I → J → K) :
    errors (mix a Y) (mix a X) ⊆ columns Y X := by
  intro j hj
  apply col_iff.mpr
  by_contra! hh
  exact (mem_filter.mp hj).2 (sum_congr rfl fun i _ => by rw [hh i])

private def shift (i : I) (t : K) (a : I → K) (k : I) :=
  a k + if k = i then t else 0

omit [Fintype J] in
private lemma shift_mix (a : I → K) (X : I → J → K) (j : J) (i : I) (t : K) :
    mix (shift i t a) X j = mix a X j + t * X i j := by
  simp [mix,shift,add_mul,ite_mul,sum_add_distrib]

variable [Fintype K]
private lemma cancel_count {Y X : I → J → K} {j : J} (hj : j ∈ columns Y X) :
    (univ.filter fun a : I → K => mix a X j = mix a Y j).card * Fintype.card K ≤
    Fintype.card (I → K) := by
  obtain ⟨i,hi⟩ := col_iff.mp hj
  let S := univ.filter fun a : I → K => mix a X j = mix a Y j
  let f : ↥S × K → I → K := fun p => shift i p.2 p.1.val
  have inj : Function.Injective f := by
    rintro ⟨a,t⟩ ⟨b,u⟩ eq
    change shift i t a.val = shift i u b.val at eq
    have h := congrArg (fun c => mix c X j - mix c Y j) eq
    rw [shift_mix,shift_mix,shift_mix,shift_mix,
      (mem_filter.mp a.property).2,(mem_filter.mp b.property).2] at h
    have ht : t = u := by
      apply mul_right_cancel₀ (sub_ne_zero.mpr hi)
      calc
        _ = mix a.val Y j + t * X i j - (mix a.val Y j + t * Y i j) := by ring
        _ = _ := h
        _ = _ := by ring
    subst u
    refine Prod.ext ?_ rfl
    apply Subtype.ext
    funext k
    exact add_right_cancel (congrFun eq k)
  simpa only [Fintype.card_prod,Fintype.card_coe] using Fintype.card_le_of_injective f inj

omit [Fintype K] in
private def lost (Y X : I → J → K) (a : I → K) :=
  ((columns Y X).filter fun j => mix a X j = mix a Y j).card

private lemma loss_sum (Y X : I → J → K) :
    (∑ a : I → K, lost Y X a) * Fintype.card K ≤
    (columns Y X).card * Fintype.card (I → K) := by
  unfold lost
  simp_rw [card_filter]
  rw [sum_comm,sum_mul]
  calc
    _ ≤ ∑ _j ∈ columns Y X, Fintype.card (I → K) := by
      apply sum_le_sum
      intro j hj
      rw [← card_filter]
      exact cancel_count hj
    _ = _ := by rw [sum_const,Nat.nsmul_eq_mul]

variable {P : Finset (I → J → K)} {C : Finset (J → K)} {Y : I → J → K}
  {d w L : ℕ}

omit [Fintype K] in
private lemma pair_loss {X Z : I → J → K} {a : I → K}
    (he : mix a X = mix a Z) (hd : d ≤ (columns Y X ∪ columns Y Z).card)
    (hz : (columns Y Z).card ≤ w) : d - w ≤ lost Y X a := by
  have hsub : columns Y X \ columns Y Z ⊆
      (columns Y X).filter fun j => mix a X j = mix a Y j := by
    intro j hj
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hj
    refine mem_filter.mpr ⟨h₁, ?_⟩
    rw [he]
    by_contra ne
    exact h₂ (subset_col a Y Z (mem_filter.mpr ⟨mem_univ j, ne⟩))
  have h := card_le_card hsub
  have := card_sdiff_add_card_inter (columns Y X) (columns Y Z)
  have := card_union_add_card_inter (columns Y X) (columns Y Z)
  unfold lost
  omega

/-- A linear combination of rows of C again belongs to C.
Only this property of linear codes is used. -/
theorem field_size (hw : w < d)
    (hDist : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ (errors x y).card)
    (hL : ∀ z, (C.filter fun x => (errors z x).card ≤ w).card ≤ L)
    (hC : ∀ x ∈ P, ∀ i, x i ∈ C)
    (hP : ∀ x ∈ P, (columns Y x).card ≤ w)
    (lin : ∀ (a : I → K) (X : I → J → K), (∀ i, X i ∈ C) → mix a X ∈ C)
    (hlarge : (L+1)*w < 2 * Fintype.card K * (d-w)) : P.card ≤ L := by
  by_contra! hp
  obtain ⟨S,hs,hcard⟩ := exists_subset_card_eq (show L+1 ≤ P.card by omega)
  have hg : 0 < d-w := Nat.sub_pos_of_lt hw
  let D := ofCode C Y P hg hDist (L := L) (fun z => by
    apply le_trans _ (hL z)
    apply card_le_card
    intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx,by omega⟩)
    hC (fun x hx => by have := hP x hx; omega)
  have low (a : I → K) : 2*(d-w) ≤ ∑ X ∈ S, lost Y X a := by
    have hm : Set.MapsTo (mix a) ↑S (↑(C.filter fun x => (errors (mix a Y) x).card ≤ w) : Set (J → K)) := by
      intro X hx
      exact mem_filter.mpr ⟨lin a X (hC X (hs hx)),
        (card_le_card (subset_col a Y X)).trans (hP X (hs hx))⟩
    obtain ⟨X,hx,Z,hz,ne,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
      (lt_of_le_of_lt (hL (mix a Y)) (by omega : L < S.card)) hm
    have hd : d ≤ (columns Y X ∪ columns Y Z).card := D.union_distance (hs hx) (hs hz) ne
    have hu : ({X,Z} : Finset _) ⊆ S := by
      intro r hr
      rcases mem_insert.mp hr with h|h
      · exact h.symm ▸ hx
      · exact (mem_singleton.mp h).symm ▸ hz
    apply le_trans _ (sum_le_sum_of_subset hu)
    rw [sum_pair ne, two_mul]
    exact Nat.add_le_add (pair_loss he hd (hP Z (hs hz)))
      (pair_loss he.symm (by rw [union_comm]; exact hd) (hP X (hs hx)))
  have hc : (L+1)*w*Fintype.card (I → K) < 2*Fintype.card K*(d-w)*Fintype.card (I → K) :=
    Nat.mul_lt_mul_of_pos_right hlarge Fintype.card_pos
  apply (not_le_of_gt hc)
  calc
    _ = (∑ _a : I → K, 2*(d-w)) * Fintype.card K := by
      rw [sum_const,card_univ,Nat.nsmul_eq_mul]; ring
    _ ≤ (∑ a : I → K, ∑ X ∈ S, lost Y X a) * Fintype.card K :=
      Nat.mul_le_mul_right _ (sum_le_sum fun a _ => low a)
    _ = ∑ X ∈ S, (∑ a : I → K, lost Y X a) * Fintype.card K := by rw [sum_comm,sum_mul]
    _ ≤ ∑ _X ∈ S, w * Fintype.card (I → K) := sum_le_sum fun X hx =>
      (loss_sum Y X).trans (Nat.mul_le_mul_right _ (hP X (hs hx)))
    _ = _ := by rw [sum_const,hcard,Nat.nsmul_eq_mul,Nat.mul_assoc]

end
end Interleaved.Projection
