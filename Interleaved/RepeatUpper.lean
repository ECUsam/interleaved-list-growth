import Interleaved.RepeatLayers

/-!
# Scalar upper bound

Once two layers use different letters in a coordinate, each mode there
has multiplicity at most two. The only possible field size is three.
The two modes then exhaust the layers and have equal multiplicities.
-/

namespace Interleaved.Repeat
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000

variable {J A : Type*} [Fintype J] [Fintype A] {q g : ℕ} {C P : Finset (J → A)}

omit [Fintype J] [Fintype A] in
lemma three_hits {i : J} {a b c : A} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    hits P i a + hits P i b + hits P i c ≤ P.card := by
  unfold hits
  rw [card_filter,card_filter,card_filter,← sum_add_distrib,← sum_add_distrib]
  conv_rhs => rw [card_eq_sum_ones]
  apply sum_le_sum
  intro x _
  by_cases ha : x i = a
  · simp [ha,ab,ac]
  by_cases hb : x i = b
  · simp [hb,ab.symm,bc]
  by_cases hc : x i = c <;> simp [ha,hb,hc,ac.symm,bc.symm]

lemma choose_forces_three (hq : 3 ≤ q) (hb : q.choose 2 ≤ q) : q = 3 := by
  by_contra ne
  obtain _ | q := q
  · omega
  have h3 : 3 ≤ q := by omega
  have hc : 3 ≤ q.choose 2 := Nat.choose_le_choose 2 h3
  rw [Nat.choose_succ_succ,Nat.choose_one_right] at hb
  change q + q.choose 2 ≤ q+1 at hb
  omega

lemma Large.exception (h : Large C P q) (hg : 0 < g) {r : J × Fin g → A}
    (hb : ∀ x ∈ P, (errors r (rep g x)).card ≤ 2*g) :
    q = 3 ∧ 2 ∣ g ∧ P.card = 5 := by
  have hs := (h.saturated hb).1
  let k := (⟨0,hg⟩ : Fin g)
  let z := layer r k
  have he : cost P z = 2*P.card := hs k
  have ht := (h.profile z he.le).2
  have hsum := h.to_layers hb he
  obtain ⟨l,i,ne⟩ : ∃ l i, layer r l i ≠ z i := by
    by_contra! all
    have hz : ∀ t, errors z (layer r t) = ∅ := by
      intro t
      ext i
      simp [all]
    simp only [hz,card_empty,sum_const_zero] at hsum
    omega
  let a := layer r l i
  have tie (t : Fin g) : hits P i (layer r t i) = hits P i (z i) :=
    ((h.mode he i (layer r t i)).1).antisymm ((h.mode (hs t) i (z i)).1)
  have hm := h.multiplicity ht i
  have hu := h.alternative ht ne
  have hv := tie l
  have hn := ht.1
  have hq := choose_forces_three h.three (by omega)
  have h5 : P.card = 5 := by rw [hq] at hn; exact hn
  refine ⟨hq,?_,h5⟩
  have hletters : ∀ t, layer r t i ≠ z i ↔ layer r t i = a := by
    intro t
    refine ⟨fun h₁ => ?_,fun e => fun e' => ne (e.symm.trans e')⟩
    by_contra h₂
    have hs' := three_hits (P := P) (i := i) h₁ h₂ ne.symm
    have hv' := tie t
    unfold a at hs'
    omega
  have he' := (h.mode he i a).2 hv
  have hsum' := h.to_layers hb he'
  have hc := sum_change univ (layer r) z i a
  rw [hsum,hsum'] at hc
  have hc' := Nat.add_left_cancel hc
  have ha : (univ.filter fun t => layer r t i ≠ z i) =
      (univ.filter fun t => layer r t i = a) := by
    ext t
    simp only [mem_filter,mem_univ,true_and]
    exact hletters t
  have hp := card_filter_add_card_filter_not (s := univ) (fun t => layer r t i = z i)
  change (univ.filter fun t => layer r t i = z i).card +
    (univ.filter fun t => layer r t i ≠ z i).card = _ at hp
  rw [ha,hc',card_univ,Fintype.card_fin] at hp
  exact ⟨_,hp.symm.trans (two_mul _).symm⟩

lemma binary (h : Perfect C 2) : C.card ≤ 2 := by
  have hn : 0 < Fintype.card J := by rw [h.length];omega
  obtain ⟨j⟩ := Fintype.card_pos_iff.mp hn
  rw [← h.fieldSize,← card_univ]
  apply card_le_card_of_injOn (fun x => x j)
  · exact fun _ _ => mem_univ _
  intro x hx y hy e
  by_contra ne
  have hs : errors x y ⊆ (univ : Finset J).erase j := by
    intro i hi
    refine mem_erase.mpr ⟨?_,mem_univ _⟩
    intro hi'
    subst i
    exact bad.mp hi e.symm
  have := (h.dist x hx y hy ne).trans (card_le_card hs)
  rw [card_erase_of_mem (mem_univ _),card_univ,h.length] at this
  omega

/-- Lemma 7, upper bound, including arbitrary non-constant received blocks. -/
theorem upper (h : Perfect C q) (hg : 0 < g) (z : J × Fin g → A) :
    (C.filter fun x => (errors z (rep g x)).card ≤ 2*g).card ≤ target q g := by
  let L := C.filter fun x => (errors z (rep g x)).card ≤ 2*g
  have hs : L ⊆ C := filter_subset _ _
  change L.card ≤ target q g
  by_cases hb : q = 2
  · subst q
    exact (card_le_card hs).trans (by simpa [target] using binary h)
  have h3 : 3 ≤ q := by have := h.size;omega
  by_cases hm : L.card ≤ 1+q.choose 2
  · unfold target;omega
  have hl : Large C L q := ⟨h,hs,h3,lt_of_not_ge hm⟩
  obtain ⟨hq,hd,h5⟩ := hl.exception hg (r := z) (fun _ hx => (mem_filter.mp hx).2)
  rw [h5,hq]
  simp [target,hd]

end
end Interleaved.Repeat
