import Interleaved.Weighted
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod

/-!
# Two scalar candidates

Two words realizing the minimum distance suffice for the matching lower
bound at every width. Each chosen array gets its own disjoint set of g
columns on which it agrees with the received word.
-/
namespace Interleaved
open Finset
open scoped Classical
set_option maxHeartbeats 1000000

variable {I J A : Type*} [Fintype I] [Fintype J] {d g : ℕ}

omit [Fintype I] in
private lemma column_mem {Y a : I → J → A} {j : J} (hj : j ∈ columns Y a) :
    ∃ i, a i j ≠ Y i j := (mem_filter.mp hj).2

theorem two_upper (C : Finset (J → A)) (Y : I → J → A)
    (P : Finset (I → J → A)) (hg : 0 < g)
    (hDist : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ (errors x y).card)
    (hL : ∀ z, (C.filter fun x => (errors z x).card + g ≤ d).card ≤ 2)
    (hC : ∀ x ∈ P, ∀ i, x i ∈ C)
    (hP : ∀ x ∈ P, (columns Y x).card + g ≤ d) :
    P.card ≤ min (2 ^ Fintype.card I) (d / g) := by
  let D := ofCode C Y P hg hDist hL hC hP
  have h := D.card_bound (by decide) P (Subset.refl _) ∅ (fun _ _ => empty_subset _)
  apply le_min
  · let _ : DecidableEq (J → A) := Classical.typeDecidableEq _
    let R := fun (i : I) => D.P.image (D.row i)
    have hs : P ⊆ Fintype.piFinset R := by
      intro a ha
      apply Fintype.mem_piFinset.mpr
      intro i
      exact mem_image_of_mem (D.row i) ha
    apply (card_le_card hs).trans
    rw [Fintype.card_piFinset]
    calc
      _ ≤ ∏ _i : I, (2 : ℕ) := Finset.prod_le_prod (fun i _ => D.scalar i)
      _ = 2 ^ Fintype.card I := by simp
  · simpa only [card_empty, Nat.sub_zero, Nat.reduceSub, F_unit] using h

theorem two_lower (I : Type*) [Fintype I] (C : Finset (J → A))
    {x y : J → A} (hx : x ∈ C) (hy : y ∈ C) (hne : x ≠ y)
    (hd : (errors x y).card = d) (hg : 0 < g) :
    ∃ (Y : I → J → A) (P : Finset (I → J → A)),
    (∀ a ∈ P, (∀ i, a i ∈ C) ∧ (columns Y a).card + g ≤ d) ∧
    P.card = min (2 ^ Fintype.card I) (d / g) := by
  let m := min (2 ^ Fintype.card I) (d / g)
  let T := errors x y
  have hT : T.card = d := hd
  obtain ⟨b⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin m) ≤ Fintype.card (I → Bool) by
      rw [Fintype.card_fin, Fintype.card_fun, Fintype.card_bool]
      exact min_le_left _ _)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin m × Fin g) ≤ Fintype.card ↥T by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_coe, hT]
      exact (Nat.le_div_iff_mul_le hg).mp (min_le_right _ _))
  let a : Fin m → I → J → A := fun u i => if b u i then x else y
  have hai : Function.Injective a := by
    intro u v h
    apply b.injective
    funext i
    have he := congrFun h i
    dsimp [a] at he
    cases hu : b u i <;> cases hv : b v i <;> simp [hu,hv,hne,Ne.symm hne] at he ⊢
  let pos : Fin m × Fin g → J := fun p => (e p).val
  have hpos : Function.Injective pos := fun _ _ h => e.injective (Subtype.ext h)
  let Y : I → J → A := fun i j => if j ∈ T then
    Function.extend pos (fun p => a p.1 i (pos p)) x j else x j
  refine ⟨Y,univ.image a,?_,?_⟩
  · intro v hv
    obtain ⟨u,_,rfl⟩ := mem_image.mp hv
    constructor
    · intro i
      dsimp [a]
      split <;> assumption
    let W := univ.image fun k : Fin g => pos (u,k)
    have hw : W ⊆ T := by
      intro j hj
      obtain ⟨k,_,rfl⟩ := mem_image.mp hj
      exact (e (u,k)).property
    have hwc : W.card = g := by
      have h : Function.Injective (fun k : Fin g => pos (u,k)) :=
        fun _ _ he => (Prod.mk.inj (hpos he)).2
      exact (card_image_of_injective univ h).trans (card_fin _)
    have hsub : columns Y (a u) ⊆ T \ W := by
      intro j hj
      obtain ⟨i, hi⟩ := column_mem hj
      have ht : j ∈ T := by
        by_contra no
        have hyx : y j = x j := by
          by_contra h
          exact no (mem_filter.mpr ⟨mem_univ _,h⟩)
        apply hi
        simp [Y,no,a]
        split <;> first | rfl | exact hyx
      apply mem_sdiff.mpr
      refine ⟨ht,?_⟩
      intro hj
      obtain ⟨k,_,rfl⟩ := mem_image.mp hj
      apply hi
      unfold Y
      simp only [ht, ↓reduceIte, hpos.extend_apply]
    have he := card_sdiff_add_card_eq_card hw
    have := card_le_card hsub
    omega
  · exact (card_image_of_injective univ hai).trans (card_fin m)
end Interleaved
