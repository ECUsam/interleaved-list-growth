import Interleaved.Centers
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Prod

/-! A minimum word gives the necessary lower bounds at every width. -/
namespace Interleaved.Threshold
open Finset Plane
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
variable {K I J : Type} [Field K] [Fintype J] [Fintype I] [Fintype K]
  {C : Submodule K (J → K)} {g L P : ℕ}

lemma weight_lower (hg : 0 < g) (hd : Exact C (3*g)) (hp : Peak C g I P) :
    min (Fintype.card (I → K)) 3 ≤ P := by
  let n := min (Fintype.card (I → K)) 3
  obtain ⟨x,hx,hs⟩ := hd.2
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin n) ≤ Fintype.card (I → K) by rw [Fintype.card_fin];exact min_le_left _ _)
  obtain ⟨b⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin n × Fin g) ≤ Fintype.card ↥(supp x) by
      simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,hs]
      exact Nat.mul_le_mul_right _ (min_le_right _ _))
  let u (p : Fin n × Fin g) := (b p).val
  have hu : Function.Injective u := fun _ _ h => b.injective (Subtype.ext h)
  let X (k : Fin n) (i : I) := a k i • x
  let Y (i : I) := Function.extend u (fun p => X p.1 i (u p)) (0 : J → K)
  have hi : Function.Injective X := by
    intro k l eq
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (supp x).card by omega)
    apply a.injective
    funext i
    exact mul_right_cancel₀ (mem_supp.mp hj) (congrFun (congrFun eq i) j)
  have hsub : univ.image X ⊆ words C g Y := by
    intro W hW
    obtain ⟨k,_,rfl⟩ := mem_image.mp hW
    refine mem_words.mpr ⟨fun i => C.smul_mem _ hx,?_⟩
    let v (l : Fin g) := u (k,l)
    have hv : Function.Injective v := fun _ _ h => (Prod.mk.inj (hu h)).2
    have hinc : univ.image v ⊆ supp x := by
      intro j hj
      obtain ⟨l,_,rfl⟩ := mem_image.mp hj
      exact (b (k,l)).property
    have hs' : columns Y (X k) ⊆ supp x \ univ.image v := by
      intro j hj
      obtain ⟨i,he⟩ := mem_columns.mp hj
      by_cases h : ∃ p, u p = j
      · obtain ⟨p,rfl⟩ := h
        refine mem_sdiff.mpr ⟨(b p).property,?_⟩
        intro hn
        obtain ⟨l,_,heq⟩ := mem_image.mp hn
        have ep : (k,l) = p := hu heq
        subst p
        exact he (hu.extend_apply (fun p => X p.1 i (u p)) (0 : J → K) (k,l)).symm
      · have hz : Y i j = 0 := Function.extend_apply' _ _ _ h
        by_contra hn
        have hxj : x j = 0 := by
          by_contra hne
          exact hn (mem_sdiff.mpr ⟨mem_supp.mpr hne, fun h' => h (by
            obtain ⟨l,_,e⟩ := mem_image.mp h'
            exact ⟨(k,l),e⟩)⟩)
        exact he (by simp [X,hz,hxj])
    apply (card_le_card hs').trans
    rw [card_sdiff_of_subset hinc,hs,card_image_of_injective _ hv,card_univ,Fintype.card_fin]
    omega
  have h := (card_le_card hsub).trans (hp.1 Y)
  rwa [card_image_of_injective _ hi,card_univ,Fintype.card_fin] at h

lemma scalar_min (hg : 0 < g) (hd : Exact C (3*g)) (h : Peak C g Unit L) :
    min (Fintype.card K) 3 ≤ L := by simpa [Fintype.card_fun] using weight_lower hg hd h

lemma many_symbols [Nontrivial I] : 3 ≤ Fintype.card (I → K) := by
  have hi : 2 ≤ Fintype.card I := Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
  have hk : 2 ≤ Fintype.card K := Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
  rw [Fintype.card_fun]
  apply le_trans _ (Nat.pow_le_pow_right (by omega : Fintype.card K > 0) hi)
  nlinarith

lemma width_min [Nontrivial I] (hg : 0 < g) (hd : Exact C (3*g)) (h : Peak C g I P) :
    3 ≤ P := by simpa only [min_eq_right many_symbols] using weight_lower hg hd h

def constant (K J : Type) [Field K] : Submodule K (J → K) where
  carrier := {x | ∀ j l, x j = x l}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro x y hx hy j l
    simp [hx j l,hy j l]
  smul_mem' := by
    intro c x hx j l
    simp [hx j l]

lemma constant_exact (K : Type) [Field K] (g : ℕ) :
    Exact (constant K (Fin (3*g))) (3*g) := by
  constructor
  · intro x hx hne
    have he : supp x = univ := by
      ext j
      simp only [mem_supp,mem_univ,iff_true]
      intro hz
      apply hne
      funext l
      exact (hx l j).trans hz
    rw [he,card_univ,Fintype.card_fin]
  · exact ⟨fun _ => 1,fun _ _ => rfl,by simp [supp]⟩

lemma constant_peak (K I : Type) [Field K] [Fintype K] [Fintype I] (hg : 0 < g) :
    Peak (constant K (Fin (3*g))) g I (min (Fintype.card (I → K)) 3) := by
  let C := constant K (Fin (3*g))
  obtain ⟨P,hp⟩ := peak_exists C g I
  have low := weight_lower hg (constant_exact K g) hp
  obtain ⟨Y,hy⟩ := hp.2
  let T := words C g Y
  let j : Fin (3*g) := ⟨0,by omega⟩
  let f (X : I → Fin (3*g) → K) (i : I) := X i j
  have inj : Set.InjOn f T := by
    intro X hx Z hz eq
    funext i l
    exact (((mem_words.mp hx).1 i) l j).trans
      ((congrFun eq i).trans (((mem_words.mp hz).1 i) j l))
  have hi : P ≤ Fintype.card (I → K) := by
    apply hy.trans
    rw [← card_image_of_injOn inj]
    exact card_le_univ _
  let A (X : I → Fin (3*g) → K) := univ \ columns Y X
  have dis : (↑T : Set _).PairwiseDisjoint A := by
    intro X hx Z hz ne
    apply disjoint_left.mpr
    intro l hl hr
    apply ne
    funext i k
    have h₁ : X i l = Y i l := by_contra fun h => (mem_sdiff.mp hl).2 (mem_columns.mpr ⟨i,h⟩)
    have h₂ : Z i l = Y i l := by_contra fun h => (mem_sdiff.mp hr).2 (mem_columns.mpr ⟨i,h⟩)
    exact (((mem_words.mp hx).1 i) k l).trans
      (h₁.trans (h₂.symm.trans (((mem_words.mp hz).1 i) l k)))
  have h3 : P ≤ 3 := by
    apply Nat.le_of_mul_le_mul_right _ hg
    calc
      P*g ≤ T.card*g := Nat.mul_le_mul_right _ hy
      _ = ∑ _x ∈ T, g := by simp
      _ ≤ ∑ x ∈ T, (A x).card := by
        apply sum_le_sum
        intro x hx
        unfold A
        rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
        have := (mem_words.mp hx).2
        omega
      _ = (T.biUnion A).card := (card_biUnion dis).symm
      _ ≤ 3*g := by simpa using card_le_univ (T.biUnion A)
  rwa [← le_antisymm low (le_min hi h3)] at hp

end
end Interleaved.Threshold
