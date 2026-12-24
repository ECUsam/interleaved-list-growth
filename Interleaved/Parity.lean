import Interleaved.Threshold
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Prod

/-!
# A repeated single-parity-check code

Every pair of distinct candidates forces two disjoint error sets, each
of size exactly half the distance. A repeated nonzero-parity word attains
the resulting bound at every positive interleaving width.
-/

namespace Interleaved.Threshold
open Finset Plane
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

variable {K I J : Type} [Field K] [Fintype K] [Fintype I] [Fintype J]
  {g L : ℕ} {D : Submodule K (J → K)}

/-- At half distance, two different candidates use disjoint error columns. -/
lemma half_pair (hd : Far D (4*g)) {Y X Z : I → J → K}
    (hx : X ∈ words D g Y) (hz : Z ∈ words D g Y) (ne : X ≠ Z) :
    (columns Y X).card = 2*g ∧ Disjoint (columns Y X) (columns Y Z) := by
  obtain ⟨hc,hx⟩ := mem_words.mp hx
  obtain ⟨hc',hz⟩ := mem_words.mp hz
  obtain ⟨i,hi⟩ : ∃ i, X i ≠ Z i := by
    by_contra! all
    exact ne (funext all)
  have hd' := hd _ (D.sub_mem (hc i) (hc' i)) (sub_ne_zero.mpr hi)
  have hs : supp (X i - Z i) ⊆ columns Y X ∪ columns Y Z := by
    intro j hj
    by_cases e : X i j = Y i j
    · exact mem_union_right _ (mem_columns.mpr ⟨i,fun e' => mem_supp.mp hj
        (by simp [e,e'])⟩)
    · exact mem_union_left _ (mem_columns.mpr ⟨i,e⟩)
  have := hd'.trans (card_le_card hs)
  have := card_union_add_card_inter (columns Y X) (columns Y Z)
  exact ⟨by omega,disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))⟩

lemma half_bound (hd : Far D (4*g)) (hg : 0 < g) (hL : 2 ≤ L)
    (hn : Fintype.card J = L * (2*g)) (Y : I → J → K) :
    (words D g Y).card ≤ L := by
  by_cases hp : (words D g Y).card ≤ 1
  · omega
  obtain ⟨X,hx,Z,hz,ne⟩ := one_lt_card.mp (lt_of_not_ge hp)
  have ht : ∀ W ∈ words D g Y, (columns Y W).card = 2*g := by
    intro W hw
    by_cases e : W = X
    · rw [e]; exact (half_pair hd hx hz ne).1
    exact (half_pair hd hw hx e).1
  have hdis : (↑(words D g Y) : Set _).PairwiseDisjoint (columns Y) :=
    fun _ ha _ hb ne => (half_pair hd ha hb ne).2
  have hu := card_le_univ ((words D g Y).biUnion (columns Y))
  rw [card_biUnion hdis,sum_congr rfl ht,hn] at hu
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2*g by omega)
  simpa using hu

/-- Parity on the underlying word, with each symbol repeated twice the radius parameter. -/
def parityCode (K : Type) [Field K] (L g : ℕ) :
    Submodule K (Fin L × Fin (2*g) → K) where
  carrier := {x | (∀ j k k', x (j,k) = x (j,k')) ∧ (∀ k, ∑ j, x (j,k) = 0)}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
    exact ⟨fun j k k' => by simp [hx j k k',hy j k k'],
      fun k => by simp [sum_add_distrib,hx',hy']⟩
  smul_mem' := by
    rintro a x ⟨hx,hx'⟩
    exact ⟨fun j k k' => by simp [hx j k k'],
      fun k => by simp [← mul_sum,hx']⟩

omit [Fintype K] in
lemma parity_far : Far (parityCode K L g) (4*g) := by
  intro x hx ne
  obtain ⟨hx,hp⟩ := hx
  obtain ⟨j,k,hj⟩ : ∃ j k, x (j,k) ≠ 0 := by
    by_contra! zero
    exact ne (funext fun u => zero u.1 u.2)
  obtain ⟨i,ne,hI⟩ : ∃ i, i ≠ j ∧ x (i,k) ≠ 0 := by
    by_contra! all
    have he := hp k
    rw [sum_eq_single j (fun i _ hi => all i hi) (by simp)] at he
    exact hj he
  have hs : ({i,j} : Finset (Fin L)) ×ˢ (univ : Finset (Fin (2*g))) ⊆ supp x := by
    rintro ⟨u,v⟩ h
    have hm : u ∈ ({i,j} : Finset (Fin L)) := (mem_product.mp h).1
    rw [mem_supp,hx u v k]
    rcases mem_insert.mp hm with e|e
    · exact e.symm ▸ hI
    · rw [mem_singleton.mp e]; exact hj
  have := card_le_card hs
  rw [card_product,card_univ,Fintype.card_fin] at this
  have he : ({i,j} : Finset (Fin L)).card = 2 := by simp [ne]
  rw [he] at this
  omega

lemma parity_peak [Nonempty I] (hg : 0 < g) (hL : 2 ≤ L) :
    Peak (parityCode K L g) g I L := by
  refine ⟨half_bound parity_far hg hL (by simp),?_⟩
  let j : Fin L := ⟨0,by omega⟩
  let e : Fin L → Fin L × Fin (2*g) → K := fun i u => if u.1 = i then 1 else 0
  let Y : I → Fin L × Fin (2*g) → K := fun _ => e j
  let f : Fin L → I → Fin L × Fin (2*g) → K := fun i _ => e j - e i
  refine ⟨Y,?_⟩
  conv_lhs => rw [← Fintype.card_fin L,← card_univ]
  apply card_le_card_of_injOn f
  · intro i _
    refine mem_words.mpr ⟨fun _ => ⟨fun _ _ _ => rfl,?_⟩,?_⟩
    · intro k
      simp [f,e,sum_sub_distrib]
    have hs : columns Y (f i) ⊆ ({i} : Finset (Fin L)) ×ˢ (univ : Finset (Fin (2*g))) := by
      rintro ⟨a,b⟩ h
      obtain ⟨r,hr⟩ := mem_columns.mp h
      by_contra hn
      have hne : a ≠ i := Ne.symm (by simpa using hn)
      exact hr (by simp [f,e,Y,hne])
    simpa [card_product] using card_le_card hs
  intro i _ l _ eq
  obtain ⟨r⟩ := ‹Nonempty I›
  let k : Fin (2*g) := ⟨0,by omega⟩
  have he := congrFun (congrFun eq r) (i,k)
  by_contra ne
  simp [f,e,ne] at he

/-- Auxiliary code in Theorem 8. The same code realizes the prescribed
scalar and interleaved maxima. -/
theorem parity (K I : Type) [Field K] [Fintype K] [Fintype I] [Nonempty I]
    {g L : ℕ} (hg : 0 < g) (hL : 2 ≤ L) :
    ∃ D : Submodule K (Fin L × Fin (2*g) → K),
      Far D (3*g) ∧ Peak D g Unit L ∧ Peak D g I L := by
  refine ⟨parityCode K L g,?_,parity_peak hg hL,parity_peak hg hL⟩
  exact fun x hx ne => le_trans (by omega) (parity_far x hx ne)

end
end Interleaved.Threshold
