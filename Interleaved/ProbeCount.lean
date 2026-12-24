import Interleaved.Probes
import Mathlib.Data.Nat.Choose.Basic

/-! A scalar-list certificate for the cost of scanning directions. -/
namespace Interleaved.Plane
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
variable {K I J V : Type*} [Field K] [Fintype J] [AddCommGroup V] [Module K V]
variable {H : (J → K) →ₗ[K] V} {g L : ℕ}

theorem probe_count [Fintype K] (s : I → V) (i j : I) (e f : J → K)
    (hi : H e = s i) (hj : H f = s j) (ei : (supp e).card = g) (fj : (supp f).card = g)
    (hd : Disjoint (supp e) (supp f)) (hg : 0 < g) (hD : Dist H g) (hL : Scalar H g L)
    (A : Finset (Option K)) (e' : Option K → J → K)
    (hA : ∀ a ∈ A, H (e' a) = dir K (s i) (s j) a ∧ (supp (e' a)).card ≤ g)
    (h0 : some 0 ∈ A) (h1 : none ∈ A) :
    (A.card-1).choose 2 + 1 ≤ L := by
  have ez := hD.low hg (show H (e' (some 0)) = H e by simp [(hA _ h0).1,dir,hi])
    (hA _ h0).2 ei.le
  have et := hD.low hg (show H (e' none) = H f by simp [(hA _ h1).1,dir,hj]) (hA _ h1).2 fj.le
  obtain ⟨hw,hdis⟩ := probe_blocks hg hD hA h0 h1 (by rw [ez,ei]) (by rw [et,fj])
    (by rw [ez,et]; exact hd)
  let B := A.erase none
  let T := univ.filter fun x => H x = s j ∧ (supp x).card ≤ 2*g
  let used (x : J → K) := A.filter fun a => supp (e' a) ⊆ supp x
  have single : used f = {none} := by
    ext a
    rw [mem_singleton]
    constructor
    · intro h
      obtain ⟨ha,hsub⟩ := mem_filter.mp h
      by_contra ne
      obtain ⟨k,hk⟩ := card_pos.mp (by rw [hw a ha]; exact hg : 0 < (supp (e' a)).card)
      exact disjoint_left.mp (hdis a ha none h1 ne) hk (by rw [et];exact hsub hk)
    · rintro rfl
      exact mem_filter.mpr ⟨h1,by rw [et]⟩
  have pairs : B.powersetCard 2 ⊆ T.image used := by
    intro p hp
    obtain ⟨sub,hc⟩ := mem_powersetCard.mp hp
    obtain ⟨a,b,ne,rfl⟩ := card_eq_two.mp hc
    obtain ⟨na,ha⟩ := mem_erase.mp (sub (mem_insert_self a _))
    obtain ⟨nb,hb⟩ := mem_erase.mp (sub (mem_insert_of_mem (mem_singleton_self b)))
    cases a with
    | none => exact (na rfl).elim
    | some a =>
      cases b with
      | none => exact (nb rfl).elim
      | some b =>
        have hab : a-b ≠ 0 := sub_ne_zero.mpr fun h => ne (congrArg some h)
        let x := (a-b)⁻¹ • (e' (some a) - e' (some b))
        have hu : supp x = supp (e' (some a)) ∪ supp (e' (some b)) := by
          unfold x
          rw [supp_smul_eq (inv_ne_zero hab),sub_eq_add_neg]
          have he : supp (-e' (some b)) = supp (e' (some b)) := by ext; simp
          rw [block_union (by rw [he]; exact hdis _ ha _ hb ne),he]
        refine mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,?_,?_⟩,?_⟩
        · unfold x
          rw [map_smul,map_sub,(hA _ ha).1,(hA _ hb).1]
          simp only [dir, add_sub_add_left_eq_sub,← sub_smul,inv_smul_smul₀ hab]
        · rw [hu,card_union_of_disjoint (hdis _ ha _ hb ne),hw _ ha,hw _ hb,two_mul]
        · ext c
          rw [mem_insert,mem_singleton]
          constructor
          · intro hv
            obtain ⟨hc,hsub⟩ := mem_filter.mp hv
            obtain ⟨k,hk⟩ := card_pos.mp (by rw [hw _ hc];exact hg : 0 < (supp (e' c)).card)
            rw [hu] at hsub
            rcases mem_union.mp (hsub hk) with h|h
            · exact Or.inl (by_contra fun n => disjoint_left.mp (hdis _ hc _ ha n) hk h)
            · exact Or.inr (by_contra fun n => disjoint_left.mp (hdis _ hc _ hb n) hk h)
          · rintro (rfl|rfl)
            · exact mem_filter.mpr ⟨ha,by rw [hu];exact subset_union_left⟩
            · exact mem_filter.mpr ⟨hb,by rw [hu];exact subset_union_right⟩
  have hsub : insert {none} (B.powersetCard 2) ⊆ T.image used :=
    insert_subset (mem_image.mpr ⟨f,mem_filter.mpr ⟨mem_univ _,hj,by omega⟩,single⟩) pairs
  have h := (card_le_card hsub).trans (card_image_le.trans (hL (s j)))
  rw [card_insert_of_notMem (by simp),card_powersetCard,show B.card = A.card - 1 from
    card_erase_of_mem h1] at h
  exact h

end
end Interleaved.Plane
