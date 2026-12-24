import Interleaved.PlaneBase

/-! Successful probes in a partial projective line. -/

namespace Interleaved.Plane
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
variable {K I J V : Type*} [Field K] [Fintype J] [AddCommGroup V] [Module K V]
variable {H : (J → K) →ₗ[K] V} {g L : ℕ}

lemma block_union {e f : J → K} (hdj : Disjoint (supp e) (supp f)) :
    supp (e+f) = supp e ∪ supp f := by
  apply Subset.antisymm (supp_add _ _)
  intro j hj
  rw [mem_supp,Pi.add_apply]
  rcases mem_union.mp hj with h|h
  · have hz : f j = 0 := by simpa using disjoint_left.mp hdj h
    simpa [hz] using mem_supp.mp h
  · have hz : e j = 0 := by simpa using disjoint_left.mp hdj.symm h
    simpa [hz] using mem_supp.mp h

lemma probe_indep {e f : J → K} (hg : 0 < g) (hd : Dist H g)
    (hs : (supp e).card = g) (ht : (supp f).card = g)
    (hdj : Disjoint (supp e) (supp f)) : Indep (H e) (H f) K := by
  intro a b he
  have h : a • e + b • f = 0 := by
    by_contra ne
    have lo := hd _ (by simpa using he) ne
    have hi := (card_le_card ((supp_add (a • e) (b • f)).trans
      (union_subset_union (supp_smul a e) (supp_smul b f)))).trans (card_union_le _ _)
    omega
  have hu := block_union (Disjoint.mono (supp_smul a e) (supp_smul b f) hdj)
  rw [h,supp_zero] at hu
  obtain ⟨ha,hb⟩ := union_eq_empty.mp hu.symm
  constructor
  · by_contra ne
    rw [supp_smul_eq ne] at ha
    rw [ha,card_empty] at hs
    omega
  · by_contra ne
    rw [supp_smul_eq ne] at hb
    rw [hb,card_empty] at ht
    omega

private lemma third_block {e f u : J → K} {a : K} (hg : 0 < g) (hd : Dist H g)
    (hs : (supp e).card = g) (ht : (supp f).card = g)
    (hdj : Disjoint (supp e) (supp f)) (ha : a ≠ 0)
    (hv : H u = H e + a • H f) (hu : (supp u).card ≤ g) :
    (supp u).card = g ∧ Disjoint (supp e) (supp u) ∧ Disjoint (supp f) (supp u) := by
  have he : supp (e + a • f) = supp e ∪ supp f := by
    rw [block_union (hdj.mono_right (supp_smul a f)), supp_smul_eq ha]
  have hc : (supp e ∪ supp f).card = 2*g := by rw [card_union_of_disjoint hdj,hs,ht,two_mul]
  have ne : e + a • f ≠ u := by
    intro eq
    rw [eq] at he
    rw [he,hc] at hu
    omega
  have hh := hd.full (by simpa using hv.symm) ne he.subset hc.le hu
  exact ⟨hh.1,disjoint_union_left.mp hh.2.2.2⟩

lemma probe_blocks {s t : V} {A : Finset (Option K)} {e : Option K → J → K}
    (hg : 0 < g) (hd : Dist H g)
    (hA : ∀ a ∈ A, H (e a) = dir K s t a ∧ (supp (e a)).card ≤ g)
    (h0 : some 0 ∈ A) (h1 : none ∈ A) (hs : (supp (e (some 0))).card = g)
    (ht : (supp (e none)).card = g) (hdj : Disjoint (supp (e (some 0))) (supp (e none))) :
    (∀ i ∈ A, (supp (e i)).card = g) ∧
    ∀ i ∈ A, ∀ j ∈ A, i ≠ j → Disjoint (supp (e i)) (supp (e j)) := by
  have hf (a : K) (ha : some a ∈ A) : (supp (e (some a))).card = g ∧
      Disjoint (supp (e (some a))) (supp (e none)) := by
    by_cases az : a = 0
    · subst a; exact ⟨hs,hdj⟩
    have h := third_block hg hd hs ht hdj az
      (by simp [(hA _ h0).1,(hA _ h1).1,(hA _ ha).1,dir]) (hA _ ha).2
    exact ⟨h.1,h.2.2.symm⟩
  constructor
  · rintro (_|a) ha
    · exact ht
    · exact (hf a ha).1
  rintro (_|a) ha (_|b) hb ne
  · exact (ne rfl).elim
  · exact (hf b hb).2.symm
  · exact (hf a ha).2
  · have h := hf a ha
    have hba : b-a ≠ 0 := sub_ne_zero.mpr fun he => ne (congrArg some he.symm)
    exact (third_block hg hd h.1 ht h.2 hba (by
      rw [(hA _ hb).1,(hA _ ha).1,(hA _ h1).1]
      simp only [dir,sub_smul,add_assoc,add_sub_cancel]) (hA _ hb).2).2.1

end
end Interleaved.Plane
