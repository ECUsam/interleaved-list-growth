import Interleaved.Copy
import Interleaved.Repeat

/-! Transport an arbitrary received word into a scaled and padded copy.
The word can vary within each block. This matters in the ternary case. -/
namespace Interleaved.Threshold
open Finset Plane
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
variable {K I J : Type} [Field K] [Fintype J] [Fintype I] [Fintype K]
  {C : Submodule K (J → K)} {g L P : ℕ}

theorem copy_lower (hg : 0 < g) (hl : Peak C g Unit L) (hc : Copy C g) :
    Repeat.target (Fintype.card K) g ≤ L := by
  obtain ⟨e,hw,hd,hc⟩ := hc
  obtain ⟨z,hz⟩ := Repeat.attained (Hamming.perfect (K := K)) hg
  let b (i : Option K) : Fin g ≃ ↥(supp (e i)) :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,hw])).symm
  let u (p : Option K × Fin g) := (b p.1 p.2).val
  have onB (p : Option K × Fin g) : u p ∈ supp (e p.1) := (b p.1 p.2).property
  have hi : Function.Injective u := by
    rintro ⟨i,l⟩ ⟨j,m⟩ he
    have hij : i = j := by
      by_contra ne
      exact disjoint_left.mp (hd i j ne) (onB (i,l)) (he.symm ▸ onB (j,m))
    subst j
    exact congrArg (fun t => (i,t)) ((b i).injective (Subtype.ext he))
  let X (x : Option K → K) := ∑ i, x i • e i
  let w (p : Option K × Fin g) := z p * e p.1 (u p)
  let y := Function.extend u w (0 : J → K)
  have hx (x : Option K → K) (p : Option K × Fin g) :
      X x (u p) = x p.1 * e p.1 (u p) := by
    unfold X
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rw [sum_eq_single_of_mem p.1 (mem_univ _)]
    · intro i _ ne
      have h0 : e i (u p) = 0 := by simpa using disjoint_left.mp (hd p.1 i ne.symm) (onB p)
      simp [h0]
  have inj : Function.Injective X := by
    intro x r he
    funext i
    let p := (i,(⟨0,hg⟩ : Fin g))
    have h := congrFun he (u p)
    rw [hx,hx] at h
    exact mul_right_cancel₀ (mem_supp.mp (onB p)) h
  have hs (x : Option K → K) : errors y (X x) ⊆ (errors z (Repeat.rep g x)).image u := by
    intro j hj
    have h := Repeat.bad.mp hj
    by_cases hem : ∃ p, u p = j
    · obtain ⟨p,rfl⟩ := hem
      refine mem_image.mpr ⟨p,Repeat.bad.mpr ?_,rfl⟩
      intro eq
      apply h
      rw [hx, show y (u p) = w p from hi.extend_apply w 0 p]
      change x p.1 = z p at eq
      rw [eq]
    · have hzj : y j = 0 := Function.extend_apply' w (0 : J → K) j hem
      have he (i : Option K) : e i j = 0 := by
        by_contra ne
        let t : ↥(supp (e i)) := ⟨j,mem_supp.mpr ne⟩
        exact hem ⟨(i,(b i).symm t),congrArg Subtype.val ((b i).apply_symm_apply t)⟩
      exact (h (by simp [X,hzj,he])).elim
  apply le_trans _ (hl.1 (fun _ => y))
  rw [scalar_word, ← hz, ← card_image_of_injective _ inj]
  apply card_le_card
  intro v hv
  obtain ⟨x,hx',rfl⟩ := mem_image.mp hv
  obtain ⟨hx',he⟩ := mem_filter.mp hx'
  exact mem_filter.mpr ⟨mem_univ _,hc x hx',(card_le_card (hs x)).trans (card_image_le.trans he)⟩

end
end Interleaved.Threshold
