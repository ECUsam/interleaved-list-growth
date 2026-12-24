import Interleaved.Spectrum
import Interleaved.Join
import Interleaved.Parity
import Interleaved.RepeatCode

/-! Theorem 8. The length and dimension may vary. The field and row type are fixed. -/
namespace Interleaved.Threshold
open Finset Plane
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
variable {K I J : Type} [Field K] [Fintype J] [Fintype I] [Fintype K]
  {C : Submodule K (J → K)} {g L P : ℕ}

theorem sufficient [Nontrivial I] (hg : 0 < g) (h : spectrum (Fintype.card K) g L P) :
    Attainable K I g L P := by
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
  have ht := gap_identity hq g
  have hL : 2 ≤ L := by
    rcases h with ⟨h,_⟩|⟨h,_⟩ <;> omega
  obtain ⟨D,hd,hl,hp⟩ := parity K I hg hL
  rcases h with ⟨h,rfl⟩|⟨h,lt,rfl⟩
  · have he := constant_exact K g
    have hx := constant_peak K Unit hg
    have hy := constant_peak K I hg
    simp only [Fintype.card_fun,Fintype.card_unit,pow_one] at hx
    rw [min_eq_right many_symbols] at hy
    refine ⟨_,inferInstance,_,join_exact he hd,?_,?_⟩
    · simpa only [max_eq_right h] using join_peak hg he.1 hd hx hl
    · simpa only [max_comm 3 L] using join_peak hg he.1 hd hy hp
  · obtain ⟨C,hc,hs,copy⟩ := hamming_code K hg
    have he := copy_exact hg hc copy
    have plane := (plane_iff_copy hg hc).mpr copy
    obtain ⟨n,hn⟩ := peak_exists C g I
    have eq := classification hg hc hs hn
    rw [ite_eq_left plane,max_eq_right (h.trans lt.le)] at eq
    subst n
    refine ⟨_,inferInstance,_,join_exact he hd,?_,?_⟩
    · simpa only [max_eq_right h] using join_peak hg hc hd hs hl
    · simpa only [max_eq_left lt.le] using join_peak hg hc hd hn hp

theorem attainable_iff [Nontrivial I] (hg : 0 < g) :
    Attainable K I g L P ↔
    (min (Fintype.card K) 3 ≤ L ∧ P = max L 3) ∨
    (Repeat.target (Fintype.card K) g ≤ L ∧ L < (Fintype.card K + 1).choose 2 ∧
      P = (Fintype.card K + 1).choose 2) :=
  ⟨necessary hg,sufficient hg⟩

theorem largest_increase (K I : Type) [Field K] [Fintype K] [Fintype I] [Nontrivial I]
    (hg : 0 < g) :
    (∀ L P, Attainable K I g L P → P-L ≤ increment (Fintype.card K) g) ∧
    ∃ L P, Attainable K I g L P ∧ P-L = increment (Fintype.card K) g := by
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
  have ht := gap_identity hq g
  refine ⟨fun _ _ => gap_upper hg,Repeat.target (Fintype.card K) g,
    (Fintype.card K+1).choose 2,sufficient hg (Or.inr ⟨le_rfl,by omega,rfl⟩),by omega⟩

end
end Interleaved.Threshold
