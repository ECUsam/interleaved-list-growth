import Interleaved.Minimum
import Interleaved.Embedding
import Interleaved.PlaneCopy

/-! The two branches of the list-size spectrum. -/
namespace Interleaved.Threshold
open Finset Plane
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
variable {K I J : Type} [Field K] [Fintype J] [Fintype I] [Fintype K]
  {C : Submodule K (J → K)} {g L P : ℕ}

def Attainable (K I : Type) [Field K] [Fintype K] [Fintype I] (g L P : ℕ) : Prop :=
  ∃ (J : Type) (_inst : Fintype J) (C : Submodule K (J → K)),
    Exact C (3*g) ∧ Peak C g Unit L ∧ Peak C g I P

def spectrum (q g L P : ℕ) :=
  (min q 3 ≤ L ∧ P = max L 3) ∨
  (Repeat.target q g ≤ L ∧ L < (q+1).choose 2 ∧ P = (q+1).choose 2)

def increment (q g : ℕ) := q - 1 - if q = 3 ∧ 2 ∣ g then 1 else 0

lemma gap_identity {q : ℕ} (hq : 2 ≤ q) (g : ℕ) :
    Repeat.target q g + increment q g = (q+1).choose 2 ∧
    0 < increment q g ∧ 2 ≤ Repeat.target q g := by
  have h : 1 ≤ q.choose 2 := by
    rw [Nat.choose_two_right]
    have : 2 ≤ q*(q-1) := by
      simpa using Nat.mul_le_mul hq (show 1 ≤ q-1 by omega)
    omega
  unfold Repeat.target increment
  rw [show (q+1).choose 2 = q + q.choose 2 by rw [Nat.choose_succ_succ q 1,Nat.choose_one_right]]
  split <;> omega

theorem necessary [Nontrivial I] (hg : 0 < g) (h : Attainable K I g L P) :
    spectrum (Fintype.card K) g L P := by
  obtain ⟨J,_,C,hd,hl,hp⟩ := h
  by_cases lt : L < P
  · obtain ⟨hc,he⟩ := larger hg hd.1 hl hp lt
    exact Or.inr ⟨copy_lower hg hl ((plane_iff_copy hg hd.1).mp hc),lt.trans_eq he,he⟩
  · have := copy_scalar hl hp
    have := width_min hg hd hp
    exact Or.inl ⟨scalar_min hg hd hl,by omega⟩

theorem gap_upper [Nontrivial I] (hg : 0 < g) (h : Attainable K I g L P) :
    P - L ≤ increment (Fintype.card K) g := by
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
  have := gap_identity hq g
  rcases necessary hg h with ⟨_,_⟩|⟨_,_,_⟩ <;> omega

end
end Interleaved.Threshold
