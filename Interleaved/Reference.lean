import Interleaved.DecoderThreshold
import Interleaved.Centers

/-! Finite reference oracles witness the query model. Their internal cost
is outside the query count. Optimized oracles may satisfy the same Spec. -/
namespace Interleaved.Decoder
open Finset Plane Threshold
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

variable {I J A K : Type} [Fintype J] [Fintype I] {d g L : ℕ}

def reference (C : Finset (J → A)) (d g : ℕ) : Oracle J A where
  full z := C.filter fun x => (errors z x).card + g ≤ d
  bounded z T r := C.filter fun x => (T ∪ errors z x).card ≤ T.card + r

theorem reference_spec {C : Finset (J → A)} (hg : 0 < g)
    (hd : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ (errors x y).card)
    (hl : ∀ z, (C.filter fun x => (errors z x).card + g ≤ d).card ≤ L) :
    Spec (reference C d g) C d g L :=
  ⟨hg,hd,fun _ _ => mem_filter,hl,fun _ _ _ _ _ => mem_filter⟩

variable [Field K] [Fintype K] {C : Submodule K (J → K)}

def alphabetCode (C : Submodule K (J → K)) := univ.filter fun x => x ∈ C

theorem linear_reference (hg : 0 < g) (hd : Far C (3*g)) (hl : Peak C g Unit L) :
    LinearSpec (reference (alphabetCode C) (3*g) g) (alphabetCode C) C.mkQ g L := by
  have mem (x : J → K) : x ∈ alphabetCode C ↔ x ∈ C := by simp [alphabetCode]
  refine ⟨reference_spec hg ?_ ?_,fun x => by simp [mem]⟩
  · intro x hx y hy ne
    have h := hd (y-x) (C.sub_mem ((mem y).mp hy) ((mem x).mp hx)) (sub_ne_zero.mpr ne.symm)
    rwa [show supp (y-x) = errors x y by ext; simp [errors,sub_ne_zero]] at h
  · intro z
    apply le_trans _ (hl.1 fun _ => z)
    rw [scalar_word]
    apply card_le_card
    intro x hx
    obtain ⟨ha,h⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_univ _,(mem x).mp ha,by omega⟩

theorem decode_at_threshold (hg : 0 < g) (hd : Far C (3*g)) (hl : Peak C g Unit L)
    (Y : I → J → K) :
    let r := critical (reference (alphabetCode C) (3*g) g) Y g
    r.out = words C g Y ∧ r.fullCalls ≤ 1 ∧
      r.boundedCalls ≤ Fintype.card I + 8*L*Fintype.card I := by
  obtain ⟨h,h₁,h₂⟩ := critical_correct (linear_reference hg hd hl) Y
  refine ⟨?_,h₁,h₂⟩
  ext X
  simpa only [mem_words,alphabetCode,mem_filter,mem_univ,true_and] using h X

end
end Interleaved.Decoder
