import Interleaved.DecoderPlane
import Interleaved.DecoderNoPair

/-!
# Theorem 10: one full call for a linear code at distance 3g

This variant probes the given rows directly in place of extracting a basis.
A good pair leads to a scan of their projective plane. Supports from that
plane are solved using zero-radius erasure calls. These choices give the
explicit bound B + 8BL. Only oracle queries are counted. The theorem makes
no machine-time assertion about arithmetic or field enumeration.
-/

namespace Interleaved.Decoder
open Finset Plane
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000

variable {K I J V : Type*} [Field K] [Fintype K] [Fintype I] [Fintype J]
  [AddCommGroup V] [Module K V] {H : (J → K) →ₗ[K] V}
  {C : Finset (J → K)} {g L : ℕ} {O : Oracle J K} {Y E : I → J → K}

def allLow (O : Oracle J K) (Y E : I → J → K) (g : ℕ) : Result (I → J → K) :=
  if hp : (opposite E g).Nonempty then planeSolve O Y g hp.choose.1 hp.choose.2
  else noPair O Y E g

theorem allLow_valid (S : LinearSpec O C H g L) (he : ∀ i, E i ∈ low O g (Y i)) :
    Valid H Y g (8*L * Fintype.card I) (allLow O Y E g) := by
  unfold allLow
  split
  · rename_i h
    obtain ⟨hp,hd⟩ := mem_filter.mp h.choose_spec
    obtain ⟨hi,hj⟩ := mem_product.mp hp
    exact planeSolve_valid S _ _ (he _) (he _) (mem_filter.mp hi).2 (mem_filter.mp hj).2 hd
  · rename_i h
    have u := noPair_valid S he h
    exact ⟨u.correct,u.full,u.bounded.trans (Nat.mul_le_mul_right _ (by omega))⟩

local instance : Inhabited (J → K) := ⟨0⟩

def criticalErrors (O : Oracle J K) (Y : I → J → K) (g : ℕ) : Result (I → J → K) :=
  let t := scan (fun i => low O g (Y i)) univ.toList
  charge t.calls (match t.stop with
    | some i => complete O Y g (Y i) (fun R => R i)
    | none => allLow O Y t.answer g)

theorem criticalErrors_valid (S : LinearSpec O C H g L) (Y : I → J → K) :
    Valid H Y g (Fintype.card I + 8*L * Fintype.card I) (criticalErrors O Y g) := by
  let Q := fun i => low O g (Y i)
  let t := scan Q univ.toList
  have ok : ScanValid Q univ.toList t := scan_valid _ _ (nodup_toList _)
  have hB : t.calls ≤ Fintype.card I := by simpa using ok.length
  have hs := ok.first
  change Valid H Y g _ (charge t.calls (match t.stop with
    | some i => complete O Y g (Y i) (fun R => R i)
    | none => allLow O Y t.answer g))
  cases h : t.stop with
  | none =>
    rw [h] at hs
    have he (i : I) : t.answer i ∈ low O g (Y i) := ok.hit i (hs i (by simp))
    exact (allLow_valid S he).charge_le (Nat.add_le_add_right hB _)
  | some i =>
    rw [h] at hs
    exact (missing S (row_projection H Y g i) hs).charge_le
      (Nat.add_le_add hB (Nat.mul_le_mul_right _ (by omega)))

def critical (O : Oracle J K) (Y : I → J → K) (g : ℕ) : Result (I → J → K) :=
  let u := criticalErrors O Y g
  ⟨u.out.image (fun R => Y-R),u.fullCalls,u.boundedCalls⟩

omit [Fintype K] [Fintype I] in
lemma error_columns (Y X : I → J → K) : joint (Y-X) = columns Y X := by
  ext j
  rw [mem_joint]
  simp only [columns,mem_filter,mem_univ,true_and,Pi.sub_apply,sub_ne_zero,ne_comm]

/-- Exact output list and explicit query budgets in the word-oracle model.
All full queries use radius 2g. All bounded queries are made within their
promise by the proofs of the respective branches. -/
theorem critical_correct (S : LinearSpec O C H g L) (Y : I → J → K) :
    let u := critical O Y g
    (∀ X, X ∈ u.out ↔ (∀ i, X i ∈ C) ∧ (columns Y X).card ≤ 2*g) ∧
    u.fullCalls ≤ 1 ∧ u.boundedCalls ≤ Fintype.card I + 8*L * Fintype.card I := by
  have h := criticalErrors_valid S Y
  refine ⟨?_,h.full,h.bounded⟩
  intro X
  have hsub : X ∈ (critical O Y g).out ↔ Y-X ∈ (criticalErrors O Y g).out := by
    simp only [critical,mem_image]
    constructor
    · rintro ⟨R,hr,rfl⟩
      simpa
    · intro hr
      exact ⟨Y-X,hr,sub_sub_cancel _ _⟩
  rw [hsub,h.correct,mem_ball,error_columns]
  simp only [Pi.sub_apply,map_sub,Function.comp_apply,sub_eq_self,S.code]

end
end Interleaved.Decoder
