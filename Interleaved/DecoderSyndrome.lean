import Interleaved.DecoderScan
import Interleaved.PlaneBase

/-!
# Scalar calls at distance three times the gap

The linear decoder keeps the received rows. All queries are made to the
word oracle of Theorem 9, with errors recovered by subtraction. Syndromes
are used in the proof and are not a separate oracle.
-/

namespace Interleaved.Decoder
open Finset Plane
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000

variable {K I J V : Type*} [Field K] [Fintype K] [Fintype J] [AddCommGroup V] [Module K V]
  {H : (J → K) →ₗ[K] V} {C : Finset (J → K)} {g L : ℕ} {O : Oracle J K}
  {z e : J → K} {T : Finset J} {r : ℕ}

/-- All assumptions for the linear threshold decoder. -/
structure LinearSpec (O : Oracle J K) (C : Finset (J → K))
    (H : (J → K) →ₗ[K] V) (g L : ℕ) : Prop extends Spec O C (3*g) g L where
  code : ∀ x, x ∈ C ↔ H x = 0

def toErrors (z : J → K) (U : Finset (J → K)) : Finset (J → K) :=
  U.image (fun x => z - x)

omit [Fintype K] in
lemma error_iff (z e : J → K) (U : Finset (J → K)) :
    e ∈ toErrors z U ↔ z-e ∈ U := by
  rw [toErrors,mem_image]
  constructor
  · rintro ⟨x,hx,rfl⟩
    simpa
  · intro hx
    exact ⟨z-e,hx,sub_sub_cancel _ _⟩

omit [Fintype K] in
lemma error_supp (z e : J → K) : errors z (z-e) = supp e := by
  ext i
  simp [errors,sub_eq_self]

def fullErr (O : Oracle J K) (z : J → K) := toErrors z (O.full z)

def boundedErr (O : Oracle J K) (z : J → K) (T : Finset J) (r : ℕ) :=
  toErrors z (O.bounded z T r)

def low (O : Oracle J K) (g : ℕ) (z : J → K) := boundedErr O z ∅ g

omit [Fintype K] in
theorem full_iff (S : LinearSpec O C H g L) :
    e ∈ fullErr O z ↔ H e = H z ∧ (supp e).card ≤ 2*g := by
  rw [fullErr,error_iff,S.full,S.code,map_sub,sub_eq_zero,error_supp]
  exact and_congr eq_comm (by omega)

omit [Fintype K] in
theorem full_size (S : LinearSpec O C H g L) (z : J → K) : (fullErr O z).card ≤ L :=
  card_image_le.trans (S.size z)

omit [Fintype K] in
theorem bounded_iff (S : LinearSpec O C H g L) (hr : 2*r + T.card < 3*g) :
    e ∈ boundedErr O z T r ↔ H e = H z ∧ (T ∪ supp e).card ≤ T.card + r := by
  rw [boundedErr,error_iff,S.bounded z T r hr,S.code,map_sub,sub_eq_zero,error_supp]
  exact and_congr eq_comm Iff.rfl

omit [Fintype K] in
theorem low_iff (S : LinearSpec O C H g L) :
    e ∈ low O g z ↔ H e = H z ∧ (supp e).card ≤ g := by
  have := S.gap
  simpa [low] using (bounded_iff (e := e) (z := z) (T := ∅) (r := g) S (by simp; omega))

omit [Fintype K] in
theorem LinearSpec.far (S : LinearSpec O C H g L) : Dist H g := by
  intro e he hne
  have hz : (0 : J → K) ∈ C := (S.code _).mpr (map_zero H)
  have h := S.dist 0 hz e ((S.code _).mpr he) (Ne.symm hne)
  simpa [errors,supp] using h

theorem LinearSpec.scalar (S : LinearSpec O C H g L) : Scalar H g L := by
  intro v
  let U := univ.filter fun e => H e = v ∧ (supp e).card ≤ 2*g
  change U.card ≤ L
  rcases U.eq_empty_or_nonempty with he|hn
  · simp [he]
  obtain ⟨z,hz⟩ := hn
  apply le_trans _ (full_size S z)
  apply card_le_card
  intro e he
  obtain ⟨he',he''⟩ := (mem_filter.mp he).2
  exact (full_iff S).mpr ⟨he'.trans (mem_filter.mp hz).2.1.symm,he''⟩

variable [Fintype I] {Y R : I → J → K} {q : (I → J → K) → J → K}

/-- A valid choice of a scalar center and its corresponding error projection. -/
def Projection (H : (J → K) →ₗ[K] V) (Y : I → J → K) (g : ℕ)
    (z : J → K) (q : (I → J → K) → J → K) : Prop :=
  ∀ R ∈ ball H (H ∘ Y) g, H (q R) = H z ∧ supp (q R) ⊆ joint R

lemma row_projection (H : (J → K) →ₗ[K] V) (Y : I → J → K) (g : ℕ) (i : I) :
    Projection H Y g (Y i) (fun R => R i) :=
  fun R h => ⟨(mem_ball.mp h).1 i,row_sub R i⟩

def line (i j : I) (a : Option K) (R : I → J → K) := dir K (R i) (R j) a

omit [Fintype I] [Fintype K] [Fintype J] in
lemma line_map (H : (J → K) →ₗ[K] V) (Y : I → J → K) (i j : I) (a : Option K) :
    H (line i j a Y) = dir K ((H ∘ Y) i) ((H ∘ Y) j) a := by
  cases a <;> simp [line,dir]

lemma line_projection (H : (J → K) →ₗ[K] V) (Y : I → J → K) (g : ℕ) (i j : I)
    (a : Option K) : Projection H Y g (line i j a Y) (line i j a) := by
  intro R h
  constructor
  · rw [line_map,line_map,show H ∘ R = H ∘ Y from funext (mem_ball.mp h).1]
  · cases a with
    | none => exact row_sub R j
    | some a =>
        exact (supp_add (R i) (a • R j)).trans
          (union_subset (row_sub R i) ((supp_smul a _).trans (row_sub R j)))

end
end Interleaved.Decoder
