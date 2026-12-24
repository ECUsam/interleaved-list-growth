import Interleaved.DecoderSyndrome

/-!
# Finishing from a heavy projected error

Each projection of weight above the gap promises a valid bounded-distance
query on every original row. The same routine with radius zero also solves
the check equations on a prescribed set of at most twice the gap.
-/

namespace Interleaved.Decoder
open Finset Plane
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000

variable {K I J V : Type*} [Field K] [Fintype K] [Fintype I] [Fintype J]
  [AddCommGroup V] [Module K V] {H : (J → K) →ₗ[K] V}
  {C : Finset (J → K)} {g L : ℕ} {O : Oracle J K} {z : J → K}
  {T : Finset J} {r : ℕ} {Y R : I → J → K} {q : (I → J → K) → J → K}

structure Valid (H : (J → K) →ₗ[K] V) (Y : I → J → K) (g b : ℕ)
    (u : Result (I → J → K)) : Prop where
  correct : ∀ R, R ∈ u.out ↔ R ∈ ball H (H ∘ Y) g
  full : u.fullCalls ≤ 1
  bounded : u.boundedCalls ≤ b

def finish (O : Oracle J K) (Y : I → J → K) (g : ℕ) (T : Finset J) (r : ℕ) :=
  (Fintype.piFinset (fun i => boundedErr O (Y i) T r)).filter fun R => (joint R).card ≤ 2*g

theorem finish_iff (S : LinearSpec O C H g L) (hr : 2*r + T.card < 3*g) :
    R ∈ finish O Y g T r ↔ R ∈ ball H (H ∘ Y) g ∧
      ∀ i, (T ∪ supp (R i)).card ≤ T.card + r := by
  rw [finish,mem_filter,Fintype.mem_piFinset,mem_ball]
  simp only [bounded_iff S hr,forall_and,Function.comp_apply]
  tauto

def heavy (O : Oracle J K) (g : ℕ) (z : J → K) :=
  (fullErr O z).filter fun e => g < (supp e).card

def complete (O : Oracle J K) (Y : I → J → K) (g : ℕ) (z : J → K)
    (q : (I → J → K) → J → K) : Result (I → J → K) :=
  let E := heavy O g z
  ⟨E.biUnion (fun e => (finish O Y g (supp e) (2*g - (supp e).card)).filter
      (fun R => q R = e)), 1, E.card * Fintype.card I⟩

theorem complete_iff (S : LinearSpec O C H g L) (hq : Projection H Y g z q) :
    R ∈ (complete O Y g z q).out ↔ R ∈ ball H (H ∘ Y) g ∧ g < (supp (q R)).card := by
  have ok (e : J → K) (he : e ∈ heavy O g z) :
      2 * (2*g - (supp e).card) + (supp e).card < 3*g := by
    obtain ⟨h,hg⟩ := mem_filter.mp he
    have := ((full_iff S).mp h).2
    omega
  simp only [complete,mem_biUnion,mem_filter]
  constructor
  · rintro ⟨e,he,hf,hq'⟩
    rw [hq']
    exact ⟨((finish_iff S (ok e he)).mp hf).1,(mem_filter.mp he).2⟩
  · rintro ⟨hR,hg⟩
    obtain ⟨h,s⟩ := hq R hR
    have hb := (mem_ball.mp hR).2
    have ht := (card_le_card s).trans hb
    have he : q R ∈ heavy O g z := mem_filter.mpr ⟨(full_iff S).mpr ⟨h,ht⟩,hg⟩
    refine ⟨q R,he,(finish_iff S (ok _ he)).mpr ⟨hR,?_⟩,rfl⟩
    intro i
    rw [Nat.add_sub_of_le ht]
    exact (card_le_card (union_subset s (row_sub R i))).trans hb

omit [Fintype K] in
theorem complete_cost (S : LinearSpec O C H g L) (Y : I → J → K) (z : J → K)
    (q : (I → J → K) → J → K) :
    (complete O Y g z q).boundedCalls ≤ L * Fintype.card I := by
  apply Nat.mul_le_mul_right
  exact (card_filter_le _ _).trans (full_size S z)

theorem missing (S : LinearSpec O C H g L) (hq : Projection H Y g z q)
    (hm : low O g z = ∅) :
    Valid H Y g (L * Fintype.card I) (complete O Y g z q) := by
  refine ⟨?_,le_rfl,complete_cost S Y z q⟩
  intro R
  rw [complete_iff S hq]
  exact and_iff_left_of_imp fun h => lt_of_not_ge fun he =>
    (notMem_empty _ (hm ▸ (low_iff S).mpr ⟨(hq R h).1,he⟩ : q R ∈ (∅ : Finset (J → K))))

end
end Interleaved.Decoder
