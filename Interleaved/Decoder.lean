import Interleaved.DecoderState

/-!
# Theorem 9: deterministic decoding of arbitrary interleavings

The algorithm takes a received array and a scalar oracle. A bounded pass is
shared by the terminal test and the selection of the first failing row. The
result records calls in the resulting query tree, without charging for local
computation. The correctness proof does not assume a nonempty list.
-/

namespace Interleaved.Decoder
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000

variable {I J A : Type*} [Fintype I] [LinearOrder I] [Fintype J]
  {C : Finset (J → A)} {d g L : ℕ} {O : Oracle J A}
  {T : Finset J} {Y p : I → J → A} {R : Finset I}

def join {α β : Type*} (B : Finset β) (q : β → Result α) (k : ℕ) : Result α :=
  ⟨B.biUnion (fun b => (q b).out), 1 + ∑ b ∈ B, (q b).fullCalls,
    k + ∑ b ∈ B, (q b).boundedCalls⟩

/-- Fuel decreases with the number of remaining rows. -/
def run (O : Oracle J A) (Y : I → J → A) (d g : ℕ) :
    ℕ → Finset I → (I → J → A) → Finset J → Result (I → J → A)
  | 0, R, p, T => leaf O Y d g R p T
  | k+1, R, p, T =>
    if h : T.card + 2*g ≤ d ∧ (failures O Y d g R T).Nonempty then
      let i := (failures O Y d g R T).min' h.2
      join (branches O d g T (Y i)) (fun b =>
        run O Y d g k (R.erase i) (Function.update p i b) (T ∪ errors (Y i) b)) R.card
    else leaf O Y d g R p T

structure Correct (C : Finset (J → A)) (Y : I → J → A) (d g L : ℕ)
    (R : Finset I) (p : I → J → A) (T : Finset J) (q : Result (I → J → A)) : Prop where
  exact_list : ∀ X, X ∈ q.out ↔ Fits C Y d g R p T X
  full : (L-1) * q.fullCalls + 1 ≤ F (L-1) ((d-T.card)/g)
  bounded : q.boundedCalls ≤ Fintype.card I * (1 + L*q.fullCalls)

theorem leaf_correct (S : Spec O C d g L) (hL : 2 ≤ L) (ht : T.card + g ≤ d)
    (he : ¬ (T.card + 2*g ≤ d ∧ (failures O Y d g R T).Nonempty)) :
    Correct C Y d g L R p T (leaf O Y d g R p T) := by
  refine ⟨fun _ => leaf_iff S ht he,?_,?_⟩
  · have hr : 1 ≤ (d-T.card)/g := by
      rw [Nat.le_div_iff_mul_le S.gap,Nat.one_mul]
      omega
    have := F_mono (c := L-1) (by omega) hr
    simpa [leaf] using this
  · simpa [leaf] using card_le_univ R

theorem run_correct (S : Spec O C d g L) (hL : 2 ≤ L) (k : ℕ) (hk : R.card ≤ k)
    (ht : T.card + g ≤ d) : Correct C Y d g L R p T (run O Y d g k R p T) := by
  induction k generalizing R p T with
  | zero =>
    rw [run]
    apply leaf_correct S hL ht
    rintro ⟨_,i,hi⟩
    have := card_pos.mpr (show R.Nonempty from ⟨i,(mem_filter.mp hi).1⟩)
    omega
  | succ k ih =>
    rw [run]
    split
    · rename_i h
      let i := (failures O Y d g R T).min' h.2
      have hi : i ∈ R ∧ probe O d g T (Y i) = ∅ :=
        mem_filter.mp (min'_mem _ h.2)
      let B := branches O d g T (Y i)
      let q := fun b => run O Y d g k (R.erase i) (Function.update p i b) (T ∪ errors (Y i) b)
      have child (b) (hb : b ∈ B) : Correct C Y d g L (R.erase i)
          (Function.update p i b) (T ∪ errors (Y i) b) (q b) :=
        ih (by rw [card_erase_of_mem hi.1]; omega) ((branches_iff S).mp hb).2
      have hc : B.card ≤ L := branch_size S _ _
      refine ⟨?_,?_,?_⟩
      · intro X
        simp only [join,mem_biUnion]
        rw [split_iff S hi.1]
        exact exists_congr fun b => and_congr_right fun hb => (child b hb).exact_list X
      · have hn : 2 ≤ (d-T.card)/g := by
          rw [Nat.le_div_iff_mul_le S.gap]
          omega
        exact pay B (fun b => (d-(T ∪ errors (Y i) b).card)/g) (fun b => (q b).fullCalls)
          (by omega) hn (by omega) (fun _ hb => branch_drop S h.1 hi.2 hb)
          (fun _ ha _ hb => branch_pair S ha hb) (fun b hb => (child b hb).full)
      · exact pay_bounded B (fun b => (q b).fullCalls) (fun b => (q b).boundedCalls)
          (card_le_univ R) hc (fun b hb => (child b hb).bounded)
    · exact leaf_correct S hL ht (by assumption)

def decode (O : Oracle J A) (Y : I → J → A) (d g : ℕ) : Result (I → J → A) :=
  run O Y d g (Fintype.card I) univ Y ∅

/-- Theorem 9 with the integer quotient form of the stated budget. -/
theorem decode_correct (S : Spec O C d g L) (hL : 2 ≤ L) (hd : g ≤ d) (Y : I → J → A) :
    let q := decode O Y d g
    let K := (F (L-1) (d/g) - 1) / (L-1)
    (∀ X, X ∈ q.out ↔ (∀ i, X i ∈ C) ∧ (columns Y X).card + g ≤ d) ∧
    q.fullCalls ≤ K ∧ q.boundedCalls ≤ Fintype.card I * (1 + L*K) := by
  let q := decode O Y d g
  have h : Correct C Y d g L univ Y ∅ q :=
    run_correct S hL _ (card_le_univ _) (by simpa)
  have hq : q.fullCalls ≤ (F (L-1) (d/g) - 1) / (L-1) := by
    have hf := h.full
    rw [card_empty,Nat.sub_zero] at hf
    rw [Nat.le_div_iff_mul_le (by omega : 0 < L-1), Nat.mul_comm]
    omega
  refine ⟨fun X => ?_, hq, h.bounded.trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ hq) _))⟩
  simpa [Fits] using h.exact_list X

/-- In particular, strictly below relative radius 2/3 no second full call is needed. -/
theorem one_call (S : Spec O C d g L) (hL : 2 ≤ L) (hd : g ≤ d)
    (h : d < 3*g) (Y : I → J → A) : (decode O Y d g).fullCalls ≤ 1 := by
  have hn : d/g ≤ 2 := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul S.gap).mpr h)
  have hb := F_mono (c := L-1) (by omega) hn
  rw [F_two] at hb
  apply (decode_correct S hL hd Y).2.1.trans
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul (by omega : 0 < L-1)).mpr
  omega

end
end Interleaved.Decoder
