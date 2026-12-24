import Interleaved.Decoder
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Nat.Choose.Basic

/-!
# Stopping a finite sequence of tests at the first failure

We store successful answers, so using them after the scan costs no extra
queries. The enumeration can be supplied in any order without repetitions.
-/
namespace Interleaved.Decoder
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000

structure Scan (D X : Type*) where
  answer : D → X
  success : Finset D
  stop : Option D
  calls : ℕ

variable {D X : Type*} [Inhabited X]

/-- The query sets will be empty or singletons. -/
def scan (Q : D → Finset X) : List D → Scan D X
  | [] => ⟨fun _ => default, ∅, none, 0⟩
  | a :: l =>
    if ha : (Q a).Nonempty then
      let s := scan Q l
      ⟨Function.update s.answer a ha.choose, insert a s.success, s.stop, 1+s.calls⟩
    else ⟨fun _ => default, ∅, some a, 1⟩

structure ScanValid (Q : D → Finset X) (l : List D) (s : Scan D X) : Prop where
  subset : ∀ i ∈ s.success, i ∈ l
  hit : ∀ i ∈ s.success, s.answer i ∈ Q i
  first : match s.stop with
    | none => ∀ i ∈ l, i ∈ s.success
    | some i => Q i = ∅
  budget : s.calls ≤ s.success.card + 1
  length : s.calls ≤ l.length

theorem scan_valid (Q : D → Finset X) (l : List D) (hl : l.Nodup) :
    ScanValid Q l (scan Q l) := by
  induction l with
  | nil => constructor <;> simp [scan]
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp hl
    have s := ih hl
    rw [scan]
    split
    · rename_i hs
      have hni : a ∉ (scan Q l).success := fun h => ha (s.subset a h)
      constructor
      · simp only [mem_insert,List.mem_cons]
        exact fun i h => h.imp_right (s.subset i)
      · intro i hi
        rcases mem_insert.mp hi with h|h
        · subst i
          simpa using hs.choose_spec
        · have he : i ≠ a := by rintro rfl; contradiction
          simpa [Function.update_of_ne he] using s.hit i h
      · have hf := s.first
        dsimp
        cases hstop : (scan Q l).stop with
        | none =>
          rw [hstop] at hf
          simp only [List.mem_cons,mem_insert]
          exact fun i h => h.imp_right (hf i)
        | some i =>
          rw [hstop] at hf
          exact hf
      · dsimp
        rw [card_insert_of_notMem hni]
        have := s.budget
        omega
      · dsimp
        have := s.length
        omega
    · rename_i hs
      constructor <;> simp [not_nonempty_iff_eq_empty.mp hs]

/-- A fixed first pair is guaranteed to be tested if both tests pass. -/
theorem scan_starts (Q : D → Finset X) (a b : D) (l : List D)
    (ha : (Q a).Nonempty) (hb : (Q b).Nonempty) :
    a ∈ (scan Q (a :: b :: l)).success ∧ b ∈ (scan Q (a :: b :: l)).success := by
  simp [scan,ha,hb]

/-- Convert the scalar witness count into explicit linear budgets for a scan
and for trying all ordered pairs, including the diagonal. -/
theorem pair_budget {m L : ℕ} (h : (m-1).choose 2 + 1 ≤ L) :
    m + 1 ≤ 3*L ∧ m*m ≤ 5*L := by
  by_cases hm : m ≤ 3
  · interval_cases m <;> simp at h ⊢ <;> omega
  rw [Nat.choose_two_right] at h
  have hbound : (m-1)*(m-1-1) + 1 ≤ 2*L := by omega
  have hprod : m*m + 2 ≤ (m-1)*(m-1-1) + 3*m := by
    have h1 : m = m-1+1 := by omega
    have h2 : m = m-1-1+2 := by omega
    nlinarith
  constructor <;> nlinarith [show 4 ≤ m by omega]

end
end Interleaved.Decoder
