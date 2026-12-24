import Interleaved.DecoderHeavy
import Interleaved.ProbeCount
import Interleaved.ProbeReconstruct

/-!
# The disjoint-pair branch

The two known directions are deliberately tested first. A scan terminates
at the first missing direction. In the all-success case every pair of
supports can be solved by erasing their union at radius zero. Trying ordered
pairs (also on the diagonal) still costs at most five times the scalar
list bound per row. The solver discards duplicate answers by finite union.
-/

namespace Interleaved.Decoder
open Finset Plane
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000

variable {K I J V : Type*} [Field K] [Fintype K] [Fintype I] [Fintype J]
  [AddCommGroup V] [Module K V] {H : (J → K) →ₗ[K] V}
  {C : Finset (J → K)} {g L : ℕ} {O : Oracle J K} {Y : I → J → K}

def pairSolve (O : Oracle J K) (Y : I → J → K) (g : ℕ) (A : Finset (Option K))
    (e : Option K → J → K) : Result (I → J → K) :=
  ⟨(A ×ˢ A).biUnion (fun p => finish O Y g (supp (e p.1) ∪ supp (e p.2)) 0),
   0,A.card * A.card * Fintype.card I⟩

theorem pairSolve_valid (S : LinearSpec O C H g L)
    {A : Finset (Option K)} {e : Option K → J → K}
    (he : ∀ a ∈ A, (supp (e a)).card ≤ g) (hb : A.card * A.card ≤ 5*L)
    (hc : ∀ R ∈ ball H (H ∘ Y) g, ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧
      joint R = supp (e a) ∪ supp (e b)) :
    Valid H Y g (5*L * Fintype.card I) (pairSolve O Y g A e) := by
  have hr (a) (ha : a ∈ A) (b) (hb : b ∈ A) :
      2*0 + (supp (e a) ∪ supp (e b)).card < 3*g := by
    have := card_union_le (supp (e a)) (supp (e b))
    have := he a ha
    have := he b hb
    have := S.gap
    omega
  refine ⟨?_,Nat.zero_le _,Nat.mul_le_mul_right _ hb⟩
  intro R
  simp only [pairSolve,mem_biUnion,mem_product]
  constructor
  · rintro ⟨⟨a,b⟩,⟨ha,hb⟩,h⟩
    exact ((finish_iff S (hr a ha b hb)).mp h).1
  · intro h
    obtain ⟨a,ha,b,hb,_,hs⟩ := hc R h
    refine ⟨(a,b),⟨ha,hb⟩,(finish_iff S (hr a ha b hb)).mpr ⟨h,?_⟩⟩
    intro i
    rw [← hs,union_eq_left.mpr (row_sub R i),Nat.add_zero]

def charge {α : Type*} (k : ℕ) (u : Result α) : Result α :=
  ⟨u.out,u.fullCalls,k + u.boundedCalls⟩

theorem Valid.charge_le {b k b' : ℕ} {u : Result (I → J → K)}
    (h : Valid H Y g b u) (hb : k + b ≤ b') : Valid H Y g b' (charge k u) :=
  ⟨h.correct,h.full,(Nat.add_le_add_left h.bounded k).trans hb⟩

def directions (K : Type*) [Field K] [Fintype K] : List (Option K) :=
  none :: some 0 :: ((univ.erase none).erase (some 0)).toList

lemma directions_nodup : (directions K).Nodup := by
  simp [directions,Finset.nodup_toList]

lemma directions_mem (a : Option K) : a ∈ directions K := by
  by_cases h : a = some 0
  · simp [directions,h]
  by_cases h' : a = none <;> simp [directions,h,h']

local instance : Inhabited (J → K) := ⟨0⟩

def planeSolve (O : Oracle J K) (Y : I → J → K) (g : ℕ) (i j : I) :
    Result (I → J → K) :=
  let t := scan (fun a => low O g (line i j a Y)) (directions K)
  charge t.calls (match t.stop with
    | some a => complete O Y g (line i j a Y) (line i j a)
    | none => pairSolve O Y g t.success t.answer)

theorem planeSolve_valid (S : LinearSpec O C H g L) (i j : I) {e f : J → K}
    (he : e ∈ low O g (Y i)) (hf : f ∈ low O g (Y j))
    (ei : (supp e).card = g) (fj : (supp f).card = g)
    (hd : Disjoint (supp e) (supp f)) :
    Valid H Y g (8*L * Fintype.card I) (planeSolve O Y g i j) := by
  let Q := fun a => low O g (line i j a Y)
  let t := scan Q (directions K)
  have ok : ScanValid Q (directions K) t := scan_valid _ _ directions_nodup
  have h1 : (Q none).Nonempty := ⟨f,hf⟩
  have h0 : (Q (some 0)).Nonempty := by
    refine ⟨e,?_⟩
    simpa [Q,line,dir] using he
  have hstart : none ∈ t.success ∧ some 0 ∈ t.success :=
    scan_starts Q none (some 0) _ h1 h0
  have hA (a) (ha : a ∈ t.success) :
      H (t.answer a) = dir K ((H ∘ Y) i) ((H ∘ Y) j) a ∧ (supp (t.answer a)).card ≤ g := by
    rw [← line_map]
    exact (low_iff S).mp (ok.hit a ha)
  have hs := ((low_iff S).mp he).1
  have ht := ((low_iff S).mp hf).1
  have hn := probe_count (H ∘ Y) i j e f hs ht ei fj hd S.gap S.far S.scalar
    t.success t.answer hA hstart.2 hstart.1
  obtain ⟨hscan,hpairs⟩ := pair_budget hn
  have hI : 1 ≤ Fintype.card I := Fintype.card_pos_iff.mpr ⟨i⟩
  have hcost : t.calls + 5*L * Fintype.card I ≤ 8*L * Fintype.card I := by
    have hx : t.calls ≤ 3*L * Fintype.card I :=
      (ok.budget.trans hscan).trans (Nat.le_mul_of_pos_right _ hI)
    simp only [Nat.mul_assoc] at hx ⊢
    omega
  have hf' := ok.first
  change Valid H Y g _ (charge t.calls (match t.stop with
    | some a => complete O Y g (line i j a Y) (line i j a)
    | none => pairSolve O Y g t.success t.answer))
  cases hstop : t.stop with
  | some a =>
    rw [hstop] at hf'
    apply (missing S (line_projection H Y g i j a) hf').charge_le
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega : L ≤ 5*L)) _).trans hcost
  | none =>
    rw [hstop] at hf'
    have hall : t.success = univ := eq_univ_of_forall (fun a => hf' a (directions_mem a))
    have hc := probe_reconstruct (H ∘ Y) i j e f hs ht ei fj hd S.gap S.far
      t.success t.answer hA hstart.2 hstart.1 hall
    exact (pairSolve_valid S (fun a ha => (hA a ha).2) hpairs hc).charge_le hcost

end
end Interleaved.Decoder
