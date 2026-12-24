import Interleaved.DecoderCost
import Mathlib.Data.Fintype.Pi

/-!
# Scalar decoding interfaces and admissible branches

We compare row errors after adjoining the current erasure set. The condition
`|(T ∪ E)| ≤ |T| + r` means at most `r` errors outside the erased positions.
The bounded decoder is specified only on queries satisfying its promise.
-/

namespace Interleaved.Decoder
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000

structure Oracle (J A : Type*) where
  full : (J → A) → Finset (J → A)
  bounded : (J → A) → Finset J → ℕ → Finset (J → A)

variable {J A : Type*} [Fintype J] {C : Finset (J → A)} {d g L : ℕ}
  {O : Oracle J A} {T : Finset J} {z x y : J → A}

structure Spec (O : Oracle J A) (C : Finset (J → A)) (d g L : ℕ) : Prop where
  gap : 0 < g
  dist : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ (errors x y).card
  full : ∀ z x, x ∈ O.full z ↔ x ∈ C ∧ (errors z x).card + g ≤ d
  size : ∀ z, (O.full z).card ≤ L
  bounded : ∀ z (T : Finset J) r, 2*r + T.card < d → ∀ x,
    x ∈ O.bounded z T r ↔ x ∈ C ∧ (T ∪ errors z x).card ≤ T.card + r

/-- The two cases of the adaptive radius in Theorem 9. -/
def radius (d g e : ℕ) := min (g-1) (d-e-g)

def probe (O : Oracle J A) (d g : ℕ) (T : Finset J) (z : J → A) :=
  O.bounded z T (radius d g T.card)

/-- A single full call, with the infeasible children removed. -/
def branches (O : Oracle J A) (d g : ℕ) (T : Finset J) (z : J → A) :=
  (O.full z).filter fun x => (T ∪ errors z x).card + g ≤ d

theorem valid_radius {e : ℕ} (hg : 0 < g) (ht : e + g ≤ d) :
    2 * radius d g e + e < d := by
  unfold radius
  omega

theorem probe_iff (S : Spec O C d g L) (ht : T.card + g ≤ d) :
    x ∈ probe O d g T z ↔ x ∈ C ∧ (T ∪ errors z x).card ≤ T.card + radius d g T.card :=
  S.bounded z T _ (valid_radius S.gap ht) x

theorem branches_iff (S : Spec O C d g L) :
    x ∈ branches O d g T z ↔ x ∈ C ∧ (T ∪ errors z x).card + g ≤ d := by
  rw [branches, mem_filter, S.full]
  have h := card_le_card (show errors z x ⊆ T ∪ errors z x from subset_union_right)
  exact ⟨fun a => ⟨a.1.1,a.2⟩, fun a => ⟨⟨a.1,by omega⟩,a.2⟩⟩

theorem branch_size (S : Spec O C d g L) (z : J → A) (T : Finset J) :
    (branches O d g T z).card ≤ L :=
  (card_filter_le _ _).trans (S.size z)

theorem row_pair (S : Spec O C d g L) (z : J → A) (T : Finset J)
    (hx : x ∈ C) (hy : y ∈ C) (hne : x ≠ y) :
    d + T.card ≤ (T ∪ errors z x).card + (T ∪ errors z y).card := by
  apply Model.child_pair
  apply le_trans (S.dist x hx y hy hne)
  apply card_le_card
  intro j hj
  have bad := (mem_filter.mp hj).2
  by_cases h : x j = z j
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, fun e => bad (e.trans h.symm)⟩)
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩)

/-- A successful bounded call forces the same word in every feasible array. -/
theorem forced (S : Spec O C d g L) (ht : T.card + g ≤ d)
    (hx : x ∈ probe O d g T z) (hy : y ∈ C)
    (hfy : (T ∪ errors z y).card + g ≤ d) : x = y := by
  by_contra hne
  obtain ⟨hxc,hfx⟩ := (probe_iff S ht).mp hx
  have := row_pair S z T hxc hy hne
  have := S.gap
  unfold radius at hfx
  omega

theorem probe_feasible (S : Spec O C d g L) (ht : T.card + g ≤ d)
    (hx : x ∈ probe O d g T z) : x ∈ C ∧ (T ∪ errors z x).card + g ≤ d := by
  obtain ⟨hxc,hfx⟩ := (probe_iff S ht).mp hx
  unfold radius at hfx
  exact ⟨hxc,by omega⟩

theorem probe_unique (S : Spec O C d g L) (ht : T.card + g ≤ d)
    (hx : x ∈ probe O d g T z) (hy : y ∈ probe O d g T z) : x = y :=
  forced S ht hx (probe_feasible S ht hy).1 (probe_feasible S ht hy).2

/-- Quotients of the remaining distances inherit the pairwise constraint. -/
theorem branch_pair (S : Spec O C d g L)
    (hx : x ∈ branches O d g T z) (hy : y ∈ branches O d g T z) (hne : x ≠ y) :
    (d-(T ∪ errors z x).card)/g + (d-(T ∪ errors z y).card)/g ≤ (d-T.card)/g := by
  obtain ⟨hxc,hfx⟩ := (branches_iff S).mp hx
  obtain ⟨hyc,hfy⟩ := (branches_iff S).mp hy
  have := row_pair S z T hxc hyc hne
  apply (Nat.le_div_iff_mul_le S.gap).mpr
  rw [Nat.add_mul]
  exact (Nat.add_le_add (Nat.div_mul_le_self _ g) (Nat.div_mul_le_self _ g)).trans (by omega)

/-- A failed test forces at least one gap's worth of new errors. -/
theorem branch_drop (S : Spec O C d g L) (ht : T.card + 2*g ≤ d)
    (hf : probe O d g T z = ∅) (hx : x ∈ branches O d g T z) :
    1 ≤ (d-(T ∪ errors z x).card)/g ∧ (d-(T ∪ errors z x).card)/g < (d-T.card)/g := by
  obtain ⟨hxc,hfx⟩ := (branches_iff S).mp hx
  have hn : x ∉ probe O d g T z := by simp [hf]
  rw [probe_iff S (by omega)] at hn
  have hg := S.gap
  have hlt : T.card + g ≤ (T ∪ errors z x).card := by
    by_contra h
    apply hn
    exact ⟨hxc,by unfold radius; omega⟩
  constructor
  · rw [Nat.le_div_iff_mul_le hg, Nat.one_mul]
    omega
  · apply Nat.succ_le_iff.mp
    rw [Nat.le_div_iff_mul_le hg, Nat.succ_mul]
    have := Nat.div_mul_le_self (d-(T ∪ errors z x).card) g
    omega

end
end Interleaved.Decoder
