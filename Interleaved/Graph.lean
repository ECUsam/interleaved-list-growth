import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Zify

/-!
# Two partitions of a list

We view a candidate as an edge between two row values. Parallel edges
are allowed initially. The coincident blocks are counted separately;
on the remaining edges we use the degree bound on all nonempty subsets.
-/

namespace Interleaved

open Finset
open scoped Classical

variable {α β : Type*}

private theorem remove_fiber (S : Finset α) (f h : α → β)
    (small : ∃ x ∈ S, (S.filter fun y => f y = f x).card ≤ 2) :
    ∃ T ⊂ S, S.card ≤ T.card + 2 ∧
      (T.image f).card + (T.image h).card < (S.image f).card + (S.image h).card := by
  obtain ⟨x, hx, hx₂⟩ := small
  let T := S.filter fun y => ¬ f y = f x
  have hT : T ⊆ S := filter_subset _ _
  have hT' : T ⊂ S := ⟨hT, fun hsub => (mem_filter.mp (hsub hx)).2 rfl⟩
  have hleft : (T.image f).card < (S.image f).card := by
    refine card_lt_card ⟨image_subset_image hT, ?_⟩
    intro hsub
    obtain ⟨y, hy, heq⟩ := mem_image.mp (hsub (mem_image_of_mem f hx))
    exact (mem_filter.mp hy).2 heq
  have hright : (T.image h).card ≤ (S.image h).card := card_le_card (image_subset_image hT)
  have hcount : (S.filter fun y => f y = f x).card + T.card = S.card :=
    card_filter_add_card_filter_not _
  exact ⟨T, hT', by omega, by omega⟩

/-- Delete the edges of a vertex of degree at most two. One endpoint
disappears on each step and no endpoints are added. -/
private theorem sparse_count (R : Finset α) (f h : α → β)
    (hd : ∀ S ⊆ R, S.Nonempty →
      (∃ x ∈ S, (S.filter fun y => f y = f x).card ≤ 2) ∨
      (∃ x ∈ S, (S.filter fun y => h y = h x).card ≤ 2)) :
    R.card ≤ 2 * ((R.image f).card + (R.image h).card) := by
  induction R using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hs
    · simp
    have step : ∃ T ⊂ S, S.card ≤ T.card + 2 ∧
        (T.image f).card + (T.image h).card < (S.image f).card + (S.image h).card := by
      rcases hd S (Subset.refl _) hs with hf | hh
      · exact remove_fiber S f h hf
      · obtain ⟨T, hT, hc, hn⟩ := remove_fiber S h f hh
        exact ⟨T, hT, hc, by omega⟩
    obtain ⟨T, hT, hc, hn⟩ := step
    have ht := ih T hT fun U hu => hd U (hu.trans hT.1)
    omega

private theorem count_fibers (S : Finset α) (f : α → β) (M : ℕ)
    (hm : ∀ x ∈ S, (S.filter fun y => f y = f x).card ≤ M) :
    S.card ≤ (S.image f).card * M := by
  calc
    S.card = ∑ b ∈ S.image f, (S.filter fun y => f y = b).card :=
      card_eq_sum_card_image f S
    _ ≤ ∑ _ ∈ S.image f, M := by
      apply sum_le_sum
      intro b hb
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hb
      exact hm x hx
    _ = _ := by simp

private theorem disjoint_image_count (P C R : Finset α) (f : α → β) (L : ℕ)
    (hp : (P.image f).card ≤ L) (hc : C ⊆ P) (hr : R ⊆ P)
    (hd : ∀ x ∈ C, ∀ y ∈ R, f x ≠ f y) :
    (C.image f).card + (R.image f).card ≤ L := by
  have dis : Disjoint (C.image f) (R.image f) := by
    refine disjoint_left.mpr ?_
    intro b hb hb'
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hb
    obtain ⟨y, hy, he⟩ := mem_image.mp hb'
    exact hd x hx y hy he.symm
  rw [← card_union_of_disjoint dis]
  exact (card_le_card (union_subset (image_subset_image hc) (image_subset_image hr))).trans hp

private theorem balanced_product (c q : ℕ) :
    4 * (c * q + 4 * q) ≤ (c + q + 4)^2 := by
  zify
  nlinarith [sq_nonneg ((c : ℤ) + 4 - q)]

/-- Theorem 4, counting step. The two row partitions have at most `L`
blocks each. A largest first-row block has size `M` and is separated
by the second row. If two blocks meet twice they agree. The last
hypothesis is only required on sets with no parallel edges. -/
theorem two_partition_bound (P : Finset α) (f h : α → β) (L M : ℕ)
    (hf : (P.image f).card ≤ L) (hh : (P.image h).card ≤ L)
    (hM : ∀ x ∈ P, (P.filter fun y => f y = f x).card ≤ M)
    (hx : ∃ x ∈ P, (P.filter fun y => f y = f x).card = M ∧
      Set.InjOn h ↑(P.filter fun y => f y = f x))
    (hco : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → f x = f y → h x = h y →
      (P.filter fun z => f z = f x) = (P.filter fun z => h z = h x))
    (hd : ∀ S ⊆ P, S.Nonempty → Set.InjOn (fun a => (f a, h a)) ↑S →
      (∃ x ∈ S, (S.filter fun y => f y = f x).card ≤ 2) ∨
      (∃ x ∈ S, (S.filter fun y => h y = h x).card ≤ 2)) :
    4 * P.card ≤ (L + 4)^2 := by
  let repeated := fun x => ∃ y ∈ P, x ≠ y ∧ f x = f y ∧ h x = h y
  let C := P.filter repeated
  let R := P.filter fun x => ¬ repeated x
  have hC : C ⊆ P := filter_subset _ _
  have hR : R ⊆ P := filter_subset _ _
  have total : C.card + R.card = P.card := card_filter_add_card_filter_not repeated
  have same : ∀ x ∈ C, (P.filter fun z => f z = f x) = (P.filter fun z => h z = h x) := by
    intro x hx
    obtain ⟨y, hy, hne, he, he'⟩ := (mem_filter.mp hx).2
    exact hco x (hC hx) y hy hne he he'
  -- A block containing a parallel pair loses all its edges at once.
  have sep : ∀ x ∈ C, ∀ y ∈ R, f x ≠ f y ∧ h x ≠ h y := by
    intro x hxc y hyr
    have hequiv : f x = f y ↔ h x = h y := by
      have eq := Finset.ext_iff.mp (same x hxc) y
      simp only [mem_filter, hR hyr, true_and] at eq
      exact ⟨fun e => (eq.mp e.symm).symm, fun e => (eq.mpr e.symm).symm⟩
    have hn : f x ≠ f y := by
      intro he
      have hne : y ≠ x := by
        intro heq
        subst y
        exact (mem_filter.mp hyr).2 (mem_filter.mp hxc).2
      exact (mem_filter.mp hyr).2 ⟨x, hC hxc, hne, he.symm, (hequiv.mp he).symm⟩
    exact ⟨hn, fun e => hn (hequiv.mpr e)⟩
  have left := disjoint_image_count P C R f L hf hC hR fun x hx y hy => (sep x hx y hy).1
  have right := disjoint_image_count P C R h L hh hC hR fun x hx y hy => (sep x hx y hy).2
  -- Each coincident block has size at most M, from either side.
  have chargeF := count_fibers C f M fun x hx =>
    (card_le_card (filter_subset_filter _ hC)).trans (hM x (hC hx))
  have chargeH : C.card ≤ (C.image h).card * M := by
    apply count_fibers
    intro x hx
    apply (card_le_card (filter_subset_filter (fun y => h y = h x) hC)).trans
    rw [← same x hx]
    exact hM x (hC hx)
  -- No upper bound on M was imposed for the second row.
  let c := min (C.image f).card (C.image h).card
  have cm : C.card ≤ c * M := by
    unfold c
    rcases le_total (C.image f).card (C.image h).card with e | e
    · rwa [min_eq_left e]
    · rwa [min_eq_right e]
  have rc : R.card ≤ 2 * ((R.image f).card + (R.image h).card) := by
    apply sparse_count
    intro S hs hn
    apply hd S (hs.trans hR) hn
    intro x hx y hy he
    by_contra hne
    exact (mem_filter.mp (hs hx)).2 ⟨y, hR (hs hy), hne, (Prod.mk.inj he).1, (Prod.mk.inj he).2⟩
  -- The M distinct endpoints of the split block survive in R.
  have mr : M ≤ (R.image h).card := by
    obtain ⟨x, _, hm, hi⟩ := hx
    have sub : (P.filter fun y => f y = f x) ⊆ R := by
      intro y hy
      obtain ⟨hyp, ey⟩ := mem_filter.mp hy
      refine mem_filter.mpr ⟨hyp, ?_⟩
      rintro ⟨z, hz, hne, ef, eh⟩
      exact hne (hi hy (mem_filter.mpr ⟨hz, ef.symm.trans ey⟩) eh)
    rw [← hm, ← card_image_of_injOn hi]
    exact card_le_card (image_subset_image sub)
  have cl : c ≤ (C.image f).card := min_le_left _ _
  have cr : c ≤ (C.image h).card := min_le_right _ _
  have charge := cm.trans (Nat.mul_le_mul_left c (show M ≤ L - c by omega))
  have final := balanced_product c (L - c)
  rw [Nat.add_sub_of_le (show c ≤ L by omega)] at final
  omega

end Interleaved
