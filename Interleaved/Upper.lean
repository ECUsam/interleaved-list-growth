import Interleaved.Geometry
import Interleaved.Graph

/-!
# The upper bound in Theorem 4

Remove the exceptional case of an active row value using at most
`d - 3*g` errors. On each remaining block of an active row, every
other row is either constant or injective. It therefore suffices to
choose a largest block in *one* active row, and split it by a second.
-/

namespace Interleaved.Model

open Finset
open scoped Classical
variable {α ι β γ : Type*} {d g L : ℕ} (D : Model α ι β γ d g L)

private lemma linear_to_four {m : ℕ} (h : m ≤ 3 * L) :
    4 * m ≤ (L + 4)^2 := by
  zify at h ⊢
  nlinarith [sq_nonneg ((L : ℤ) - 2)]

/-- The other blocks in a row containing a small error set are singletons. -/
lemma outside_inj {i : ι} {x : α} (hx : x ∈ D.P)
    (small : (D.E i x).card + 3*g ≤ d) (ht : d < 5*g) :
    Set.InjOn (D.row i) ↑(D.P.filter fun y => ¬ D.row i y = D.row i x) := by
  intro u hu v hv he
  obtain ⟨hu, eu⟩ := mem_filter.mp hu
  obtain ⟨hv, _⟩ := mem_filter.mp hv
  by_contra hne
  have rep : (D.E i u).card + 2*g ≤ d :=
    D.repeated hu hv hne (D.part i u) (D.sub_of_eq he)
  have dis : d ≤ (D.E i u).card + (D.E i x).card :=
    (D.distance i u hu x hx eu).trans (card_union_le _ _)
  omega

/-- Two distinct candidates sharing both row values force the second row
to be constant on the first block, provided the first support is large. -/
private lemma coincident_sub {i j : ι} {x y : α}
    (hx : x ∈ D.P) (hy : y ∈ D.P) (ne : x ≠ y)
    (ei : D.row i x = D.row i y) (ej : D.row j x = D.row j y)
    (large : d < (D.E i x).card + 3*g) :
    D.block i x ⊆ D.block j x := by
  have rep : (D.E i x ∪ D.E j x).card + 2*g ≤ d :=
    D.repeated hx hy ne (union_subset (D.part i x) (D.part j x))
      (union_subset (D.sub_of_eq ei) (D.sub_of_eq ej))
  intro z hz
  obtain ⟨hz, ez⟩ := mem_filter.mp hz
  refine mem_filter.mpr ⟨hz, ?_⟩
  by_contra hne
  have hp := child_pair (A := D.E i x) (X := D.E j x) (Y := D.E j z)
    (D.distance j x hx z hz (Ne.symm hne))
  have hb : (D.E i x ∪ D.E j z).card + g ≤ d :=
    le_trans (Nat.add_le_add_right
      (card_le_card (union_subset (D.sub_of_eq ez.symm) (D.part j z))) g) (D.budget z hz)
  omega

/-- A row that takes two different values on a large-support block is
injective on that entire block. -/
lemma split_inj {i j : ι} {x u v : α}
    (hu : u ∈ D.block i x) (hv : v ∈ D.block i x)
    (hne : D.row j u ≠ D.row j v)
    (large : ∀ z ∈ D.P, d < (D.E i z).card + 3*g) :
    Set.InjOn (D.row j) ↑(D.block i x) := by
  intro a ha b hb he
  obtain ⟨ha, ea⟩ := mem_filter.mp ha
  obtain ⟨hb, eb⟩ := mem_filter.mp hb
  by_contra hne'
  have sub := D.coincident_sub ha hb hne' (ea.trans eb.symm) he (large a ha)
  have same : ∀ z ∈ D.block i x, D.row j z = D.row j a := by
    intro z hz
    obtain ⟨hz, ez⟩ := mem_filter.mp hz
    exact (mem_filter.mp (sub (mem_filter.mpr ⟨hz, ez.trans ea.symm⟩))).2
  exact hne ((same u hu).trans (same v hv).symm)

/-- Counting the list up to the `t = 4` regime. The localized hypothesis
is used only for one block to which the `t ≤ 3` bound applies. -/
theorem four_aux (hl : 3 ≤ L) (ht : d < 5*g)
    (bound : ∀ S ⊆ D.P, ∀ T : Finset γ, (∀ x ∈ S, T ⊆ D.err x) →
      T.card + 4*g > d → S.card ≤ 2*L-1) :
    4 * D.P.card ≤ (L + 4)^2 := by
  by_cases small : ∃ i x y, x ∈ D.P ∧ y ∈ D.P ∧ D.row i x ≠ D.row i y ∧
      (D.E i x).card + 3*g ≤ d
  · obtain ⟨i, x, y, hx, hy, ne, he⟩ := small
    have hxy : d ≤ (D.E i x).card + (D.E i y).card :=
      (D.distance i x hx y hy ne).trans (card_union_le _ _)
    have hyy : (D.E i y).card + g ≤ d :=
      le_trans (Nat.add_le_add_right (card_le_card (D.part i y)) g) (D.budget y hy)
    have hb : (D.block i x).card ≤ 2*L-1 :=
      bound _ (filter_subset _ _) (D.E i x)
        (fun z hz => D.sub_of_eq (mem_filter.mp hz).2.symm) (by omega)
    let R := D.P.filter fun z => ¬ D.row i z = D.row i x
    have hr : R.card ≤ L := by
      rw [← card_image_of_injOn (D.outside_inj hx he ht)]
      exact (card_le_card (image_subset_image (filter_subset _ _))).trans (D.scalar i)
    have count : (D.block i x).card + R.card = D.P.card := card_filter_add_card_filter_not _
    exact linear_to_four (by omega)
  have large : ∀ i u, u ∈ D.P → ∀ v ∈ D.P, D.row i u ≠ D.row i v →
      ∀ z ∈ D.P, d < (D.E i z).card + 3*g := by
    intro i u hu v hv hne z hz
    by_contra! he
    by_cases e : D.row i z = D.row i u
    · exact small ⟨i, z, v, hz, hv, fun h => hne (e.symm.trans h), he⟩
    · exact small ⟨i, z, u, hz, hu, e, he⟩
  by_cases short : D.P.card ≤ L
  · exact linear_to_four (by omega)
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (show 1 < D.P.card by omega)
  obtain ⟨i, hi⟩ := D.separate a ha b hb hab
  have li := large i a ha b hb hi
  obtain ⟨x, hx, hmax⟩ := D.P.exists_max_image (fun x => (D.block i x).card) ⟨a, ha⟩
  have split : 1 < (D.block i x).card := by
    by_contra! h
    have inj : Set.InjOn (D.row i) ↑D.P := by
      intro u hu v hv he
      have one : (D.block i u).card ≤ 1 := (hmax u hu).trans h
      exact card_le_one.mp one u (mem_filter.mpr ⟨hu, rfl⟩) v (mem_filter.mpr ⟨hv, he.symm⟩)
    apply short
    rw [← card_image_of_injOn inj]
    exact D.scalar i
  obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp split
  have huP := (mem_filter.mp hu).1
  have hvP := (mem_filter.mp hv).1
  obtain ⟨j, hj⟩ := D.separate u huP v hvP huv
  have lj := large j u huP v hvP hj
  refine two_partition_bound D.P (D.row i) (D.row j) L (D.block i x).card
    (D.scalar i) (D.scalar j) hmax ⟨x, hx, rfl, D.split_inj hu hv hj li⟩ ?_ ?_
  · intro z hz w hw ne ei ej
    exact Subset.antisymm (D.coincident_sub hz hw ne ei ej (li z hz))
      (D.coincident_sub hz hw ne ej ei (lj z hz))
  · intro S hs hn hinj
    exact D.degree i j hs hn hinj ht

end Interleaved.Model
