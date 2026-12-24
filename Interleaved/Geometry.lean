import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Column errors and row partitions

The intermediate model is finite on the candidate side. It records only relations
that follow from the code distance and the scalar list bound. The last section
constructs it directly from any finite family of candidate arrays.
-/

namespace Interleaved
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000

structure Model (α ι β γ : Type*) (d g L : ℕ) where
  P : Finset α
  row : ι → α → β
  err : α → Finset γ
  bad : ι → β → Finset γ
  gap : 0 < g
  budget : ∀ x ∈ P, (err x).card + g ≤ d
  part : ∀ i x, bad i (row i x) ⊆ err x
  separate : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ∃ i, row i x ≠ row i y
  distance : ∀ i x, x ∈ P → ∀ y ∈ P, row i x ≠ row i y →
    d ≤ (bad i (row i x) ∪ bad i (row i y)).card
  scalar : ∀ i, (P.image (row i)).card ≤ L

namespace Model
variable {α ι β γ : Type*} {d g L : ℕ} (D : Model α ι β γ d g L)
abbrev E (i : ι) (x : α) := D.bad i (D.row i x)
abbrev block (i : ι) (x : α) := D.P.filter fun y => D.row i y = D.row i x

lemma union_distance {x y : α} (hx : x ∈ D.P) (hy : y ∈ D.P) (hne : x ≠ y) :
    d ≤ (D.err x ∪ D.err y).card := by
  obtain ⟨i,hi⟩ := D.separate x hx y hy hne
  exact (D.distance i x hx y hy hi).trans
    (card_le_card (union_subset_union (D.part i x) (D.part i y)))

lemma repeated {x y : α} {U : Finset γ} (hx : x ∈ D.P) (hy : y ∈ D.P)
    (hne : x ≠ y) (h₁ : U ⊆ D.err x) (h₂ : U ⊆ D.err y) :
    U.card + 2*g ≤ d := by
  have := card_le_card (subset_inter h₁ h₂)
  have := D.union_distance hx hy hne
  have := card_union_add_card_inter (D.err x) (D.err y)
  have := D.budget x hx
  have := D.budget y hy
  omega

lemma sub_of_eq {i : ι} {x y : α} (h : D.row i x = D.row i y) :
    D.E i x ⊆ D.err y := by
  unfold E
  rw [h]
  exact D.part i y

lemma small_of_multiple {x : α} {i : ι} {S : Finset α} (hs : S ⊆ D.P)
    (h : 1 < (S.filter fun y => D.row i y = D.row i x).card) :
    (D.E i x).card + 2*g ≤ d := by
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp h
  obtain ⟨ha,ea⟩ := mem_filter.mp ha
  obtain ⟨hb,eb⟩ := mem_filter.mp hb
  exact D.repeated (hs ha) (hs hb) ab (D.sub_of_eq ea.symm) (D.sub_of_eq eb.symm)

lemma child_pair {A X Y : Finset γ} (h : d ≤ (X ∪ Y).card) :
    d + A.card ≤ (A ∪ X).card + (A ∪ Y).card := by
  have h₁ := card_le_card (show X ∪ Y ⊆ (A ∪ X) ∪ (A ∪ Y) from
    union_subset_union subset_union_right subset_union_right)
  have h₂ := card_le_card (show A ⊆ (A ∪ X) ∩ (A ∪ Y) from
    subset_inter subset_union_left subset_union_left)
  have h₃ := card_union_add_card_inter (A ∪ X) (A ∪ Y)
  omega

/-- Inclusion-exclusion on three row values, equation (2). -/
lemma three {A X Y Z : Finset γ}
    (xy : d ≤ (X ∪ Y).card) (xz : d ≤ (X ∪ Z).card) (yz : d ≤ (Y ∪ Z).card)
    (ax : (A ∪ X).card + g ≤ d) (ay : (A ∪ Y).card + g ≤ d)
    (az : (A ∪ Z).card + g ≤ d) :
    2*A.card + 3*g ≤ X.card + Y.card + Z.card := by
  have h₁ := card_le_card (show (A ∩ X) ∩ (A ∩ Y) ⊆ X ∩ Y from
    inter_subset_inter inter_subset_right inter_subset_right)
  have h₂ : (((A ∩ X) ∪ (A ∩ Y)) ∩ (A ∩ Z)).card ≤
      (X ∩ Z).card + (Y ∩ Z).card := by
    apply le_trans _ (card_union_le (X ∩ Z) (Y ∩ Z))
    apply card_le_card
    intro j hj
    simp only [mem_inter, mem_union] at hj ⊢
    rcases hj with ⟨h,hz⟩
    exact h.elim (fun v => Or.inl ⟨v.2,hz.2⟩) (fun v => Or.inr ⟨v.2,hz.2⟩)
  have h₃ := card_le_card (show (A ∩ X) ∪ (A ∩ Y) ∪ (A ∩ Z) ⊆ A from
    union_subset (union_subset inter_subset_left inter_subset_left) inter_subset_left)
  have := card_union_add_card_inter X Y
  have := card_union_add_card_inter X Z
  have := card_union_add_card_inter Y Z
  have := card_union_add_card_inter A X
  have := card_union_add_card_inter A Y
  have := card_union_add_card_inter A Z
  have := card_union_add_card_inter (A ∩ X) (A ∩ Y)
  have := card_union_add_card_inter ((A ∩ X) ∪ (A ∩ Y)) (A ∩ Z)
  omega

/-- A maximum support cannot meet three distinct opposite blocks of no greater
size when its size is less than three gaps. -/
lemma low_degree {i j : ι} {S : Finset α} {x : α}
    (hs : S ⊆ D.P) (hinj : Set.InjOn (fun a => (D.row i a,D.row j a)) ↑S)
    (hmax : ∀ y ∈ S, (D.E j y).card ≤ (D.E i x).card)
    (ht : d < 5*g) :
    (S.filter fun y => D.row i y = D.row i x).card ≤ 2 := by
  by_contra! h
  have hsmall := D.small_of_multiple hs (lt_trans (by decide : 1 < 2) h)
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := two_lt_card.mp h
  have hd : ∀ u ∈ S.filter (fun y => D.row i y = D.row i x),
      ∀ v ∈ S.filter (fun y => D.row i y = D.row i x), u ≠ v →
      d ≤ (D.E j u ∪ D.E j v).card := by
    intro u hu v hv hne
    obtain ⟨hu,eu⟩ := mem_filter.mp hu
    obtain ⟨hv,ev⟩ := mem_filter.mp hv
    apply D.distance j u (hs hu) v (hs hv)
    exact fun he => hne (hinj hu hv (Prod.ext (eu.trans ev.symm) he))
  have hu : ∀ u ∈ S.filter (fun y => D.row i y = D.row i x),
      (D.E i x ∪ D.E j u).card + g ≤ d := by
    intro u hmem
    obtain ⟨hmem,e⟩ := mem_filter.mp hmem
    exact le_trans (Nat.add_le_add_right
      (card_le_card (union_subset (D.sub_of_eq e.symm) (D.part j u))) g) (D.budget u (hs hmem))
  have htri := three (hd a ha b hb ab) (hd a ha c hc ac) (hd b hb c hc bc)
    (hu a ha) (hu b hb) (hu c hc)
  have h1 := hmax a (mem_filter.mp ha).1
  have h2 := hmax b (mem_filter.mp hb).1
  have h3 := hmax c (mem_filter.mp hc).1
  omega

lemma degree {S : Finset α} (i j : ι) (hs : S ⊆ D.P) (hne : S.Nonempty)
    (hinj : Set.InjOn (fun a => (D.row i a,D.row j a)) ↑S) (ht : d < 5*g) :
    (∃ x ∈ S, (S.filter fun y => D.row i y = D.row i x).card ≤ 2) ∨
    (∃ x ∈ S, (S.filter fun y => D.row j y = D.row j x).card ≤ 2) := by
  obtain ⟨u,hu,hmu⟩ := S.exists_max_image (fun a => (D.E i a).card) hne
  obtain ⟨v,hv,hmv⟩ := S.exists_max_image (fun a => (D.E j a).card) hne
  rcases le_total (D.E j v).card (D.E i u).card with h|h
  · exact Or.inl ⟨u,hu,D.low_degree hs hinj (fun a ha => (hmv a ha).trans h) ht⟩
  · have swap : Set.InjOn (fun a => (D.row j a,D.row i a)) ↑S :=
      fun _ ha _ hb he => hinj ha hb (congrArg Prod.swap he)
    exact Or.inr ⟨v,hv,D.low_degree hs swap (fun a ha => (hmu a ha).trans h) ht⟩
end Model

/-- Actual column error set. -/
def columns {I J A : Type*} [Fintype J] (Y X : I → J → A) : Finset J :=
  univ.filter fun j => ∃ i, X i j ≠ Y i j

def errors {J A : Type*} [Fintype J] (z x : J → A) : Finset J :=
  univ.filter fun j => x j ≠ z j

/-- A list may be any subfamily of the ball. No linearity, decoding algorithm
or a priori restriction on the number of rows is required. -/
def ofCode {I J A : Type*} [Fintype J] (C : Finset (J → A)) (Y : I → J → A)
    (P : Finset (I → J → A)) {d g L : ℕ} (hg : 0 < g)
    (hDist : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ (errors x y).card)
    (hL : ∀ z, (C.filter fun x => (errors z x).card + g ≤ d).card ≤ L)
    (hC : ∀ x ∈ P, ∀ i, x i ∈ C)
    (hP : ∀ x ∈ P, (columns Y x).card + g ≤ d) :
    Model (I → J → A) I (J → A) J d g L where
  P := P
  row i x := x i
  err := columns Y
  bad i := errors (Y i)
  gap := hg
  budget := hP
  part i x := by
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _, i, (mem_filter.mp hj).2⟩
  separate x _ y _ ne := by
    by_contra! h
    exact ne (funext h)
  distance i x hx y hy ne := by
    apply le_trans (hDist (x i) (hC x hx i) (y i) (hC y hy i) ne)
    apply card_le_card
    intro j hj
    have bad := (mem_filter.mp hj).2
    by_cases hh : x i j = Y i j
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, fun e => bad (e.trans hh.symm)⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hh⟩)
  scalar i := by
    let _ : DecidableEq (J → A) := Classical.typeDecidableEq _
    apply le_trans _ (hL (Y i))
    apply card_le_card
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    have h : errors (Y i) (a i) ⊆ columns Y a := fun j hj =>
      mem_filter.mpr ⟨mem_univ _, i, (mem_filter.mp hj).2⟩
    exact mem_filter.mpr ⟨hC a ha i,(Nat.add_le_add_right (card_le_card h) g).trans (hP a ha)⟩
end
end Interleaved
