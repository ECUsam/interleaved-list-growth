import Interleaved.Threshold
import Mathlib.Data.Finset.Sum

/-!
# Direct sums at the critical radius

Two candidates in the same ball cannot differ in both summands. This gives
an injective projection of the whole list onto one summand. Conversely every
individual list embeds by adjoining the zero word in the other summand.
-/

namespace Interleaved.Threshold
open Finset Plane
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000

variable {K I J J' : Type} [Field K] [Fintype K] [Fintype I] [Fintype J] [Fintype J']
  {C : Submodule K (J → K)} {D : Submodule K (J' → K)} {g L P : ℕ}

def joinCode (C : Submodule K (J → K)) (D : Submodule K (J' → K)) :
    Submodule K (J ⊕ J' → K) where
  carrier := {x | (x ∘ Sum.inl) ∈ C ∧ (x ∘ Sum.inr) ∈ D}
  zero_mem' := ⟨C.zero_mem,D.zero_mem⟩
  add_mem' := fun ha hb => ⟨C.add_mem ha.1 hb.1,D.add_mem ha.2 hb.2⟩
  smul_mem' := fun a _ ha => ⟨C.smul_mem a ha.1,D.smul_mem a ha.2⟩

omit [Fintype J] [Fintype J'] [Fintype K] in
@[simp] lemma mem_join {x : J ⊕ J' → K} :
    x ∈ joinCode C D ↔ (x ∘ Sum.inl) ∈ C ∧ (x ∘ Sum.inr) ∈ D := Iff.rfl

omit [Fintype K] in
lemma join_support (x : J ⊕ J' → K) :
    (supp x).card = (supp (x ∘ Sum.inl)).card + (supp (x ∘ Sum.inr)).card := by
  rw [← card_disjSum]
  congr 1
  ext j
  cases j <;> simp

omit [Fintype K] in
theorem join_far (hd : Far C (3*g)) (hd' : Far D (3*g)) :
    Far (joinCode C D) (3*g) := by
  intro x hx hn
  rw [join_support]
  obtain ⟨hc,he⟩ := mem_join.mp hx
  by_cases h : x ∘ Sum.inl = 0
  · have h' : x ∘ Sum.inr ≠ 0 := by
      intro h'
      apply hn
      funext j
      cases j with
      | inl j => exact congrFun h j
      | inr j => exact congrFun h' j
    exact (hd' _ he h').trans (Nat.le_add_left _ _)
  · exact (hd _ hc h).trans (Nat.le_add_right _ _)

omit [Fintype K] in
theorem join_exact (h : Exact C (3*g)) (h' : Far D (3*g)) :
    Exact (joinCode C D) (3*g) := by
  obtain ⟨x,hx,hw⟩ := h.2
  let z := Sum.elim x (0 : J' → K)
  refine ⟨join_far h.1 h',z,mem_join.mpr ⟨hx,D.zero_mem⟩,?_⟩
  rw [join_support]
  change (supp x).card + (supp (0 : J' → K)).card = _
  rw [supp_zero,card_empty,Nat.add_zero,hw]

def lhs (X : I → J ⊕ J' → K) (i : I) := X i ∘ Sum.inl
def rhs (X : I → J ⊕ J' → K) (i : I) := X i ∘ Sum.inr
def appendRows (X : I → J → K) (X' : I → J' → K) (i : I) := Sum.elim (X i) (X' i)

omit [Field K] [Fintype K] [Fintype I] [Fintype J] [Fintype J'] in
lemma halves_ext {X Z : I → J ⊕ J' → K} (hl : lhs X = lhs Z)
    (hr : rhs X = rhs Z) : X = Z := by
  funext i j
  cases j with
  | inl j => exact congrFun (congrFun hl i) j
  | inr j => exact congrFun (congrFun hr i) j

omit [Field K] [Fintype K] [Fintype I] in
lemma join_columns (Y X : I → J ⊕ J' → K) :
    (columns Y X).card =
      (columns (lhs Y) (lhs X)).card + (columns (rhs Y) (rhs X)).card := by
  rw [← card_disjSum]
  congr 1
  ext j
  cases j <;> simp [lhs,rhs]

lemma join_members {Y X : I → J ⊕ J' → K} :
    X ∈ words (joinCode C D) g Y ↔
      (∀ i, lhs X i ∈ C) ∧ (∀ i, rhs X i ∈ D) ∧
      (columns (lhs Y) (lhs X)).card + (columns (rhs Y) (rhs X)).card ≤ 2*g := by
  simp only [mem_words,mem_join,join_columns,forall_and,and_assoc,lhs,rhs]

omit [Fintype K] [Fintype I] in
lemma dist_columns (hd : Far C (3*g)) (Y X Z : I → J → K)
    (hx : ∀ i, X i ∈ C) (hz : ∀ i, Z i ∈ C) (hne : X ≠ Z) :
    3*g ≤ (columns Y X).card + (columns Y Z).card := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  apply (hd _ (C.sub_mem (hx i) (hz i)) (sub_ne_zero.mpr hi)).trans
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro j hj
  have he := sub_ne_zero.mp (mem_supp.mp hj)
  by_cases hx' : X i j = Y i j
  · exact mem_union_right _ (mem_columns.mpr ⟨i,fun h => he (hx'.trans h.symm)⟩)
  · exact mem_union_left _ (mem_columns.mpr ⟨i,hx'⟩)

lemma share_half (hg : 0 < g) (hd : Far C (3*g)) (hd' : Far D (3*g))
    {Y X Z : I → J ⊕ J' → K} (hx : X ∈ words (joinCode C D) g Y)
    (hz : Z ∈ words (joinCode C D) g Y) : lhs X = lhs Z ∨ rhs X = rhs Z := by
  obtain ⟨h1,h2,h3⟩ := join_members.mp hx
  obtain ⟨h4,h5,h6⟩ := join_members.mp hz
  by_contra! h
  have := dist_columns hd (lhs Y) _ _ h1 h4 h.1
  have := dist_columns hd' (rhs Y) _ _ h2 h5 h.2
  omega

omit [Field K] [Fintype K] [Fintype I] [Fintype J] [Fintype J'] in
/-- A set of pairs differing in at most one component admits an injective projection. -/
lemma project_half (S : Finset (I → J ⊕ J' → K))
    (h : ∀ X ∈ S, ∀ Z ∈ S, lhs X = lhs Z ∨ rhs X = rhs Z) :
    Set.InjOn lhs (S : Set (I → J ⊕ J' → K)) ∨ Set.InjOn rhs (S : Set (I → J ⊕ J' → K)) := by
  by_cases he : Set.InjOn lhs (S : Set (I → J ⊕ J' → K))
  · exact Or.inl he
  right
  unfold Set.InjOn at he
  push Not at he
  obtain ⟨X,hX,Z,hZ,hxz,hne⟩ := he
  have fixed (A) (hA : A ∈ S) : lhs X = lhs A := by
    by_contra ha
    have hb : lhs Z ≠ lhs A := fun e => ha (hxz.trans e)
    exact hne (halves_ext hxz (((h X hX A hA).resolve_left ha).trans
      ((h Z hZ A hA).resolve_left hb).symm))
  exact fun A ha B hb hr => halves_ext ((fixed A ha).symm.trans (fixed B hb)) hr

lemma join_upper (hg : 0 < g) (hd : Far C (3*g)) (hd' : Far D (3*g))
    (h : Peak C g I L) (h' : Peak D g I P) (Y : I → J ⊕ J' → K) :
    (words (joinCode C D) g Y).card ≤ max L P := by
  rcases project_half (words (joinCode C D) g Y) (fun _ hx _ hz =>
    share_half hg hd hd' hx hz) with hl|hr
  · apply le_trans _ ((h.1 (lhs Y)).trans (le_max_left _ _))
    apply card_le_card_of_injOn lhs _ hl
    intro X hx
    obtain ⟨hc,_,hb⟩ := join_members.mp hx
    exact mem_words.mpr ⟨hc,by omega⟩
  · apply le_trans _ ((h'.1 (rhs Y)).trans (le_max_right _ _))
    apply card_le_card_of_injOn rhs _ hr
    intro X hx
    obtain ⟨_,hc,hb⟩ := join_members.mp hx
    exact mem_words.mpr ⟨hc,by omega⟩

omit [Field K] [Fintype K] [Fintype I] in
lemma equal_columns (Y : I → J → K) : columns Y Y = ∅ := by ext; simp

theorem join_peak (hg : 0 < g) (hd : Far C (3*g)) (hd' : Far D (3*g))
    (h : Peak C g I L) (h' : Peak D g I P) :
    Peak (joinCode C D) g I (max L P) := by
  refine ⟨join_upper hg hd hd' h h',?_⟩
  rcases le_total P L with hp|hp
  · rw [max_eq_left hp]
    obtain ⟨Y,hY⟩ := h.2
    refine ⟨appendRows Y 0,hY.trans ?_⟩
    apply card_le_card_of_injOn (fun X => appendRows X 0)
    · intro X hX
      obtain ⟨hc,hb⟩ := mem_words.mp hX
      apply join_members.mpr
      refine ⟨hc,fun _ => D.zero_mem,?_⟩
      change (columns Y X).card + (columns (0 : I → J' → K) 0).card ≤ 2*g
      simpa [equal_columns]
    · exact fun _ _ _ _ he => congrArg lhs he
  · rw [max_eq_right hp]
    obtain ⟨Y,hY⟩ := h'.2
    refine ⟨appendRows 0 Y,hY.trans ?_⟩
    apply card_le_card_of_injOn (fun X => appendRows 0 X)
    · intro X hX
      obtain ⟨hc,hb⟩ := mem_words.mp hX
      apply join_members.mpr
      refine ⟨fun _ => C.zero_mem,hc,?_⟩
      change (columns (0 : I → J → K) 0).card + (columns Y X).card ≤ 2*g
      simpa [equal_columns]
    · exact fun _ _ _ _ he => congrArg rhs he

end
end Interleaved.Threshold
