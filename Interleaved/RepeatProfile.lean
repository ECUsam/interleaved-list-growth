import Interleaved.RepeatBase
import Mathlib.Data.Fintype.BigOperators

/-!
# Profiles at a minimizer
A list larger than the ordinary shell bound has total distance at least
twice its size to every center. Equality forces one exceptional position,
one distant word, and sharp constraints on symbol multiplicities.
-/

namespace Interleaved.Repeat
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000

variable {J A : Type*} [Fintype J] [Fintype A] {q g : ℕ} {C P : Finset (J → A)}

def cost (P : Finset (J → A)) (z : J → A) :=
  ∑ x ∈ P, (errors z x).card

def far (P : Finset (J → A)) (z : J → A) :=
  P.filter fun x => 2 < (errors z x).card

def hits (P : Finset (J → A)) (i : J) (a : A) :=
  (P.filter fun x => x i = a).card

def Tight (P : Finset (J → A)) (q : ℕ) (z : J → A) :=
  P.card = q.choose 2 + 2 ∧ (far P z).card ≤ 1 ∧
    ∃ x ∈ P, ∃ j, errors z x = {j}

structure Large (C P : Finset (J → A)) (q : ℕ) : Prop extends Perfect C q where
  sub : P ⊆ C
  three : 3 ≤ q
  many : 1 + q.choose 2 < P.card

lemma Large.five (h : Large C P q) : 5 ≤ P.card := by
  have hq : 3 ≤ q.choose 2 := Nat.choose_le_choose 2 h.three
  have := h.many
  omega

omit [Fintype A] in
lemma erase_bounds (P : Finset (J → A)) (z x : J → A) :
    P.card ≤ (P.erase x).card + 1 ∧ cost (P.erase x) z ≤ cost P z := by
  by_cases hx : x ∈ P
  · have := card_erase_add_one hx
    refine ⟨this.ge,?_⟩
    unfold cost
    rw [← sum_erase_add P _ hx]
    omega
  rw [erase_eq_of_notMem hx]
  exact ⟨by omega,le_rfl⟩

lemma Large.profile (h : Large C P q) (z : J → A) (hb : cost P z ≤ 2*P.card) :
    cost P z = 2*P.card ∧ Tight P q z := by
  rcases covers h.toPerfect z with hz | ⟨x,hx,j,hj⟩
  · have hm : 3*(P.erase z).card ≤ cost (P.erase z) z := by
      have hd : ∀ x ∈ P.erase z, 3 ≤ (errors z x).card := by
        intro x hx
        obtain ⟨hne,hx⟩ := mem_erase.mp hx
        exact h.dist z hz x (h.sub hx) hne.symm
      simpa [cost,mul_comm] using sum_le_sum hd
    have := erase_bounds P z z
    have := h.five
    omega
  let Q := P.erase x
  have h2 (y) (hy : y ∈ Q) : 2 ≤ (errors z y).card := by
    obtain ⟨hne,hy⟩ := mem_erase.mp hy
    by_contra! ht
    exact ht.ne (near_pair h.toPerfect hx hj ht.le (h.sub hy) (Subset.refl _) hne).2.1
  have hd : 2*Q.card + (far Q z).card ≤ cost Q z := by
    have hh : ∀ y ∈ Q, (2 + if 2 < (errors z y).card then 1 else 0) ≤ (errors z y).card := by
      intro y hy
      have := h2 y hy
      split <;> omega
    simpa [sum_add_distrib,mul_comm,cost,far,card_filter] using sum_le_sum hh
  have split : Q.card ≤ q.choose 2 + (far Q z).card := by
    have sub : Q ⊆ C := (erase_subset _ _).trans h.sub
    have hs := shell_le h.toPerfect sub hx hj
    have hu : Q ⊆ shell Q z ∪ far Q z := by
      intro y hy
      rcases (h2 y hy).eq_or_lt with e | lt
      · exact mem_union_left _ (mem_filter.mpr ⟨hy,e.symm⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hy,lt⟩)
    have := (card_le_card hu).trans (card_union_le _ _)
    omega
  have hm := h.many
  have hp : x ∈ P := by
    by_contra hn
    have eq : Q = P := erase_eq_of_notMem hn
    rw [eq] at hd split
    omega
  have e₁ : Q.card + 1 = P.card := card_erase_add_one hp
  have e₂ : cost Q z + 1 = cost P z := by
    unfold cost Q
    rw [← sum_erase_add P _ hp,hj,card_singleton]
  have e₃ : far P z = far Q z := by
    ext y
    by_cases e : y = x
    · subst y; simp [far,Q,hj]
    · simp [far,Q,e]
  exact ⟨by omega,by omega,by rw [e₃];omega,x,hp,j,hj⟩

lemma Large.cost_le (h : Large C P q) (z : J → A) : 2*P.card ≤ cost P z := by
  by_contra! ht
  exact ht.ne (h.profile z ht.le).1

omit [Fintype A] in
lemma split_far {z : J → A} (ht : Tight P q z) (p : (J → A) → Prop) [DecidablePred p] :
    (P.filter p).card ≤ ((P.filter p).filter fun x => (errors z x).card ≤ 2).card + 1 := by
  have hs : P.filter p ⊆ ((P.filter p).filter fun x => (errors z x).card ≤ 2) ∪ far P z := by
    intro x hx
    rcases le_or_gt (errors z x).card 2 with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp hx).1,h⟩)
  exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left ht.2.1 _))

lemma Large.alternative (h : Large C P q) {z : J → A} (ht : Tight P q z)
    {i : J} {a : A} (ne : a ≠ z i) : hits P i a ≤ 2 := by
  apply (split_far ht (fun x => x i = a)).trans
  apply Nat.add_le_add_right _ 1
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨hx,hx2⟩ := mem_filter.mp hx
  obtain ⟨hx,ex⟩ := mem_filter.mp hx
  obtain ⟨hy,hy2⟩ := mem_filter.mp hy
  obtain ⟨hy,ey⟩ := mem_filter.mp hy
  exact common_letter h.toPerfect (h.sub hx) (h.sub hy) hx2 hy2
    (by rw [ex];exact ne) (ex.trans ey.symm)

lemma Large.multiplicity (h : Large C P q) {z : J → A} (ht : Tight P q z) (i : J) :
    P.card ≤ hits P i (z i) + q := by
  let T := P.filter fun x => x i ≠ z i
  have hm : hits P i (z i) + T.card = P.card :=
    card_filter_add_card_filter_not (s := P) (fun x => x i = z i)
  have hu : (T.filter fun x => (errors z x).card ≤ 2).card ≤
      ((univ : Finset A).erase (z i)).card := by
    apply card_le_card_of_injOn (fun x => x i)
    · intro x hx
      exact mem_erase.mpr ⟨(mem_filter.mp (mem_filter.mp hx).1).2,mem_univ _⟩
    intro x hx y hy e
    obtain ⟨hx,hx2⟩ := mem_filter.mp hx
    obtain ⟨hx,ex⟩ := mem_filter.mp hx
    obtain ⟨hy,hy2⟩ := mem_filter.mp hy
    have hy := (mem_filter.mp hy).1
    exact common_letter h.toPerfect (h.sub hx) (h.sub hy) hx2 hy2 ex e
  rw [card_erase_of_mem (mem_univ _),card_univ,h.fieldSize] at hu
  have hv : T.card ≤ q-1+1 :=
    (split_far ht (fun x => x i ≠ z i)).trans (Nat.add_le_add_right hu 1)
  have := h.three
  omega

lemma Large.exceptional (h : Large C P q) {z x : J → A} (ht : Tight P q z)
    (hx : x ∈ P) {j : J} (hj : errors z x = {j}) : 2 < hits P j (z j) := by
  let T := P.filter fun y => y j ≠ z j
  have hm : hits P j (z j) + T.card = P.card :=
    card_filter_add_card_filter_not (s := P) (fun y => y j = z j)
  have hs : (T.filter fun y => (errors z y).card ≤ 2) ⊆ ({x} : Finset (J → A)) := by
    intro y hy
    obtain ⟨hy,hy2⟩ := mem_filter.mp hy
    obtain ⟨hy,ey⟩ := mem_filter.mp hy
    apply mem_singleton.mpr
    by_contra ne
    exact (near_pair h.toPerfect (h.sub hx) hj hy2 (h.sub hy) (Subset.refl _) ne).2.2
      (bad.mpr ey)
  have he := card_le_card hs
  rw [card_singleton] at he
  have hv : T.card ≤ 1+1 :=
    (split_far ht (fun y => y j ≠ z j)).trans (Nat.add_le_add_right he 1)
  have := h.five
  omega

end
end Interleaved.Repeat
