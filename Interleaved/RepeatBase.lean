import Interleaved.Geometry
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

/-!
# The scalar list of a repeated distance-three perfect code

Coordinates and symbols are arbitrary finite types. All we use of the
Hamming code is its parameters and the fact that two erasures can be filled.
-/

namespace Interleaved.Repeat
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000

variable {J A : Type*} [Fintype J] [Fintype A] {q g : ℕ} {C P : Finset (J → A)}

/-- Maximum in Lemma 7. -/
def target (q g : ℕ) := 1 + q.choose 2 + if q = 3 ∧ 2 ∣ g then 1 else 0

def rep (g : ℕ) (x : J → A) : J × Fin g → A := fun j => x j.1

structure Perfect (C : Finset (J → A)) (q : ℕ) : Prop where
  fieldSize : Fintype.card A = q
  length : Fintype.card J = q+1
  size : 2 ≤ q
  dist : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 3 ≤ (errors x y).card
  recover : ∀ S : Finset J, S.card = 2 → ∀ z : J → A, ∃ x ∈ C, ∀ i, i ∉ S → x i = z i

omit [Fintype A] in
@[simp] lemma bad {z x : J → A} {j : J} : j ∈ errors z x ↔ x j ≠ z j := by
  simp [errors]

lemma dist_union (h : Perfect C q) {x y : J → A} (hx : x ∈ C)
    (hy : y ∈ C) (ne : x ≠ y) {z : J → A} {T : Finset J} (h₁ : errors z x ⊆ T)
    (h₂ : errors z y ⊆ T) : 3 ≤ T.card := by
  apply (h.dist x hx y hy ne).trans
  apply card_le_card
  intro i hi
  by_contra hn
  have ex : x i = z i := by_contra fun e => hn (h₁ (bad.mpr e))
  have ey : y i = z i := by_contra fun e => hn (h₂ (bad.mpr e))
  exact bad.mp hi (ey.trans ex.symm)

omit [Fintype J] in
lemma pair_size {i j : J} (ne : i ≠ j) : ({i,j} : Finset J).card = 2 := by
  simp [ne]

lemma one_away (h : Perfect C q) (j : J) :
    ∃ z : J → A, ∃ x ∈ C, errors z x = {j} := by
  have hn : 1 < Fintype.card J := by rw [h.length]; have := h.size; omega
  have hn' : 1 < Fintype.card A := by rw [h.fieldSize]; exact h.size
  have := Fintype.one_lt_card_iff_nontrivial.mp hn
  have := Fintype.one_lt_card_iff_nontrivial.mp hn'
  obtain ⟨k,hk⟩ := exists_ne j
  obtain ⟨u⟩ := (inferInstance : Nonempty A)
  obtain ⟨x,hx,_⟩ := h.recover {k,j} (pair_size hk) (fun _ => u)
  obtain ⟨a,ha⟩ := exists_ne (x j)
  refine ⟨fun i => if i=j then a else x i,x,hx,?_⟩
  ext i
  by_cases e : i=j
  · subst i; simp [ha.symm]
  · simp [e]

lemma near_pair (h : Perfect C q) {z x : J → A} (hx : x ∈ C)
    {j : J} (hj : errors z x = {j}) {T : Finset J} (ht : T.card ≤ 2)
    {y : J → A} (hy : y ∈ C) (he : errors z y ⊆ T) (hne : y ≠ x) :
    errors z y = T ∧ T.card = 2 ∧ j ∉ T := by
  have h3 := dist_union h hy hx hne (z := z) (T := errors z y ∪ errors z x)
    subset_union_left subset_union_right
  rw [hj] at h3
  have hle := card_le_card he
  have hu := card_union_le (errors z y) {j}
  rw [card_singleton] at hu
  have eq := eq_of_subset_of_card_le he (by omega)
  have heq : T.card = 2 := by omega
  rw [eq] at h3
  refine ⟨eq,heq,fun hjt => ?_⟩
  rw [union_eq_left.mpr (singleton_subset_iff.mpr hjt)] at h3
  omega

lemma find_pair (h : Perfect C q) {z x : J → A} (hx : x ∈ C)
    {j : J} (hj : errors z x = {j}) {T : Finset J} (ht : T.card = 2)
    (hjt : j ∉ T) : ∃ y ∈ C, errors z y = T := by
  obtain ⟨y,hy,agree⟩ := h.recover T ht z
  have he : errors z y ⊆ T := by
    intro i hi
    by_contra hn
    exact bad.mp hi (agree i hn)
  have hne : y ≠ x := by
    intro e
    rw [e,hj] at he
    exact hjt (singleton_subset_iff.mp he)
  exact ⟨y,hy,(near_pair h hx hj ht.le hy he hne).1⟩

def pairs (j : J) := powersetCard 2 ((univ : Finset J).erase j)

lemma n_pairs (h : Perfect C q) (j : J) : (pairs j).card = q.choose 2 := by
  rw [pairs,card_powersetCard,card_erase_of_mem (mem_univ _),card_univ,h.length]
  simp

lemma in_pairs {j : J} {T : Finset J} :
    T ∈ pairs j ↔ T.card = 2 ∧ j ∉ T := by
  rw [pairs,mem_powersetCard]
  constructor
  · rintro ⟨sub,ht⟩
    exact ⟨ht,fun h => (mem_erase.mp (sub h)).1 rfl⟩
  · rintro ⟨ht,hjt⟩
    refine ⟨?_,ht⟩
    intro i hi
    exact mem_erase.mpr ⟨fun e => hjt (e ▸ hi),mem_univ _⟩

/-- The distance-two shell avoiding the exceptional position. -/
def shell (P : Finset (J → A)) (z : J → A) :=
  P.filter fun x => (errors z x).card = 2

lemma shell_inj (h : Perfect C q) (hs : P ⊆ C) (z : J → A) :
    Set.InjOn (errors z) ↑(shell P z) := by
  intro x hx y hy e
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  have hy := (mem_filter.mp hy).1
  by_contra hn
  have := dist_union h (hs hx) (hs hy) hn (z := z) (T := errors z x) (Subset.refl _)
    (by rw [e])
  omega

lemma shell_le (h : Perfect C q) (hs : P ⊆ C) {z x : J → A} (hx : x ∈ C)
    {j : J} (hj : errors z x = {j}) :
    (shell P z).card ≤ q.choose 2 := by
  rw [← n_pairs h j, ← card_image_of_injOn (shell_inj h hs z)]
  apply card_le_card
  intro T ht
  obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
  obtain ⟨hy,he⟩ := mem_filter.mp hy
  have ne : y ≠ x := by
    rintro rfl
    rw [hj,card_singleton] at he
    omega
  exact in_pairs.mpr (near_pair h hx hj he.le (hs hy) (Subset.refl _) ne).2

lemma shell_ge (h : Perfect C q) {z x : J → A} (hx : x ∈ C)
    {j : J} (hj : errors z x = {j}) :
    q.choose 2 ≤ (shell C z).card := by
  rw [← n_pairs h j]
  apply le_trans _ (card_image_le (s := shell C z) (f := errors z))
  apply card_le_card
  intro T hT
  obtain ⟨ht,hn⟩ := in_pairs.mp hT
  obtain ⟨y,hy,e⟩ := find_pair h hx hj ht hn
  exact mem_image.mpr ⟨y, mem_filter.mpr ⟨hy,e ▸ ht⟩,e⟩

lemma common_letter (h : Perfect C q) {z x y : J → A} (hx : x ∈ C) (hy : y ∈ C)
    (ex : (errors z x).card ≤ 2) (ey : (errors z y).card ≤ 2)
    {i : J} (hxi : x i ≠ z i) (hxy : x i = y i) : x = y := by
  have hi : i ∈ errors z x := bad.mpr hxi
  have hj : i ∈ errors z y := bad.mpr (hxy ▸ hxi)
  by_contra hn
  have sub : errors x y ⊆ (errors z x).erase i ∪ (errors z y).erase i := by
    intro j hj'
    have hne : j ≠ i := by
      intro e; subst j; exact bad.mp hj' hxy.symm
    by_cases u : x j = z j
    · exact mem_union_right _ (mem_erase.mpr ⟨hne,bad.mpr
        (fun a => bad.mp hj' (a.trans u.symm))⟩)
    · exact mem_union_left _ (mem_erase.mpr ⟨hne,bad.mpr u⟩)
  have h3 := (h.dist x hx y hy hn).trans ((card_le_card sub).trans (card_union_le _ _))
  rw [card_erase_of_mem hi,card_erase_of_mem hj] at h3
  omega

lemma covers (h : Perfect C q) (z : J → A) : z ∈ C ∨ ∃ x ∈ C, ∃ j, errors z x = {j} := by
  by_cases hz : z ∈ C
  · exact Or.inl hz
  right
  by_contra hn
  have hfull : ∀ x ∈ C, 2 ≤ (errors z x).card := by
    intro x hx
    by_contra! lt
    by_cases he : (errors z x).card = 0
    · have hf : x = z := by
        funext k
        by_contra hne
        have hc := card_pos.mpr (show (errors z x).Nonempty from ⟨k,bad.mpr hne⟩)
        omega
      exact hz (hf ▸ hx)
    exact hn ⟨x,hx,card_eq_one.mp (by omega)⟩
  have hpos : 0 < Fintype.card J := by rw [h.length]; omega
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp hpos
  let S := (univ : Finset J).erase i
  have fill : ∀ k ∈ S, ∃ x ∈ C, errors z x = {i,k} := by
    intro k hk
    have size := pair_size (mem_erase.mp hk).1.symm
    obtain ⟨x,hx,ha⟩ := h.recover {i,k} size z
    refine ⟨x,hx,eq_of_subset_of_card_le ?_ (by rw [size];exact hfull x hx)⟩
    intro j hj
    by_contra hj'
    exact bad.mp hj (ha j hj')
  have : q ≤ q-1 := by
    let U := shell C z |>.filter (fun x => x i ≠ z i)
    have h₁ : S.card ≤ U.card := by
      let f : J → Finset J := fun k => {i,k}
      have inj : Set.InjOn f ↑S := by
        intro k hk l _hl e
        have hm : k ∈ ({i,l} : Finset J) := by
          change k ∈ f l
          rw [← e]; simp [f]
        simpa [(mem_erase.mp hk).1] using hm
      rw [← card_image_of_injOn inj]
      apply le_trans _ (card_image_le (s := U) (f := errors z))
      apply card_le_card
      intro T ht
      obtain ⟨k,hk,rfl⟩ := mem_image.mp ht
      obtain ⟨x,hx,he⟩ := fill k hk
      have ho : x i ≠ z i := bad.mp (by rw [he];simp)
      have hd : (errors z x).card = 2 := by rw [he,pair_size (mem_erase.mp hk).1.symm]
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_filter.mpr ⟨hx,hd⟩,ho⟩,he⟩
    have h₂ : U.card ≤ ((univ : Finset A).erase (z i)).card := by
      apply card_le_card_of_injOn (fun x => x i)
      · intro x hx
        exact mem_erase.mpr ⟨(mem_filter.mp hx).2,mem_univ _⟩
      intro x hx y hy he
      obtain ⟨hx,hxi⟩ := mem_filter.mp hx
      obtain ⟨hx,hx2⟩ := mem_filter.mp hx
      obtain ⟨hy,hy2⟩ := mem_filter.mp (mem_filter.mp hy).1
      exact common_letter h hx hy hx2.le hy2.le hxi he
    have ht := h₁.trans h₂
    unfold S at ht
    rw [card_erase_of_mem (mem_univ i),card_univ,h.length,
      card_erase_of_mem (mem_univ (z i)),card_univ,h.fieldSize] at ht
    simpa using ht
  have := h.size
  omega

end
end Interleaved.Repeat
