import Interleaved.RepeatProfile

/-!
# Layers of a repeated center

We compare different layers by changing a single letter. This also proves
the parity constraint, without a case analysis on the third-distance word.
-/

namespace Interleaved.Repeat
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000

variable {J A : Type*} [Fintype J] [Fintype A] {q g : ℕ} {C P : Finset (J → A)}

def changed (z : J → A) (i : J) (a : A) := fun k => if k = i then a else z k

def layer (r : J × Fin g → A) (t : Fin g) (i : J) := r (i,t)

omit [Fintype A] in
lemma dist_layers (r : J × Fin g → A) (x : J → A) :
    (errors r (rep g x)).card = ∑ t, (errors (layer r t) x).card := by
  simp only [errors,card_filter,Fintype.sum_prod_type]
  rw [sum_comm]
  rfl

omit [Fintype A] in
lemma dist_change (x z : J → A) (i : J) (a : A) :
    (errors (changed z i a) x).card + (if x i = a then 1 else 0)
    = (errors z x).card + (if x i = z i then 1 else 0) := by
  have h (b : A) :
      (errors (changed z i b) x).card + (if x i = b then 1 else 0)
      = ((errors z x).erase i).card + 1 := by
    let T := errors (changed z i b) x
    have he : T.erase i = (errors z x).erase i := by
      ext j
      by_cases e : j = i
      · simp [e]
      · simp [T,changed,e]
    rw [← he]
    by_cases eb : x i = b
    · have hi : i ∉ T := by simp [T,changed,eb]
      rw [erase_eq_of_notMem hi];simp [eb,T]
    · have hi : i ∈ T := by simp [T,changed,eb]
      rw [card_erase_add_one hi];simp [eb,T]
  have e : changed z i (z i) = z := by
    funext j
    by_cases ej : j = i <;> simp [changed,ej]
  have := (h a).trans (h (z i)).symm
  rwa [e] at this

omit [Fintype A] in
lemma sum_change {T : Type*} (S : Finset T) (f : T → J → A) (z : J → A) (i : J) (a : A) :
    (∑ t ∈ S, (errors (changed z i a) (f t)).card) + (S.filter fun t => f t i = a).card =
    (∑ t ∈ S, (errors z (f t)).card) + (S.filter fun t => f t i = z i).card := by
  rw [card_filter,card_filter,← sum_add_distrib,← sum_add_distrib]
  exact sum_congr rfl fun t _ => dist_change (f t) z i a

lemma Large.mode (h : Large C P q) {z : J → A} (he : cost P z = 2 * P.card)
    (i : J) (a : A) : hits P i a ≤ hits P i (z i) ∧
      (hits P i a = hits P i (z i) → cost P (changed z i a) = 2 * P.card) := by
  have hc : cost P (changed z i a) + hits P i a = cost P z + hits P i (z i) :=
    sum_change P id z i a
  have := h.cost_le (changed z i a)
  omega

lemma Large.saturated (h : Large C P q) {r : J × Fin g → A}
    (hb : ∀ x ∈ P, (errors r (rep g x)).card ≤ 2*g) :
    (∀ t, cost P (layer r t) = 2*P.card) ∧
    (∀ x ∈ P, (∑ t, (errors (layer r t) x).card) = 2*g) := by
  have h₁ : ∀ t ∈ (univ : Finset (Fin g)), 2*P.card ≤ cost P (layer r t) :=
    fun t _ => h.cost_le _
  have h₂ : ∀ x ∈ P, (∑ t, (errors (layer r t) x).card) ≤ 2*g :=
    fun x hx => by rw [← dist_layers]; exact hb _ hx
  have hc : (∑ _t : Fin g, 2*P.card) = ∑ _x ∈ P, 2*g := by simp; ring
  have hs : (∑ t, cost P (layer r t)) = ∑ x ∈ P, ∑ t, (errors (layer r t) x).card := by
    unfold cost
    rw [sum_comm]
  have he := (sum_le_sum h₁).antisymm (hs.le.trans ((sum_le_sum h₂).trans hc.ge))
  exact ⟨fun t => ((sum_eq_sum_iff_of_le h₁).mp he t (mem_univ t)).symm,
    (sum_eq_sum_iff_of_le h₂).mp (hs.symm.trans (he.symm.trans hc))⟩

omit [Fintype A] in
lemma dist_one_more {x z w : J → A} {j : J} (he : errors z x = {j}) (hj : w j = z j) :
    (errors w x).card = (errors z w).card + 1 := by
  have hi : j ∉ errors z w := by simp [hj]
  have eq : errors w x = insert j (errors z w) := by
    ext i
    by_cases e : i=j
    · subst i
      have hn : x j ≠ z j := bad.mp (by rw [he];simp)
      simp [hj,hn]
    · have hx : x i = z i := by
        by_contra hn
        have hm := bad.mpr hn
        rw [he] at hm
        exact e (mem_singleton.mp hm)
      simp [e,hx,ne_comm]
  rw [eq,card_insert_of_notMem hi]

lemma Large.to_layers (h : Large C P q) {r : J × Fin g → A}
    (hb : ∀ x ∈ P, (errors r (rep g x)).card ≤ 2*g)
    {z : J → A} (he : cost P z = 2*P.card) :
    (∑ t, (errors z (layer r t)).card) = g := by
  obtain ⟨hs,hx⟩ := h.saturated hb
  have ht := (h.profile z he.le).2
  obtain ⟨x,hp,j,hj⟩ := ht.2.2
  have hu := h.exceptional ht hp hj
  have eq : ∀ t, (errors (layer r t) x).card = (errors z (layer r t)).card + 1 := by
    intro t
    apply dist_one_more hj
    by_contra ne
    have hd := h.alternative ht ne
    have := (h.mode (hs t) j (z j)).1
    omega
  have sum := hx x hp
  simp only [eq,sum_add_distrib,sum_const,card_univ,Fintype.card_fin] at sum
  simp at sum
  omega

end
end Interleaved.Repeat
