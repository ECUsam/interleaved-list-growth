import Interleaved.PlaneBase
import Interleaved.Geometry
import Mathlib.LinearAlgebra.Quotient.Basic

/-! Maxima are taken over all received arrays. The single-row case uses Unit. -/
namespace Interleaved.Threshold
open Finset Plane
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
variable {K I J : Type} [Field K] [Fintype J] [Fintype I] [Fintype K]
  {C : Submodule K (J → K)} {g L P : ℕ}

def words (C : Submodule K (J → K)) (g : ℕ) (Y : I → J → K) :=
  univ.filter fun X => (∀ i, X i ∈ C) ∧ (columns Y X).card ≤ 2*g

def Peak (C : Submodule K (J → K)) (g : ℕ) (I : Type) [Fintype I] (n : ℕ) :=
  (∀ Y : I → J → K, (words C g Y).card ≤ n) ∧
  ∃ Y : I → J → K, n ≤ (words C g Y).card

def Far (C : Submodule K (J → K)) (d : ℕ) :=
  ∀ x ∈ C, x ≠ 0 → d ≤ (supp x).card

def Exact (C : Submodule K (J → K)) (d : ℕ) :=
  Far C d ∧ ∃ x ∈ C, (supp x).card = d

@[simp] lemma mem_words {Y X : I → J → K} :
    X ∈ words C g Y ↔ (∀ i, X i ∈ C) ∧ (columns Y X).card ≤ 2*g := by simp [words]

omit [Field K] [Fintype K] [Fintype I] in
@[simp] lemma mem_columns {X Y : I → J → K} {j : J} :
    j ∈ columns Y X ↔ ∃ i, X i j ≠ Y i j := by simp [columns]

omit [Fintype K] in
lemma far_check (hd : Far C (3*g)) : Dist C.mkQ g := by
  intro x h hx
  exact hd x (by simpa using h) hx

lemma max_unique (h : Peak C g I L) (h' : Peak C g I P) : L = P := by
  obtain ⟨Y,hy⟩ := h.2
  obtain ⟨Z,hz⟩ := h'.2
  exact le_antisymm (hy.trans (h'.1 Y)) (hz.trans (h.1 Z))

lemma copy_scalar [Nonempty I] (h : Peak C g Unit L) (h' : Peak C g I P) : L ≤ P := by
  obtain ⟨Y,hy⟩ := h.2
  obtain ⟨i⟩ := ‹Nonempty I›
  let f : (Unit → J → K) → I → J → K := fun X _ => X ()
  have he : Function.Injective f := by intro X Z e;funext u;exact congrFun e i
  apply hy.trans
  apply le_trans _ (h'.1 (f Y))
  rw [← card_image_of_injective _ he]
  apply card_le_card
  intro X hX
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hX
  obtain ⟨hc,hd⟩ := mem_words.mp hx
  refine mem_words.mpr ⟨fun _ => hc (),le_trans (card_le_card ?_) hd⟩
  intro j hj
  obtain ⟨k,hk⟩ := mem_columns.mp hj
  exact mem_columns.mpr ⟨(),hk⟩

end
end Interleaved.Threshold
