import Interleaved.Copy
import Interleaved.Repeat

/-!
# Realizing the repeated Hamming threshold

Here the finite code used in Lemma 7 is identified with a submodule of
the actual column space. The map from words before repetition is injective
for positive multiplicity.
-/

namespace Interleaved.Threshold
open Finset Plane
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

variable {K : Type} [Field K] [Fintype K] {g : ℕ}

def repeatedCode (K : Type) [Field K] [Fintype K] (g : ℕ) :
    Submodule K (Option K × Fin g → K) where
  carrier := {w | ∃ x ∈ Hamming.code K, Repeat.rep g x = w}
  zero_mem' := ⟨0,by simp,rfl⟩
  add_mem' := by
    rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨x+y,by simp [Hamming.mem_code.mp hx,Hamming.mem_code.mp hy],rfl⟩
  smul_mem' := by
    rintro a _ ⟨x,hx,rfl⟩
    exact ⟨a • x,by simp [Hamming.mem_code.mp hx],rfl⟩

lemma repeated_far : Far (repeatedCode K g) (3*g) := by
  rintro _ ⟨x,hx,rfl⟩ ne
  have hx' : x ≠ 0 := by
    rintro rfl
    exact ne rfl
  have hs : 3 ≤ (supp x).card := by
    by_contra! he
    exact hx' (Hamming.kernel_small (Hamming.mem_code.mp hx) (by omega))
  have he : supp (Repeat.rep g x) = supp x ×ˢ (univ : Finset (Fin g)) := by
    ext j
    simp [Repeat.rep]
  rw [he,card_product,card_univ,Fintype.card_fin]
  exact Nat.mul_le_mul_right g hs

lemma repeated_count (hg : 0 < g) (Y : Unit → Option K × Fin g → K) :
    (words (repeatedCode K g) g Y).card =
      ((Hamming.code K).filter fun x => (errors (Y ()) (Repeat.rep g x)).card ≤ 2*g).card := by
  rw [scalar_word]
  symm
  apply card_bij (fun x _ => Repeat.rep g x)
  · intro x hx
    obtain ⟨hx,hb⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨?_,⟨x,hx,rfl⟩,hb⟩
    simp
  · intro x _ y _ e
    funext j
    exact congrFun e (j,⟨0,hg⟩)
  intro w hw
  obtain ⟨_,⟨x,hx,rfl⟩,hb⟩ := mem_filter.mp hw
  exact ⟨x,mem_filter.mpr ⟨hx,hb⟩,rfl⟩

lemma repeated_peak (hg : 0 < g) :
    Peak (repeatedCode K g) g Unit (Repeat.target (Fintype.card K) g) := by
  have h := Hamming.perfect (K := K)
  refine ⟨fun Y => ?_,?_⟩
  · rw [repeated_count hg]
    exact Repeat.upper h hg (Y ())
  obtain ⟨z,hz⟩ := Repeat.attained h hg
  exact ⟨fun _ => z,((repeated_count hg _).trans hz).ge⟩

lemma repeated_copy : Copy (repeatedCode K g) g := by
  let e : Option K → Option K × Fin g → K := fun i u => if u.1 = i then 1 else 0
  have hs : ∀ i, supp (e i) = ({i} : Finset (Option K)) ×ˢ (univ : Finset (Fin g)) := by
    intro i
    ext u
    simp only [mem_product,mem_supp,mem_singleton,mem_univ,and_true]
    by_cases h : u.1 = i <;> simp [e,h]
  refine ⟨e,?_,?_,?_⟩
  · intro i; simp [hs]
  · intro i j ne
    rw [hs,hs]
    apply disjoint_left.mpr
    intro u hi hj
    have hi := mem_singleton.mp (mem_product.mp hi).1
    have hj := mem_singleton.mp (mem_product.mp hj).1
    exact ne (hi.symm.trans hj)
  intro x hx
  refine ⟨x,hx,?_⟩
  funext u
  rw [Finset.sum_apply]
  simp [Repeat.rep,e]

/-- The Hamming summand used in the existence direction of Theorem 8. -/
theorem hamming_code (K : Type) [Field K] [Fintype K] {g : ℕ} (hg : 0 < g) :
    ∃ C : Submodule K (Option K × Fin g → K),
      Far C (3*g) ∧ Peak C g Unit (Repeat.target (Fintype.card K) g) ∧ Copy C g :=
  ⟨repeatedCode K g,repeated_far,repeated_peak hg,repeated_copy⟩

end
end Interleaved.Threshold
