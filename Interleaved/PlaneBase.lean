import Mathlib.Algebra.Module.Pi
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Error coordinates for a linear code

An array of errors has prescribed row syndromes. All supports count columns.
The field and the column set are finite. No finiteness of the ambient
syndrome space is needed.
-/

namespace Interleaved.Plane
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000
variable {K I J V : Type*} [Field K] [Fintype J] [AddCommGroup V] [Module K V]

def supp (e : J → K) : Finset J := univ.filter fun j => e j ≠ 0

def joint (R : I → J → K) : Finset J := univ.filter fun j => ∃ i, R i j ≠ 0

def Dist (H : (J → K) →ₗ[K] V) (g : ℕ) : Prop :=
  ∀ e, H e = 0 → e ≠ 0 → 3*g ≤ (supp e).card

def Scalar [Fintype K] (H : (J → K) →ₗ[K] V) (g L : ℕ) : Prop :=
  ∀ v, (univ.filter fun e => H e = v ∧ (supp e).card ≤ 2*g).card ≤ L

def ball [Fintype I] [Fintype K] (H : (J → K) →ₗ[K] V) (s : I → V) (g : ℕ) :
    Finset (I → J → K) :=
  univ.filter fun R => (∀ i, H (R i) = s i) ∧ (joint R).card ≤ 2*g

def dir (k : Type*) [Field k] [Module k V] (s t : V) : Option k → V
  | none => t
  | some a => s + a • t

def Indep (s t : V) (k : Type*) [Field k] [Module k V] :=
  ∀ x y : k, x • s + y • t = 0 → x = 0 ∧ y = 0

def Complete (H : (J → K) →ₗ[K] V) (U : Submodule K V) (g : ℕ) : Prop :=
  ∃ (s t : V) (e : Option K → J → K),
    Indep s t K ∧
    (∀ v, v ∈ U ↔ ∃ x y : K, v = x • s + y • t) ∧
    (∀ i, H (e i) = dir K s t i) ∧
    (∀ i, (supp (e i)).card = g) ∧
    ∀ i j, i ≠ j → Disjoint (supp (e i)) (supp (e j))

@[simp] theorem mem_supp {e : J → K} {j : J} : j ∈ supp e ↔ e j ≠ 0 := by simp [supp]

@[simp] theorem mem_joint {R : I → J → K} {j : J} : j ∈ joint R ↔ ∃ i, R i j ≠ 0 := by
  simp [joint]

@[simp] theorem mem_ball [Fintype I] [Fintype K] {H : (J → K) →ₗ[K] V}
    {s : I → V} {g : ℕ} {R : I → J → K} :
    R ∈ ball H s g ↔ (∀ i, H (R i) = s i) ∧ (joint R).card ≤ 2*g := by simp [ball]

lemma row_sub (R : I → J → K) (i : I) : supp (R i) ⊆ joint R :=
  fun _ hj => mem_joint.mpr ⟨i,mem_supp.mp hj⟩

lemma supp_zero : supp (0 : J → K) = ∅ := by ext; simp

lemma supp_nonempty {e : J → K} (h : e ≠ 0) : (supp e).Nonempty := by
  by_contra! hn
  apply h
  ext j
  by_contra hne
  exact (show j ∉ supp e by simp [hn]) (mem_supp.mpr hne)

lemma supp_smul (a : K) (e : J → K) : supp (a • e) ⊆ supp e := by
  intro j hj
  simp only [mem_supp,Pi.smul_apply,smul_eq_mul,mul_ne_zero_iff] at hj ⊢
  exact hj.2

lemma supp_smul_eq {a : K} (ha : a ≠ 0) (e : J → K) : supp (a • e) = supp e := by
  ext j; simp [ha]

lemma supp_add (e f : J → K) : supp (e+f) ⊆ supp e ∪ supp f := by
  intro j hj
  simp only [mem_supp, Pi.add_apply, mem_union] at *
  by_contra! h
  exact hj (by simp [h.1,h.2])

lemma supp_sub (e f : J → K) : supp (e-f) ⊆ supp e ∪ supp f := by
  intro j hj
  simp only [mem_supp, Pi.sub_apply, mem_union] at *
  by_contra! h
  exact hj (by simp [h.1,h.2])

variable {H : (J → K) →ₗ[K] V} {g : ℕ} {x y : J → K}

lemma Dist.sep (hd : Dist H g) (h : H x = H y) (hxy : x ≠ y) :
    3*g ≤ (supp x ∪ supp y).card :=
  (hd (x-y) (by simp [h]) (sub_ne_zero.mpr hxy)).trans (card_le_card (supp_sub _ _))

lemma Dist.unique (hd : Dist H g) (h : H x = H y) {T : Finset J} (hx : supp x ⊆ T)
    (hy : supp y ⊆ T) (ht : T.card < 3*g) : x = y := by
  by_contra hne
  exact (not_lt_of_ge ((hd.sep h hne).trans (card_le_card (union_subset hx hy)))) ht

lemma Dist.low (hd : Dist H g) (hg : 0 < g) (h : H x = H y)
    (hx : (supp x).card ≤ g) (hy : (supp y).card ≤ g) : x = y := by
  by_contra hne
  have := (hd.sep h hne).trans (card_union_le _ _)
  omega

/-- The support saturation implication (3). -/
lemma Dist.full (hd : Dist H g) (h : H x = H y) (hne : x ≠ y)
    {T : Finset J} (hx : supp x ⊆ T) (ht : T.card ≤ 2*g) (hy : (supp y).card ≤ g) :
    (supp y).card = g ∧ supp x = T ∧ T.card = 2*g ∧ Disjoint T (supp y) := by
  have sep := hd.sep h hne
  have := card_le_card hx
  have := card_union_add_card_inter (supp x) (supp y)
  have he : supp x = T := eq_of_subset_of_card_le hx (by omega)
  refine ⟨by omega, he, by omega, ?_⟩
  rw [← he, disjoint_iff_inter_eq_empty, ← card_eq_zero]
  omega

end
end Interleaved.Plane
