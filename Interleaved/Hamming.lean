import Interleaved.PlanePairs
import Interleaved.RepeatBase
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.BigOperators.GroupWithZero.Action

/-!
# The canonical projective-line check matrix

The coordinates index the `q+1` directions. The check matrix is written
using `Plane.dir`, so that the same relations transport to any complete plane.
-/

namespace Interleaved.Hamming
open Finset Plane
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K]

def check (K : Type*) [Field K] [Fintype K] : (Option K → K) →ₗ[K] K × K where
  toFun x := ∑ i, x i • dir K ((1,0) : K × K) (0,1) i
  map_add' := by intros; simp [add_smul, sum_add_distrib]
  map_smul' := by intros; simp [Finset.smul_sum,mul_smul]

def code (K : Type*) [Field K] [Fintype K] : Finset (Option K → K) :=
  univ.filter fun x => check K x = 0

@[simp] lemma mem_code {x : Option K → K} : x ∈ code K ↔ check K x = 0 := by simp [code]

lemma check_apply (x : Option K → K) : check K x = ∑ i, x i • dir K ((1,0) : K × K) (0,1) i := rfl

theorem check_single (i : Option K) :
    check K (Pi.single i 1) = dir K ((1,0) : K × K) (0,1) i := by
  rw [check_apply,Finset.sum_eq_single i]
  · simp
  · intro j _ h; simp [Pi.single_eq_of_ne h]
  · simp

section Relations
variable {V : Type*} [AddCommGroup V] [Module K V]

/-- Transport parity-check relations to a pair of syndromes. -/
theorem check_rel (s t : V) {x : Option K → K} (hx : x ∈ code K) :
    ∑ i, x i • dir K s t i = 0 := by
  let f : K × K →ₗ[K] V :=
    { toFun := fun z => z.1 • s + z.2 • t
      map_add' := by intros; simp [add_smul,add_add_add_comm]
      map_smul' := by intros; simp [mul_smul,smul_add] }
  have h (i : Option K) : f (dir K ((1,0) : K × K) (0,1) i) = dir K s t i := by
    cases i <;> simp [dir,f]
  have hz := congrArg f (mem_code.mp hx)
  rw [check_apply,map_sum,map_zero] at hz
  simpa only [map_smul,h] using hz
end Relations

omit [Fintype K] in
lemma independent {i j : Option K} (hne : i ≠ j) :
    Indep (dir K ((1,0) : K × K) (0,1) i) (dir K ((1,0) : K × K) (0,1) j) K := by
  intro a b h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  match i,j with
  | none,none => exact (hne rfl).elim
  | none,some y =>
    simp [dir] at h1 h2
    exact ⟨by simpa [h1] using h2,h1⟩
  | some x,none =>
    simp [dir] at h1 h2
    exact ⟨h1,by simpa [h1] using h2⟩
  | some x,some y =>
    simp [dir] at h1 h2
    have hb : b = -a := eq_neg_of_add_eq_zero_right h1
    rw [hb,neg_mul,←sub_eq_add_neg,←mul_sub] at h2
    have hn : x - y ≠ 0 := sub_ne_zero.mpr (fun eq => hne (congrArg some eq))
    have ha := (mul_eq_zero.mp h2).resolve_right hn
    exact ⟨ha,by simp [hb,ha]⟩

/-- No nonzero codeword is supported on two or fewer coordinates. -/
lemma kernel_small {x : Option K → K} (hx : check K x = 0) (hw : (supp x).card ≤ 2) :
    x = 0 := by
  have hc : 2 ≤ Fintype.card (Option K) := by
    rw [Fintype.card_option]
    have := Fintype.one_lt_card (α := K)
    omega
  obtain ⟨T,hT,hcard⟩ := exists_superset_card_eq hw hc
  obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp hcard
  have hzero (k : Option K) (hk : k ∉ ({i,j} : Finset (Option K))) : x k = 0 := by
    by_contra hn
    exact hk (hT (mem_supp.mpr hn))
  have h : ∑ k ∈ ({i,j} : Finset (Option K)), x k • dir K ((1,0) : K × K) (0,1) k = 0 := by
    rw [sum_subset (subset_univ _) (fun k _ hk => by rw [hzero k hk,zero_smul])]
    exact hx
  rw [sum_pair hij] at h
  obtain ⟨hi,hj⟩ := independent hij _ _ h
  ext k
  by_cases e : k ∈ ({i,j} : Finset (Option K))
  · simp only [mem_insert, mem_singleton] at e
    rcases e with rfl|rfl
    · exact hi
    · exact hj
  · exact hzero k e

/-- Two distinct columns suffice to realize any prescribed syndrome. -/
lemma on_pair {i j : Option K} (hij : i ≠ j) (u : K × K) :
    u ∈ onCols (check K) {i,j} := by
  let U := onCols (check K) {i,j}
  have col (k : Option K) (hk : k ∈ ({i,j} : Finset (Option K))) :
      dir K ((1,0) : K × K) (0,1) k ∈ U := by
    refine ⟨Pi.single k 1,check_single k,?_⟩
    intro l hl
    by_cases he : l = k
    · exact he.symm ▸ hk
    · exact (mem_supp.mp hl (Pi.single_eq_of_ne he _)).elim
  obtain ⟨h₁,h₂⟩ := dirs_span hij (col i (by simp)) (col j (by simp))
  have hu : u.1 • ((1,0) : K × K) + u.2 • ((0,1) : K × K) = u := by ext <;> simp
  exact hu ▸ U.add_mem (U.smul_mem u.1 h₁) (U.smul_mem u.2 h₂)

/-- The Hamming code satisfies the two-erasure interface of Lemma 7. -/
theorem perfect : Repeat.Perfect (code K) (Fintype.card K) where
  fieldSize := rfl
  length := Fintype.card_option
  size := Fintype.one_lt_card
  dist := by
    intro x hx y hy hne
    have he : errors x y = supp (y-x) := by
      ext i; simp [sub_ne_zero]
    rw [he]
    by_contra! h
    exact hne (sub_eq_zero.mp (kernel_small (x := y-x)
      (by rw [map_sub,mem_code.mp hy,mem_code.mp hx,sub_self]) (by omega))).symm
  recover := by
    intro S hs z
    obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp hs
    obtain ⟨e,he,hsub⟩ := on_pair hij (check K z)
    refine ⟨z-e,mem_code.mpr (by rw [map_sub,he,sub_self]),?_⟩
    intro k hk
    have ez : e k = 0 := by
      by_contra h
      exact hk (hsub (mem_supp.mpr h))
    simp [ez]

end
end Interleaved.Hamming
