import Interleaved.Copy
import Interleaved.Maxima

/-!
# Complete planes and embedded Hamming codes

A disjoint block embedding transports every Hamming parity relation to
the quotient by the ambient code. The relations involving the coordinate
directions `0` and `∞` determine all other syndromes.
-/

namespace Interleaved.Threshold
open Finset Plane
open scoped Classical
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [Fintype K]
  {C : Submodule K (J → K)} {g : ℕ} {e : Option K → J → K}

def blockMap (e : Option K → J → K) : (Option K → K) →ₗ[K] (J → K) where
  toFun x := ∑ i, x i • e i
  map_add' := by intros; simp [add_smul,sum_add_distrib]
  map_smul' := by intros; simp [Finset.smul_sum,mul_smul]

omit [Fintype J] in
lemma block_single (e : Option K → J → K) (i : Option K) :
    blockMap e (Pi.single i 1) = e i := by
  change ∑ k, (Pi.single i 1 : Option K → K) k • e k = e i
  rw [sum_eq_single i]
  · simp
  · intro k _ hn; simp [Pi.single_eq_of_ne hn]
  · simp

omit [Fintype J] in
lemma copy_relation (hc : ∀ x ∈ Hamming.code K, (∑ i, x i • e i) ∈ C) (a : K) :
    e (some a) - (e (some 0) + a • e none) ∈ C := by
  let x : Option K → K := Pi.single (some a) 1 - (Pi.single (some 0) 1 + a • Pi.single none 1)
  have hx : x ∈ Hamming.code K := by
    apply Hamming.mem_code.mpr
    simp only [x,map_sub,map_add,map_smul,Hamming.check_single]
    simp [dir]
  have hs : blockMap e x ∈ C := hc x hx
  simpa only [x,map_sub,map_add,map_smul,block_single] using hs

omit [Fintype J] in
lemma copy_syndromes (hc : ∀ x ∈ Hamming.code K, (∑ i, x i • e i) ∈ C) (i : Option K) :
    C.mkQ (e i) = dir K (C.mkQ (e (some 0))) (C.mkQ (e none)) i := by
  cases i with
  | none => rfl
  | some a =>
    have hz : C.mkQ (e (some a) - (e (some 0) + a • e none)) = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact copy_relation hc a
    rw [map_sub,map_add,map_smul,sub_eq_zero] at hz
    exact hz

/-- The relation on directions `1`, `0` and `∞` realizes the distance bound. -/
theorem copy_exact (_hg : 0 < g) (hd : Far C (3*g)) (hc : Copy C g) : Exact C (3*g) := by
  obtain ⟨e,hw,hdis,hrel⟩ := hc
  have h := copy_relation hrel 1
  rw [one_smul] at h
  refine ⟨hd,_,h,?_⟩
  have h0 := hdis (some 0) none (by simp)
  have h1 := hdis (some 1) (some 0) (by simp)
  have h2 := hdis (some 1) none (by simp)
  have h3 : Disjoint (supp (e (some 1))) (supp ((-1 : K) • (e (some 0) + e none))) := by
    apply Disjoint.mono_right (supp_smul _ _)
    rw [block_union h0]
    exact disjoint_union_right.mpr ⟨h1,h2⟩
  have hz : e (some 1) - (e (some 0) + e none) =
      e (some 1) + (-1 : K) • (e (some 0) + e none) := by rw [neg_smul,one_smul,sub_eq_add_neg]
  rw [hz,block_union h3,card_union_of_disjoint h3,supp_smul_eq (neg_ne_zero.mpr one_ne_zero),
    block_union h0,card_union_of_disjoint h0,hw,hw,hw]
  omega

/-- Equivalence between the syndrome and block formulations in §4. -/
theorem plane_iff_copy (hg : 0 < g) (hd : Far C (3*g)) :
    HasPlane C g ↔ Copy C g := by
  constructor
  · rintro ⟨U,s,t,e,_,_,he,hw,hdis⟩
    refine ⟨e,hw,hdis,?_⟩
    intro x hx
    rw [←Submodule.Quotient.mk_eq_zero,←Submodule.mkQ_apply,map_sum]
    simpa only [map_smul,he] using Hamming.check_rel s t hx
  · rintro ⟨e,hw,hdis,hrel⟩
    let s := C.mkQ (e (some 0))
    let t := C.mkQ (e none)
    let U : Submodule K ((J → K) ⧸ C) :=
      { carrier := { v | ∃ a b : K, v = a • s + b • t }
        zero_mem' := ⟨0,0,by simp⟩
        add_mem' := by
          rintro _ _ ⟨a,b,rfl⟩ ⟨c,d,rfl⟩
          exact ⟨a+c,b+d,by rw [add_smul,add_smul,add_add_add_comm]⟩
        smul_mem' := by
          rintro a _ ⟨b,c,rfl⟩
          exact ⟨a*b,a*c,by rw [smul_add,mul_smul,mul_smul]⟩ }
    exact ⟨U,s,t,e,probe_indep hg (far_check hd) (hw _) (hw _) (hdis _ _ (by simp)),
      fun _ => Iff.rfl,copy_syndromes hrel,hw,hdis⟩

end
end Interleaved.Threshold
