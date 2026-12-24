import Interleaved.Centers
import Interleaved.Plane

/-! The centerwise classification implies the exact maximum at every width ≥ 2. -/
namespace Interleaved.Threshold
open Finset Plane
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
variable {K I J : Type} [Field K] [Fintype J] [Fintype I] [Fintype K]
  {C : Submodule K (J → K)} {g L P : ℕ}

def HasPlane (C : Submodule K (J → K)) (g : ℕ) :=
  ∃ U, Complete C.mkQ U g

lemma larger (hg : 0 < g) (hd : Far C (3*g)) (hl : Peak C g Unit L)
    (hp : Peak C g I P) (hlt : L < P) :
    HasPlane C g ∧ P = (Fintype.card K + 1).choose 2 := by
  obtain ⟨Y,hy⟩ := hp.2
  have he := le_antisymm (hp.1 Y) hy
  rw [at_center] at he
  have hh := growth hg (far_check hd) (scalar_check hl) (hlt.trans_eq he.symm)
  exact ⟨⟨_,hh⟩,he.symm.trans (complete_count hg (far_check hd) hh)⟩

lemma plane_lower [Nontrivial I] (hg : 0 < g) (hd : Far C (3*g))
    (hp : Peak C g I P) (hc : HasPlane C g) :
    (Fintype.card K + 1).choose 2 ≤ P := by
  obtain ⟨U,hU⟩ := hc
  obtain ⟨s,t,e,_,hspan,he,_,_⟩ := id hU
  obtain ⟨a,b,ne⟩ := exists_pair_ne I
  let Y (i : I) := if i = a then e (some 0) else e none
  have ea : C.mkQ (Y a) = s := by simp [Y,he,dir]
  have eb : C.mkQ (Y b) = t := by simp [Y,ne.symm,he,dir]
  have eq : Submodule.span K (Set.range (C.mkQ ∘ Y)) = U := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      change C.mkQ (Y i) ∈ U
      rw [hspan]
      by_cases h : i=a
      · exact ⟨1,0,by subst i; simp [ea]⟩
      · exact ⟨0,1,by simp [Y,h,he,dir]⟩
    · intro v hv
      obtain ⟨x,y,rfl⟩ := (hspan v).mp hv
      rw [← ea,← eb]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_range_self a))) (Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_range_self b)))
  apply le_trans _ (hp.1 Y)
  rw [at_center]
  exact (complete_count hg (far_check hd) (by rw [eq];exact hU)).ge

theorem classification [Nontrivial I] (hg : 0 < g) (hd : Far C (3*g))
    (hl : Peak C g Unit L) (hp : Peak C g I P) :
    P = if HasPlane C g then max L ((Fintype.card K + 1).choose 2) else L := by
  have lo := copy_scalar hl hp
  split
  · next hc =>
    have hm := plane_lower hg hd hp hc
    by_cases lt : L < P
    · have := (larger hg hd hl hp lt).2;omega
    · omega
  · next hn =>
    exact le_antisymm (le_of_not_gt fun lt => hn (larger hg hd hl hp lt).1) lo

end
end Interleaved.Threshold
