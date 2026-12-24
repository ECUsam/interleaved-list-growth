import Interleaved.PlaneGrowth
import Interleaved.Probes

/-!
# Theorem 6. Classification at the first growth threshold

The list is expressed in error coordinates. `H` can be any linear check
map with the stated kernel distance. Its codomain need not be finite.
-/

namespace Interleaved.Plane
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000
variable {K I J V : Type*} [Field K] [Fintype J] [AddCommGroup V] [Module K V]
variable {H : (J → K) →ₗ[K] V} {g L : ℕ} {s t : V} {x y : J → K} {T : Finset J}

variable [Fintype K] [Fintype I] {S : I → V}

/-- Every list larger than the scalar bound comes from a complete plane. -/
theorem growth (hg : 0 < g) (hd : Dist H g) (hl : Scalar H g L)
    (hp : L < (ball H S g).card) : Complete H (Submodule.span K (Set.range S)) g := by
  obtain ⟨s,t,hind,hspan⟩ := growth_basis hg hd hl hp
  have hdU (i : Option K) : dir K s t i ∈ Submodule.span K (Set.range S) := by
    apply (hspan _).mpr
    cases i with
    | none => exact ⟨0,1,by simp [dir]⟩
    | some a => exact ⟨1,a,by simp [dir]⟩
  choose e he hw using fun i => all_low hd hl hp _ (hdU i)
  have hU (i : Option K) : H (e i) ∈ Submodule.span K (Set.range S) := he i ▸ hdU i
  have weight (i : Option K) : (supp (e i)).card = g := by
    refine le_antisymm (hw i) (le_of_not_gt ?_)
    intro h
    have hz := no_tiny hd hl hp (hU i) h
    have hzero : dir K s t i = 0 := by rw [←he,hz,map_zero]
    cases i with
    | none => exact one_ne_zero (hind 0 1 (by simpa [dir] using hzero)).2
    | some a => exact one_ne_zero (hind 1 a (by simpa [dir] using hzero)).1
  have hdis : Disjoint (supp (e (some 0))) (supp (e none)) := by
    by_contra hn
    obtain ⟨a,ha⟩ := overlap hg hd hl hp (hU _) (hU _) (hw _) (hw _) hn
    have heq : s = a • t := by simpa [he,dir] using congrArg H ha
    exact one_ne_zero (hind 1 (-a) (by simp [heq])).1
  have h := probe_blocks (A := univ) (e := e) (s := s) (t := t) hg hd
    (fun i _ => ⟨he i,hw i⟩) (mem_univ _) (mem_univ _) (weight _) (weight _) hdis
  exact ⟨s,t,e,hind,hspan,he,weight,fun i j => h.2 i (mem_univ _) j (mem_univ _)⟩

/-- Exact count in the growth case. The converse is `complete_count`. -/
theorem growth_count (hg : 0 < g) (hd : Dist H g) (hl : Scalar H g L)
    (hp : L < (ball H S g).card) :
    (ball H S g).card = (Fintype.card K + 1).choose 2 :=
  complete_count hg hd (growth hg hd hl hp)

end
end Interleaved.Plane
