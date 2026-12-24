import Interleaved.Probes
import Interleaved.PlanePairs

/-! Full probe success recovers every possible union of error columns. -/
namespace Interleaved.Plane
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
variable {K I J V : Type*} [Field K] [Fintype J] [AddCommGroup V] [Module K V]
variable {H : (J → K) →ₗ[K] V} {g L : ℕ}

theorem probe_reconstruct [Fintype I] [Fintype K] (s : I → V) (i j : I) (e f : J → K)
    (hi : H e = s i) (hj : H f = s j) (ei : (supp e).card = g) (fj : (supp f).card = g)
    (hd : Disjoint (supp e) (supp f)) (hg : 0 < g) (hD : Dist H g)
    (A : Finset (Option K)) (e' : Option K → J → K)
    (hA : ∀ a ∈ A, H (e' a) = dir K (s i) (s j) a ∧ (supp (e' a)).card ≤ g)
    (h0 : some 0 ∈ A) (h1 : none ∈ A) :
    A = univ → ∀ R ∈ ball H s g, ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧
      joint R = supp (e' a) ∪ supp (e' b) := by
  have ez := hD.low hg (show H (e' (some 0)) = H e by simp [(hA _ h0).1,dir,hi])
    (hA _ h0).2 ei.le
  have et := hD.low hg (show H (e' none) = H f by simp [(hA _ h1).1,dir,hj]) (hA _ h1).2 fj.le
  obtain ⟨hw,hdis⟩ := probe_blocks hg hD hA h0 h1 (by rw [ez,ei]) (by rw [et,fj])
    (by rw [ez,et]; exact hd)
  rintro rfl' R hR
  subst A
  have hind := probe_indep hg hD ei fj hd
  rw [hi,hj] at hind
  obtain ⟨hy,hc⟩ := mem_ball.mp hR
  obtain ⟨a,b,ne,he⟩ := pair_reconstruction hg hD hind
    (e := e') (fun a => (hA a (mem_univ _)).1) (fun a => hw a (mem_univ _))
    (fun a b => hdis a (mem_univ _) b (mem_univ _)) (hy i) (hy j) (row_sub R i) (row_sub R j) hc
  exact ⟨a,mem_univ _,b,mem_univ _,ne,he⟩

end
end Interleaved.Plane
