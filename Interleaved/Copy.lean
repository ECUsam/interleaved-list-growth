import Interleaved.Hamming
import Interleaved.Centers

/-! Coordinate permutation, nonzero column rescaling and zero padding are
encoded by disjoint nonzero blocks of size g. -/
namespace Interleaved.Threshold
open Finset Plane
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
variable {K I J : Type} [Field K] [Fintype J] [Fintype I] [Fintype K]
  {C : Submodule K (J → K)} {g L P : ℕ}

def Copy (C : Submodule K (J → K)) (g : ℕ) :=
  ∃ e : Option K → J → K, (∀ i, (supp (e i)).card = g) ∧
    (∀ i j, i ≠ j → Disjoint (supp (e i)) (supp (e j))) ∧
    ∀ x ∈ Hamming.code K, (∑ i, x i • e i) ∈ C

end
end Interleaved.Threshold
