import Interleaved.DecoderHeavy

/-!
# The all-low branch without a disjoint pair
-/

namespace Interleaved.Decoder
open Finset Plane
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000

variable {K I J V : Type*} [Field K] [Fintype K] [Fintype I] [Fintype J]
  [AddCommGroup V] [Module K V] {H : (J → K) →ₗ[K] V}
  {C : Finset (J → K)} {g L : ℕ} {O : Oracle J K} {Y E R : I → J → K}

def tops (E : I → J → K) (g : ℕ) := univ.filter fun i => (supp (E i)).card = g

def opposite (E : I → J → K) (g : ℕ) :=
  ((tops E g) ×ˢ (tops E g)).filter fun p => Disjoint (supp (E p.1)) (supp (E p.2))

/-- The all-low assignment is always checked, whether or not we also take
one full list. If all rows are below the gap the latter is unnecessary. -/
def noPair (O : Oracle J K) (Y E : I → J → K) (g : ℕ) : Result (I → J → K) :=
  let u := if h : (tops E g).Nonempty then
      complete O Y g (Y h.choose) (fun R => R h.choose)
    else (⟨∅,0,0⟩ : Result (I → J → K))
  ⟨({E} : Finset (I → J → K)).filter (fun R => (joint R).card ≤ 2*g) ∪ u.out,
    u.fullCalls,u.boundedCalls⟩

/-- Any deviation consumes the whole budget and excludes one low support. -/
lemma deviation (S : LinearSpec O C H g L) (he : ∀ i, E i ∈ low O g (Y i))
    (hr : R ∈ ball H (H ∘ Y) g) (hne : R ≠ E) :
    ∃ j ∈ tops E g, Disjoint (joint R) (supp (E j)) := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hne
  obtain ⟨hz,hs⟩ := (low_iff S).mp (he j)
  obtain ⟨hw,_,_,hd⟩ := S.far.full (((mem_ball.mp hr).1 j).trans hz.symm) hj
    (row_sub R j) (mem_ball.mp hr).2 hs
  exact ⟨j,mem_filter.mpr ⟨mem_univ _,hw⟩,hd⟩

lemma must_heavy (S : LinearSpec O C H g L) (he : ∀ i, E i ∈ low O g (Y i))
    (hp : ¬(opposite E g).Nonempty) (hr : R ∈ ball H (H ∘ Y) g) (hne : R ≠ E)
    {i : I} (hi : i ∈ tops E g) : g < (supp (R i)).card := by
  obtain ⟨j,hj,hd⟩ := deviation S he hr hne
  by_contra! h
  obtain ⟨hz,hs⟩ := (low_iff S).mp (he i)
  have hri := S.far.low S.gap (((mem_ball.mp hr).1 i).trans hz.symm) h hs
  have hsub : supp (E i) ⊆ joint R := hri ▸ row_sub R i
  exact hp ⟨(i,j),mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,hd.mono_left hsub⟩⟩

theorem noPair_valid (S : LinearSpec O C H g L) (he : ∀ i, E i ∈ low O g (Y i))
    (hp : ¬(opposite E g).Nonempty) :
    Valid H Y g (L * Fintype.card I) (noPair O Y E g) := by
  have hE : (joint E).card ≤ 2*g → E ∈ ball H (H ∘ Y) g :=
    fun h => mem_ball.mpr ⟨fun i => ((low_iff S).mp (he i)).1,h⟩
  unfold noPair
  split
  · rename_i h
    let i := h.choose
    refine ⟨?_,le_rfl,complete_cost S Y (Y i) (fun R => R i)⟩
    intro R
    simp only [mem_union,mem_filter,mem_singleton]
    rw [complete_iff S (row_projection H Y g h.choose)]
    constructor
    · rintro (⟨rfl,hb⟩|hR)
      · exact hE hb
      · exact hR.1
    · intro hr
      by_cases hne : R = E
      · exact Or.inl ⟨hne,(mem_ball.mp hr).2⟩
      · exact Or.inr ⟨hr,must_heavy S he hp hr hne h.choose_spec⟩
  · rename_i h
    refine ⟨?_,Nat.zero_le _,Nat.zero_le _⟩
    intro R
    simp only [union_empty,mem_filter,mem_singleton]
    constructor
    · rintro ⟨rfl,hb⟩
      exact hE hb
    · intro hr
      refine ⟨?_,(mem_ball.mp hr).2⟩
      by_contra hne
      obtain ⟨j,hj,_⟩ := deviation S he hr hne
      exact h ⟨j,hj⟩

end
end Interleaved.Decoder
