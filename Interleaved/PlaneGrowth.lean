import Interleaved.PlanePairs

/-!
# Low representatives forced by list growth

Excess over the scalar bound forces a collision at *each* syndrome.
The two colliding arrays suffice for the disjoint-block argument.
-/

namespace Interleaved.Plane
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000
variable {K I J V : Type*} [Field K] [Fintype J] [AddCommGroup V] [Module K V]
variable {H : (J → K) →ₗ[K] V} {g L : ℕ} {s t : V} {x y : J → K} {T : Finset J}

variable [Fintype I] [Fintype K] {S : I → V} {R R' : I → J → K} {U : Submodule K V}

/-- Two different arrays can share at most `g` columns. -/
lemma joint_inter (hd : Dist H g) (hr : R ∈ ball H S g) (hr' : R' ∈ ball H S g)
    (hne : R ≠ R') : (joint R ∩ joint R').card ≤ g := by
  obtain ⟨hr,hc⟩ := mem_ball.mp hr
  obtain ⟨hr',hc'⟩ := mem_ball.mp hr'
  obtain ⟨i,hi⟩ : ∃ i, R i ≠ R' i := Function.ne_iff.mp hne
  have h := (hd.sep ((hr i).trans (hr' i).symm) hi).trans
    (card_le_card (union_subset_union (row_sub R i) (row_sub R' i)))
  have := card_union_add_card_inter (joint R) (joint R')
  omega

/-- A collision on one syndrome, including the two witnessing arrays. -/
lemma shared_low (hd : Dist H g) (hl : Scalar H g L) (hp : L < (ball H S g).card)
    (hs : s ∈ Submodule.span K (Set.range S)) :
    ∃ e, H e = s ∧ (supp e).card ≤ g ∧
    ∃ R ∈ ball H S g, ∃ R' ∈ ball H S g, R ≠ R' ∧ supp e ⊆ joint R ∩ joint R' := by
  have rows (R : I → J → K) : ∃ e, R ∈ ball H S g → H e = s ∧ supp e ⊆ joint R := by
    by_cases hr : R ∈ ball H S g
    · obtain ⟨e,h⟩ := onCols_span (mem_ball.mp hr).1 hs
      exact ⟨e,fun _ => h⟩
    · exact ⟨0,fun h => (hr h).elim⟩
  choose E hE using rows
  have mapE : Set.MapsTo E (ball H S g : Set (I → J → K))
      ((univ.filter fun e => H e = s ∧ (supp e).card ≤ 2*g) : Finset (J → K)) := by
    intro R hr
    exact mem_filter.mpr ⟨mem_univ _,(hE R hr).1,
      (card_le_card (hE R hr).2).trans (mem_ball.mp hr).2⟩
  obtain ⟨R,hr,R',hr',hne,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (lt_of_le_of_lt (hl s) hp) mapE
  have h := subset_inter (hE R hr).2 (show supp (E R) ⊆ joint R' by rw [he]; exact (hE R' hr').2)
  exact ⟨E R,(hE R hr).1,(card_le_card h).trans (joint_inter hd hr hr' hne),R,hr,R',hr',hne,h⟩

def AllLow (H : (J → K) →ₗ[K] V) (U : Submodule K V) (g : ℕ) : Prop :=
  ∀ u ∈ U, ∃ e, H e = u ∧ (supp e).card ≤ g

lemma all_low (hd : Dist H g) (hl : Scalar H g L) (hp : L < (ball H S g).card) :
    AllLow H (Submodule.span K (Set.range S)) g := by
  intro u hu
  obtain ⟨e,h,hw,_⟩ := shared_low hd hl hp hu
  exact ⟨e,h,hw⟩

omit [Fintype K] in
lemma AllLow.short (lo : AllLow H U g) (hd : Dist H g) (hu : H x ∈ U)
    (hx : (supp x).card < 2*g) : (supp x).card ≤ g := by
  obtain ⟨e,he,hw⟩ := lo _ hu
  by_cases h : x = e
  · exact h.symm ▸ hw
  have := (hd.sep he.symm h).trans (card_union_le _ _)
  omega

/-- A nonzero vector of weight below `g` would occur on every section.
Cancelling a coordinate on this vector would force every row to equal
its low representative, contradicting growth. -/
lemma no_tiny (hd : Dist H g) (hl : Scalar H g L) (hp : L < (ball H S g).card)
    (hx : H x ∈ Submodule.span K (Set.range S)) (hw : (supp x).card < g) : x = 0 := by
  by_contra hn
  obtain ⟨j,hj⟩ := supp_nonempty hn
  have lo := all_low hd hl hp
  have fixed (i : I) (e : J → K) (he : H e = S i) (hew : (supp e).card ≤ g)
      (R : I → J → K) (hr : R ∈ ball H S g) : R i = e := by
    obtain ⟨hr,hc⟩ := mem_ball.mp hr
    obtain ⟨z,hz,hsub⟩ := onCols_span hr hx
    have hz' : z = x := by
      by_contra h
      have := (hd.full hz h hsub hc hw.le).1
      omega
    subst z
    let a := -(R i j) / x j
    have ht : supp (R i + a • x) ⊂ joint R := cancel_col (row_sub _ _) hsub hj
    have hs : H (R i + a • x) ∈ Submodule.span K (Set.range S) := by
      rw [map_add,hr,map_smul]
      exact Submodule.add_mem _ (Submodule.subset_span (Set.mem_range_self i))
        (Submodule.smul_mem _ a hx)
    have hsmall := lo.short hd hs (lt_of_lt_of_le (card_lt_card ht) hc)
    have hne : H (e + a • x) = H (R i + a • x) := by simp [he, hr]
    have hew' : (supp (e + a • x)).card < 2*g := by
      have := (card_le_card (supp_add e (a • x))).trans (card_union_le _ _)
      have := card_le_card (supp_smul a x)
      omega
    have hw' := lo.short hd (hne.symm ▸ hs) hew'
    exact add_right_cancel (hd.low (by omega) hne.symm hsmall hw')
  obtain ⟨_,_,_,R,hr,R',hr',hne,_⟩ :=
    shared_low hd hl hp (show (0 : V) ∈ Submodule.span K (Set.range S) from Submodule.zero_mem _)
  apply hne
  funext i
  obtain ⟨e,he,hw⟩ := lo (S i) (Submodule.subset_span (Set.mem_range_self i))
  exact (fixed i e he hw R hr).trans (fixed i e he hw R' hr').symm

/-- Overlapping low representatives are collinear. Use two arrays colliding
at the first syndrome. Both also carry the second low representative, since
a discrepancy would force its support to miss their columns entirely. -/
lemma overlap (hg : 0 < g) (hd : Dist H g) (hl : Scalar H g L)
    (hp : L < (ball H S g).card) (hx : H x ∈ Submodule.span K (Set.range S))
    (hy : H y ∈ Submodule.span K (Set.range S)) (hw : (supp x).card ≤ g)
    (hw' : (supp y).card ≤ g) (hne : ¬Disjoint (supp x) (supp y)) :
    ∃ a : K, x = a • y := by
  obtain ⟨j,hj,hj'⟩ := not_disjoint_iff.mp hne
  obtain ⟨e,he,hew,R,hr,R',hr',hn,hs⟩ := shared_low hd hl hp hx
  have := hd.low hg he hew hw
  subst e
  have sub (A : I → J → K) (ha : A ∈ ball H S g) (hja : j ∈ joint A) : supp y ⊆ joint A := by
    obtain ⟨ha,hc⟩ := mem_ball.mp ha
    obtain ⟨z,hz,hsub⟩ := onCols_span ha hy
    have eq : z = y := by
      by_contra h
      exact disjoint_left.mp (hd.full hz h hsub hc hw').2.2.2 hja hj'
    exact eq ▸ hsub
  have ha := mem_inter.mp (hs hj)
  have hs' := subset_inter (sub R hr ha.1) (sub R' hr' ha.2)
  have hcancel := cancel_col hs hs' hj'
  let a := -(x j) / y j
  have hc : H (x + a • y) ∈ Submodule.span K (Set.range S) := by
    rw [map_add,map_smul]
    exact Submodule.add_mem _ hx (Submodule.smul_mem _ a hy)
  have ht := no_tiny hd hl hp hc
    (lt_of_lt_of_le (card_lt_card hcancel) (joint_inter hd hr hr' hn))
  exact ⟨-a,by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left ht⟩

/-- Cancelling one pivot in a given array produces a subspace of rank at most one:
two nonzero outputs would otherwise occupy two disjoint blocks of size `g`. -/
lemma missing_pivot (hg : 0 < g) (hd : Dist H g) (hl : Scalar H g L)
    (hp : L < (ball H S g).card) (hx : H x ∈ Submodule.span K (Set.range S))
    (hy : H y ∈ Submodule.span K (Set.range S)) (ht : T.card < 2*g)
    (hxt : supp x ⊆ T) (hyt : supp y ⊆ T) (hne : y ≠ 0) : ∃ a : K, x = a • y := by
  by_cases hz : x = 0
  · exact ⟨0,by simp [hz]⟩
  have lo := all_low hd hl hp
  have hw := lo.short hd hx (lt_of_le_of_lt (card_le_card hxt) ht)
  have hw' := lo.short hd hy (lt_of_le_of_lt (card_le_card hyt) ht)
  apply overlap hg hd hl hp hx hy hw hw'
  intro h
  have h1 : g ≤ (supp x).card := le_of_not_gt fun h' => hz (no_tiny hd hl hp hx h')
  have h2 : g ≤ (supp y).card := le_of_not_gt fun h' => hne (no_tiny hd hl hp hy h')
  have := card_le_card (union_subset hxt hyt)
  rw [card_union_of_disjoint h] at this
  omega

/-- Growth forbids one syndrome generating all row syndromes. -/
lemma not_generated (hg : 0 < g) (hd : Dist H g) (hl : Scalar H g L)
    (hp : L < (ball H S g).card) (hs : s ∈ Submodule.span K (Set.range S)) :
    ∃ i, ¬∃ a : K, S i = a • s := by
  obtain ⟨e,he,_,R,hr,R',hr',hn,hsub⟩ := shared_low hd hl hp hs
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  refine ⟨i,?_⟩
  rintro ⟨a,ha⟩
  have fix (A : I → J → K) (hA : A ∈ ball H S g) (hsA : supp e ⊆ joint A) :
      A i = a • e := by
    obtain ⟨hA,hw⟩ := mem_ball.mp hA
    exact hd.unique (by rw [hA,map_smul,he,ha]) (row_sub A i)
      ((supp_smul a e).trans hsA) (by omega)
  exact hi ((fix R hr (hsub.trans inter_subset_left)).trans
    (fix R' hr' (hsub.trans inter_subset_right)).symm)

omit [Fintype K] in
private lemma pivot {j : J} (hj : j ∈ supp x) (hxt : supp x ⊆ T)
    (hyt : supp y ⊆ T) : supp (y + (-(y j) / x j) • x) ⊆ T.erase j := by
  intro k hk
  refine mem_erase.mpr ⟨?_,(cancel_col hyt hxt hj).subset hk⟩
  rintro rfl
  exact (mem_supp.mp hk) (by simp [div_mul_cancel₀ _ (mem_supp.mp hj)])

theorem growth_basis (hg : 0 < g) (hd : Dist H g) (hl : Scalar H g L)
    (hp : L < (ball H S g).card) :
    ∃ s t, Indep s t K ∧
      ∀ v, v ∈ Submodule.span K (Set.range S) ↔ ∃ a b : K, v = a • s + b • t := by
  let U := Submodule.span K (Set.range S)
  obtain ⟨_,_,_,R,hr,_⟩ := shared_low hd hl hp (U.zero_mem)
  obtain ⟨hr,hc⟩ := mem_ball.mp hr
  obtain ⟨i,hi⟩ := not_generated hg hd hl hp U.zero_mem
  have hn : S i ≠ 0 := fun h => hi ⟨0,by simp [h]⟩
  have hs : S i ∈ U := Submodule.subset_span (Set.mem_range_self i)
  obtain ⟨k,hk⟩ := not_generated hg hd hl hp hs
  have hrn : R i ≠ 0 := fun h => hn (by rw [←hr,h,map_zero])
  obtain ⟨j,hj⟩ := supp_nonempty hrn
  let c (y : J → K) := -(y j) / R i j
  let z := R k + c (R k) • R i
  have hz : H z = S k + c (R k) • S i := by simp [z,hr]
  have hzn : ¬∃ a : K, H z = a • S i := by
    rintro ⟨a,ha⟩
    apply hk
    refine ⟨a - c (R k),?_⟩
    rw [sub_smul,←ha,hz,add_sub_cancel_right]
  have zn : z ≠ 0 := fun h => hzn ⟨0,by simp [h]⟩
  have ht : H z ∈ U := by
    rw [hz]
    exact U.add_mem (Submodule.subset_span (Set.mem_range_self k)) (U.smul_mem _ hs)
  refine ⟨S i, H z, ?_, ?_⟩
  · intro a b hab
    by_cases hb : b = 0
    · subst b
      simp [hn] at hab
      exact ⟨hab,rfl⟩
    · exfalso
      apply hzn
      refine ⟨b⁻¹ * (-a),?_⟩
      rw [mul_smul,neg_smul,neg_eq_of_add_eq_zero_right hab,inv_smul_smul₀ hb]
  · intro v
    constructor
    · intro hv
      obtain ⟨y,hy,hyt⟩ := onCols_span hr hv
      have hu : H (y + c y • R i) ∈ U := by
        rw [map_add,map_smul,hr,hy]
        exact U.add_mem hv (U.smul_mem _ hs)
      have hlt : ((joint R).erase j).card < 2*g :=
        lt_of_lt_of_le (card_erase_lt_of_mem (row_sub _ _ hj)) hc
      obtain ⟨a,ha⟩ := missing_pivot hg hd hl hp hu ht hlt
        (pivot hj (row_sub R i) hyt) (pivot hj (row_sub R i) (row_sub R k)) zn
      refine ⟨-c y,a,?_⟩
      rw [neg_smul,←map_smul,←ha,map_add,map_smul,hr,hy,add_comm v,neg_add_cancel_left]
    · rintro ⟨a,b,rfl⟩
      exact U.add_mem (U.smul_mem a hs) (U.smul_mem b ht)

end
end Interleaved.Plane
