import Interleaved.PlaneBase

/-!
# Two directions determine a section

At distance at least `3*g`, a pair of independent row syndromes carried by
at most `2*g` columns reveals two directions by coordinate cancellation.
This also counts all possible error arrays on a complete plane.
-/

namespace Interleaved.Plane
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000
variable {K I J V : Type*} [Field K] [Fintype J] [AddCommGroup V] [Module K V]
variable {H : (J → K) →ₗ[K] V} {g L : ℕ} {s t : V} {x y : J → K} {T : Finset J}


/-- The syndromes attainable on the fixed coordinate set `T`. -/
def onCols (H : (J → K) →ₗ[K] V) (T : Finset J) : Submodule K V where
  carrier := { v | ∃ e, H e = v ∧ supp e ⊆ T }
  zero_mem' := ⟨0, map_zero H, by simp [supp_zero]⟩
  add_mem' := by
    rintro u v ⟨e,rfl,he⟩ ⟨f,rfl,hf⟩
    exact ⟨e+f, map_add H e f, (supp_add _ _).trans (union_subset he hf)⟩
  smul_mem' := by
    rintro a u ⟨e,rfl,he⟩
    exact ⟨a • e, map_smul H a e, (supp_smul _ _).trans he⟩

lemma onCols_span {S : I → V} {R : I → J → K} (hR : ∀ i, H (R i) = S i) :
    Submodule.span K (Set.range S) ≤ onCols H (joint R) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i,rfl⟩
  exact ⟨R i, hR i, row_sub _ _⟩

lemma cancel_col (hx : supp x ⊆ T) (hy : supp y ⊆ T) {j : J} (hj : j ∈ supp y) :
    supp (x + (-(x j) / y j) • y) ⊂ T := by
  have h := (supp_add x ((-(x j) / y j) • y)).trans
    (union_subset hx ((supp_smul _ _).trans hy))
  refine (ssubset_iff_of_subset h).mpr ⟨j,hy hj,?_⟩
  simp [div_mul_cancel₀ _ (mem_supp.mp hj)]

lemma Dist.missing (hd : Dist H g) (h : H x = H y) (hx : supp x ⊂ T)
    (ht : T.card ≤ 2*g) (hy : (supp y).card ≤ g) : x = y := by
  by_contra ne
  exact hx.ne (hd.full h ne hx.subset ht hy).2.1

variable {e : Option K → J → K}

/-- A common set of columns carrying the two independent syndromes must
consist of a pair of entire blocks. No maximal-list hypothesis is needed. -/
theorem pair_reconstruction (hg : 0 < g) (hd : Dist H g) (hind : Indep s t K)
    (he : ∀ i, H (e i) = dir K s t i) (hw : ∀ i, (supp (e i)).card = g)
    (hdis : ∀ i j, i ≠ j → Disjoint (supp (e i)) (supp (e j)))
    (hx : H x = s) (hy : H y = t) (hxt : supp x ⊆ T) (hyt : supp y ⊆ T)
    (ht : T.card ≤ 2*g) : ∃ i j, i ≠ j ∧ T = supp (e i) ∪ supp (e j) := by
  have close : ∀ i j, i ≠ j → supp (e i) ⊆ T → supp (e j) ⊆ T →
      ∃ i j, i ≠ j ∧ T = supp (e i) ∪ supp (e j) := by
    intro i j h hi hj
    refine ⟨i,j,h,(eq_of_subset_of_card_le (union_subset hi hj) ?_).symm⟩
    rw [card_union_of_disjoint (hdis _ _ h), hw, hw]
    omega
  have cancel : ∀ k, k ∈ supp y → ∃ a, e (some a) = x + a • y ∧ supp (e (some a)) ⊂ T := by
    intro k hk
    let a := -(x k) / y k
    have ha : supp (x + a • y) ⊂ T := cancel_col hxt hyt hk
    have eq : x + a • y = e (some a) :=
      hd.missing (by simp [hx, hy, he, dir]) ha ht (hw _).le
    exact ⟨a,eq.symm,eq ▸ ha⟩
  have hny : y ≠ 0 := by
    intro hz
    have hz' : t = 0 := by rw [← hy,hz,map_zero]
    exact one_ne_zero (hind 0 1 (by simp [hz'])).2
  obtain ⟨k,hk⟩ := supp_nonempty hny
  obtain ⟨a,ha,hat⟩ := cancel k hk
  by_cases hy' : y = e none
  · exact close (some a) none (by simp) hat.subset (hy' ▸ hyt)
  have fy := (hd.full (show H y = H (e none) by simp [hy, he, dir])
    hy' hyt ht (hw _).le).2.1
  obtain ⟨l,hl⟩ := card_pos.mp (show 0 < (supp (e (some a))).card by rwa [hw])
  have hly := hat.subset hl
  rw [←fy] at hly
  let b := -(x l) / y l
  have hb : supp (x + b • y) ⊂ T := cancel_col hxt hyt hly
  have eq : x + b • y = e (some b) :=
    hd.missing (by simp [hx, hy, he, dir]) hb ht (hw _).le
  refine close (some a) (some b) ?_ hat.subset (eq ▸ hb.subset)
  intro hab
  rw [Option.some.inj hab, ←eq] at hl
  exact (mem_supp.mp hl) (by simp [b,div_mul_cancel₀ _ (mem_supp.mp hly)])

lemma dirs_span {U : Submodule K V} {i j : Option K}
    (hne : i ≠ j) (hi : dir K s t i ∈ U) (hj : dir K s t j ∈ U) : s ∈ U ∧ t ∈ U := by
  have recover : ∀ a : K, s + a • t ∈ U → t ∈ U → s ∈ U ∧ t ∈ U := by
    intro a ha ht
    exact ⟨by simpa using U.sub_mem ha (U.smul_mem a ht),ht⟩
  match i, j with
  | none, none => exact False.elim (hne rfl)
  | none, some b => exact recover b hj hi
  | some a, none => exact recover a hi hj
  | some a, some b =>
    have h : a-b ≠ 0 := sub_ne_zero.mpr (fun he => hne (congrArg some he))
    apply recover a hi
    have hsub := U.sub_mem hi hj
    simp only [dir,add_sub_add_left_eq_sub,←sub_smul] at hsub
    simpa [inv_smul_smul₀ h] using U.smul_mem (a-b)⁻¹ hsub

/-- A section with prescribed support, constructed row by row. -/
lemma exists_joint {S : I → V} (hg : 0 < g) (hd : Dist H g)
    {i j : Option K} (hne : i ≠ j)
    (hspan : ∀ v, v ∈ Submodule.span K (Set.range S) ↔ ∃ a b : K, v = a • s + b • t)
    (he : ∀ k, H (e k) = dir K s t k) (hw : ∀ k, (supp (e k)).card = g) :
    ∃ R, (∀ k, H (R k) = S k) ∧ joint R = supp (e i) ∪ supp (e j) := by
  let D := supp (e i) ∪ supp (e j)
  have hD : D.card ≤ 2*g := by
    refine (card_union_le _ _).trans ?_
    rw [hw,hw]
    omega
  obtain ⟨hs,ht⟩ := dirs_span (U := onCols H D) (s := s) (t := t) hne
    ⟨e i,he i,subset_union_left⟩ ⟨e j,he j,subset_union_right⟩
  have rows (k : I) : ∃ x, H x = S k ∧ supp x ⊆ D := by
    obtain ⟨a,b,hab⟩ := (hspan (S k)).mp (Submodule.subset_span (Set.mem_range_self k))
    rw [hab]
    exact (onCols H D).add_mem ((onCols H D).smul_mem a hs) ((onCols H D).smul_mem b ht)
  choose R hR hsub using rows
  have sub : joint R ⊆ D := by
    intro l hl
    obtain ⟨k,hk⟩ := mem_joint.mp hl
    exact hsub k (mem_supp.mpr hk)
  have block (k : Option K) (hk : supp (e k) ⊆ D) : supp (e k) ⊆ joint R := by
    have hdir : dir K s t k ∈ Submodule.span K (Set.range S) := by
      apply (hspan _).mpr
      cases k with
      | none => exact ⟨0,1,by simp [dir]⟩
      | some c => exact ⟨1,c,by simp [dir]⟩
    obtain ⟨x,hx,hxs⟩ := onCols_span hR hdir
    rw [hd.unique ((he k).trans hx.symm) hk (hxs.trans sub) (by omega)]
    exact hxs
  exact ⟨R,hR,Subset.antisymm sub (union_subset
    (block i subset_union_left) (block j subset_union_right))⟩

lemma joint_injective [Fintype I] [Fintype K] {S : I → V}
    (hg : 0 < g) (hd : Dist H g) : Set.InjOn (joint : (I → J → K) → Finset J) (ball H S g : Set (I → J → K)) := by
  intro R hR R' hR' eq
  obtain ⟨h,ht⟩ := mem_ball.mp hR
  obtain ⟨h',_⟩ := mem_ball.mp hR'
  funext i
  exact hd.unique ((h i).trans (h' i).symm) (row_sub R i) (eq.symm ▸ row_sub R' i) (by omega)

lemma blocks_injective (hg : 0 < g) (hw : ∀ i, (supp (e i)).card = g)
    (hdis : ∀ i j, i ≠ j → Disjoint (supp (e i)) (supp (e j))) :
    Function.Injective (fun P : Finset (Option K) => P.biUnion (fun i => supp (e i))) := by
  have sub (P Q : Finset (Option K)) (h : P.biUnion (fun i => supp (e i)) ⊆
      Q.biUnion (fun i => supp (e i))) : P ⊆ Q := by
    intro i hi
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (supp (e i)).card by rwa [hw])
    obtain ⟨j,hj,hj'⟩ := mem_biUnion.mp (h (mem_biUnion.mpr ⟨i,hi,hx⟩))
    by_contra hn
    exact disjoint_left.mp (hdis i j (by rintro rfl; contradiction)) hx hj'
  exact fun P Q eq => Subset.antisymm (sub P Q (subset_of_eq eq)) (sub Q P (subset_of_eq eq.symm))

/-- The complete-plane implication of Theorem 6. -/
theorem complete_count [Fintype I] [Fintype K] {S : I → V}
    (hg : 0 < g) (hd : Dist H g) (hc : Complete H (Submodule.span K (Set.range S)) g) :
    (ball H S g).card = (Fintype.card K + 1).choose 2 := by
  obtain ⟨s,t,e,hind,hspan,he,hw,hdis⟩ := hc
  let pairs := (univ : Finset (Option K)).powersetCard 2
  let blocks (P : Finset (Option K)) := P.biUnion (fun i => supp (e i))
  have hu (i j : Option K) : blocks {i,j} = supp (e i) ∪ supp (e j) := by
    ext l
    simp [blocks]
  have him : (ball H S g).image joint = pairs.image blocks := by
    ext D
    simp only [mem_image, mem_ball]
    constructor
    · rintro ⟨R,⟨hR,hD⟩,rfl⟩
      have hs : s ∈ Submodule.span K (Set.range S) := (hspan s).mpr ⟨1,0,by simp⟩
      have ht : t ∈ Submodule.span K (Set.range S) := (hspan t).mpr ⟨0,1,by simp⟩
      obtain ⟨x,hx,hxt⟩ := onCols_span hR hs
      obtain ⟨y,hy,hyt⟩ := onCols_span hR ht
      obtain ⟨i,j,hn,hij⟩ := pair_reconstruction hg hd hind he hw hdis hx hy hxt hyt hD
      exact ⟨{i,j},mem_powersetCard.mpr ⟨subset_univ _,card_eq_two.mpr ⟨i,j,hn,rfl⟩⟩,
        (hu i j).trans hij.symm⟩
    · rintro ⟨P,hP,rfl⟩
      obtain ⟨i,j,hn,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hP).2
      obtain ⟨R,hR,hij⟩ := exists_joint hg hd hn hspan he hw
      refine ⟨R,⟨hR,?_⟩,hij.trans (hu i j).symm⟩
      rw [hij, card_union_of_disjoint (hdis i j hn), hw, hw]
      omega
  rw [← card_image_of_injOn (joint_injective (S := S) hg hd), him,
    card_image_of_injOn (blocks_injective hg hw hdis).injOn]
  simp [pairs,card_powersetCard]

end
end Interleaved.Plane
