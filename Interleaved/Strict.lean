import Interleaved.Weighted

/-!
# A strict gap for all parameters at least four

Equality forces a very restricted profile at every active row, including
inside each nontrivial block. A maximal error set violates the overlap
inequality against three values of a second row.
-/

namespace Interleaved.Model
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

private lemma exact_split {β : Type*} {c n : ℕ} (B : Finset β) (v k : β → ℕ)
    (hc : 1 ≤ c) (hcard : B.card ≤ c + 1) (ha : 1 < B.card)
    (hpos : ∀ b ∈ B, 1 ≤ v b)
    (hp : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → v a + v b ≤ n)
    (hm : ∀ b ∈ B, k b ≤ F c (v b))
    (hs : ∑ b ∈ B, k b = F c n) :
    B.card = c + 1 ∧ (∀ b ∈ B, k b = F c (v b)) ∧
      ∃ a ∈ B, ∃ u, 1 ≤ u ∧ u ≤ v a ∧ v a + u = n ∧
        F c n = F c (v a) + c * F c u ∧ ∀ b ∈ B, u ≤ v b := by
  obtain ⟨a, hmem, hmax⟩ := B.exists_max_image v (card_pos.mp (by omega))
  let u := min (v a) (n - v a)
  have hmin : u ≤ v a := min_le_left _ _
  have hmin' : u ≤ n - v a := min_le_right _ _
  have hbound : ∀ b ∈ B.erase a, v b ≤ u := by
    intro b hb
    obtain ⟨hne, hb⟩ := mem_erase.mp hb
    exact le_min (hmax b hb) (by have := hp b hb a hmem hne; omega)
  have he : (B.erase a).card = B.card - 1 := card_erase_of_mem hmem
  obtain ⟨b, hb⟩ := card_pos.mp (show 0 < (B.erase a).card by omega)
  have hpos' := hpos b (mem_of_mem_erase hb)
  have hle := hbound b hb
  have hn : v a + u ≤ n := by omega
  have hFu : 0 < F c u := by simpa using (F_strictMono hc (show 0 < u by omega))
  have hu : ∀ j ∈ B.erase a, k j ≤ F c u := fun j hj =>
    (hm j (mem_of_mem_erase hj)).trans (F_mono hc (hbound j hj))
  rw [← B.add_sum_erase k hmem] at hs
  have h₁ := hm a hmem
  have h₂ := sum_le_sum hu
  have heq : ∑ _j ∈ B.erase a, F c u = (B.erase a).card * F c u := by
    rw [sum_const, Nat.nsmul_eq_mul]
  have h₃ := Nat.mul_le_mul_right (F c u) (show (B.erase a).card ≤ c by omega)
  have h₄ := F_split hc hmin
  have h₅ := F_mono hc hn
  have hsum : ∑ j ∈ B.erase a, k j = ∑ _j ∈ B.erase a, F c u := by omega
  have hrest : ∀ j ∈ B.erase a, k j = F c u := by
    intro j hj
    by_contra hne
    exact (ne_of_lt (sum_lt_sum hu ⟨j,hj,lt_of_le_of_ne (hu j hj) hne⟩)) hsum
  have htail : ∀ j ∈ B.erase a, v j = u := by
    intro j hj
    exact le_antisymm (hbound j hj) ((F_strictMono hc).le_iff_le.mp
      ((hrest j hj).symm.le.trans (hm j (mem_of_mem_erase hj))))
  refine ⟨?_, ?_, a, hmem, u, by omega, hmin, ?_, by omega, ?_⟩
  · by_contra hne
    have := Nat.mul_lt_mul_of_pos_right (show (B.erase a).card < c by omega) hFu
    omega
  · intro j hj
    by_cases h : j = a
    · subst j
      omega
    have hje := mem_erase.mpr ⟨h,hj⟩
    rw [htail j hje]
    exact hrest j hje
  · exact (F_strictMono hc).injective (show F c (v a + u) = F c n by omega)
  · intro j hj
    by_cases h : j = a
    · exact h ▸ hmin
    exact (htail j (mem_erase.mpr ⟨h,hj⟩)).symm.le

variable {α ι β γ : Type*} {d g L : ℕ} (D : Model α ι β γ d g L)

abbrev vals (i : ι) := D.P.image (D.row i)
abbrev fib (i : ι) (b : β) := D.P.filter fun x => D.row i x = b
abbrev rankAt (i : ι) (b : β) := (d - (D.bad i b).card) / g

lemma budgetAt (i : ι) (b : β) (h : b ∈ D.vals i) :
    (D.bad i b).card + g ≤ d := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  exact (Nat.add_le_add_right (card_le_card (D.part i x)) g).trans (D.budget x hx)

lemma distAt (i : ι) {a b : β} (ha : a ∈ D.vals i) (hb : b ∈ D.vals i)
    (hne : a ≠ b) : d ≤ (D.bad i a ∪ D.bad i b).card := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  exact D.distance i x hx y hy hne

private theorem profile (hl : 3 ≤ L) (he : D.P.card = F (L-1) (d/g))
    {i : ι} (hi : 1 < (D.vals i).card) :
    (D.vals i).card = L ∧
      (∀ b ∈ D.vals i, (D.fib i b).card = F (L-1) (D.rankAt i b)) ∧
      ∃ a ∈ D.vals i, ∃ u, 1 ≤ u ∧ u ≤ D.rankAt i a ∧ D.rankAt i a + u = d/g ∧
        F (L-1) (d/g) = F (L-1) (D.rankAt i a) + (L-1) * F (L-1) u ∧
        ∀ b ∈ D.vals i, u ≤ D.rankAt i b := by
  have hL : L - 1 + 1 = L := by omega
  have h := exact_split (D.vals i) (D.rankAt i) (fun b => (D.fib i b).card)
      (show 1 ≤ L-1 by omega) (by rw [hL]; exact D.scalar i) hi
      (n := d/g)
  rw [hL] at h
  apply h
  · intro b hb
    exact (Nat.le_div_iff_mul_le D.gap).mpr (by have := D.budgetAt i b hb; omega)
  · intro a ha b hb hne
    have hdist := (D.distAt i ha hb hne).trans (card_union_le _ _)
    have := D.budgetAt i a ha
    have := D.budgetAt i b hb
    apply (Nat.le_div_iff_mul_le D.gap).mpr
    dsimp [rankAt]
    rw [Nat.mul_comm, Nat.mul_add]
    exact (Nat.add_le_add (Nat.mul_div_le _ _) (Nat.mul_div_le _ _)).trans (by omega)
  · intro b _
    apply D.card_bound (by omega) _ (filter_subset _ _) (D.bad i b)
    intro x hx
    rw [← (mem_filter.mp hx).2]
    exact D.part i x
  · rw [← he]
    simpa [fib] using sum_fiberwise_of_maps_to (s := D.P) (t := D.vals i)
      (g := D.row i) (fun a ha => mem_image_of_mem _ ha) (fun _ => (1 : ℕ))

/-- Puncture the common error columns of one fibre. -/
def cut (i : ι) (a : β) : Model α ι β γ (d - (D.bad i a).card) g L where
  P := D.fib i a
  row := D.row
  err x := D.err x \ D.bad i a
  bad j b := D.bad j b \ D.bad i a
  gap := D.gap
  budget x hx := by
    obtain ⟨hx,h⟩ := mem_filter.mp hx
    rw [← h, card_sdiff_of_subset (D.part i x)]
    have := card_le_card (D.part i x)
    have := D.budget x hx
    omega
  part j x := sdiff_subset_sdiff (D.part j x) (Subset.refl _)
  separate x hx y hy := D.separate x (mem_filter.mp hx).1 y (mem_filter.mp hy).1
  distance j x hx y hy hn := by
    have h := D.distance j x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 hn
    let E := D.bad i a
    let X := D.E j x
    let Y := D.E j y
    have sub : X ∪ Y ⊆ ((X \ E) ∪ (Y \ E)) ∪ E := by
      intro k hk
      by_cases he : k ∈ E
      · exact mem_union_right _ he
      apply mem_union_left
      rcases mem_union.mp hk with hx|hy
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,he⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hy,he⟩)
    exact Nat.sub_le_iff_le_add.mpr (h.trans ((card_le_card sub).trans (card_union_le _ _)))
  scalar j := (card_le_card (image_mono _ (filter_subset _ _))).trans (D.scalar j)

lemma active (h : 1 < D.P.card) : ∃ i, 1 < (D.vals i).card := by
  obtain ⟨x,hx,y,hy,n⟩ := one_lt_card.mp h
  obtain ⟨i,hi⟩ := D.separate x hx y hy n
  exact ⟨i,one_lt_card.mpr ⟨_,mem_image_of_mem _ hx,_,mem_image_of_mem _ hy,hi⟩⟩

private lemma maximal (h : 1 < D.P.card) :
    ∃ i, 1 < (D.vals i).card ∧ ∃ a ∈ D.vals i,
      ∀ j, 1 < (D.vals j).card → ∀ b ∈ D.vals j, (D.bad j b).card ≤ (D.bad i a).card := by
  let sizes := (range (d + 1)).filter fun n =>
    ∃ i, 1 < (D.vals i).card ∧ ∃ a ∈ D.vals i, (D.bad i a).card = n
  have ins : ∀ i, 1 < (D.vals i).card → ∀ a ∈ D.vals i, (D.bad i a).card ∈ sizes := by
    intro i hi a ha
    exact mem_filter.mpr ⟨mem_range.mpr (by have := D.budgetAt i a ha; omega),
      i,hi,a,ha,rfl⟩
  obtain ⟨i,hi⟩ := D.active h
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (D.vals i).card by omega)
  have hn : sizes.Nonempty := ⟨_,ins i hi a ha⟩
  obtain ⟨j,hj,b,hb,e⟩ := (mem_filter.mp (max'_mem sizes hn)).2
  exact ⟨j,hj,b,hb, fun k hk x hx => e.symm ▸ le_max' sizes _ (ins k hk x hx)⟩

private lemma surplus {c : ℕ} (hc : 2 ≤ c) :
    F c 3 + c * F c 1 < F c 4 := by
  rw [F_four, F_three, F_one, mul_one]
  have h := Nat.mul_le_mul_right c hc
  rw [show (1 + c)^2 = 1 + 2*c + c*c by ring]
  omega

private lemma local_shape (hl : 3 ≤ L) (ht : 4 ≤ d/g)
    (he : D.P.card = F (L-1) (d/g))
    (hr : ∀ i, 1 < (D.vals i).card → ∀ b ∈ D.vals i, D.rankAt i b ≤ 3)
    {i : ι} (hi : 1 < (D.vals i).card) :
    (∀ b ∈ D.vals i, 2 ≤ D.rankAt i b ∧ (d/g = 6 → D.rankAt i b = 3)) ∧
    (∃ b ∈ D.vals i, d/g ≤ 2 * D.rankAt i b) ∧ d/g ≤ 6 := by
  obtain ⟨_,_,a,ha,u,hpos,hle,hs,heq,hu⟩ := D.profile hl he hi
  have hm := hr i hi a ha
  have h2 : 2 ≤ u := by
    by_contra h
    have heq1 : u = 1 := by omega
    have heq2 : D.rankAt i a = 3 := by omega
    have heq3 : d/g = 4 := by omega
    rw [heq1,heq2,heq3] at heq
    exact (ne_of_lt (surplus (show 2 ≤ L - 1 by omega))) heq.symm
  refine ⟨?_,⟨a,ha,by omega⟩,by omega⟩
  intro b hb
  have := hu b hb
  have := hr i hi b hb
  omega

/-- Keep the additional slack from the first neighbour. -/
private lemma strong_three {A X Y Z : Finset γ} {e : ℕ}
    (xy : d ≤ (X ∪ Y).card) (xz : d ≤ (X ∪ Z).card) (yz : d ≤ (Y ∪ Z).card)
    (ax : (A ∪ X).card + e ≤ d) (ay : (A ∪ Y).card + g ≤ d)
    (az : (A ∪ Z).card + g ≤ d) :
    2*A.card + e + 2*g ≤ X.card + Y.card + Z.card := by
  have h₁ := card_le_card (show (A ∩ X) ∩ (A ∩ Y) ⊆ X ∩ Y from
    inter_subset_inter inter_subset_right inter_subset_right)
  have h₂ : (((A ∩ X) ∪ (A ∩ Y)) ∩ (A ∩ Z)).card ≤
      (X ∩ Z).card + (Y ∩ Z).card := by
    apply le_trans _ (card_union_le (X ∩ Z) (Y ∩ Z))
    apply card_le_card
    intro j hj
    simp only [mem_inter, mem_union] at hj ⊢
    rcases hj with ⟨h,hz⟩
    exact h.elim (fun v => Or.inl ⟨v.2,hz.2⟩) (fun v => Or.inr ⟨v.2,hz.2⟩)
  have h₃ := card_le_card (show (A ∩ X) ∪ (A ∩ Y) ∪ (A ∩ Z) ⊆ A from
    union_subset (union_subset inter_subset_left inter_subset_left) inter_subset_left)
  have := card_union_add_card_inter X Y
  have := card_union_add_card_inter X Z
  have := card_union_add_card_inter Y Z
  have := card_union_add_card_inter A X
  have := card_union_add_card_inter A Y
  have := card_union_add_card_inter A Z
  have := card_union_add_card_inter ((A ∩ X) ∪ (A ∩ Y)) (A ∩ Z)
  have := card_union_add_card_inter (A ∩ X) (A ∩ Y)
  omega

private lemma cannot_overlap (hl : 3 ≤ L) {i j : ι} {a : β}
    (hsize : (D.vals j).card = L)
    (hmax : ∀ b ∈ D.vals j, (D.bad j b).card ≤ (D.bad i a).card)
    (hc : ∀ b ∈ D.vals j, (D.bad i a ∪ D.bad j b).card + g ≤ d)
    {b : β} (hb : b ∈ D.vals j) {e : ℕ}
    (hslack : (D.bad i a ∪ D.bad j b).card + e ≤ d)
    (hsmall : (D.bad j b).card < e + 2*g) : False := by
  have hmore : 1 < ((D.vals j).erase b).card := by rw [card_erase_of_mem hb]; omega
  obtain ⟨y,hy,z,hz,dyz⟩ := one_lt_card.mp hmore
  obtain ⟨dyb,hy⟩ := mem_erase.mp hy
  obtain ⟨dzb,hz⟩ := mem_erase.mp hz
  have htri := strong_three (D.distAt j hb hy dyb.symm) (D.distAt j hb hz dzb.symm)
    (D.distAt j hy hz dyz) hslack (hc y hy) (hc z hz)
  have := hmax y hy
  have := hmax z hz
  omega

private lemma next_level (hl : 3 ≤ L) (ht : 4 ≤ d/g) (he : D.P.card = F (L-1) (d/g))
    (hr : ∀ i, 1 < (D.vals i).card → ∀ b ∈ D.vals i, D.rankAt i b ≤ 3) : False := by
  have hg := D.gap
  have hc : 1 ≤ L - 1 := by omega
  have many : 1 < D.P.card := by
    rw [he]
    exact (F_one (L-1)).symm.trans_lt (F_strictMono hc (by omega))
  obtain ⟨i,hi,a,ha,hmax⟩ := D.maximal many
  obtain ⟨hmin,_,hsix⟩ := D.local_shape hl ht he hr hi
  obtain ⟨hrank,hu⟩ := hmin a ha
  have hcard : (D.cut i a).P.card = F (L-1) (D.rankAt i a) := (D.profile hl he hi).2.1 a ha
  have many' : 1 < (D.cut i a).P.card := by
    rw [hcard]
    exact (F_one (L-1)).symm.trans_lt (F_strictMono hc hrank)
  obtain ⟨j,hj⟩ := (D.cut i a).active many'
  obtain ⟨hk,_,b,hb,u,_,hle,hsum,_⟩ := (D.cut i a).profile hl hcard hj
  have sub : (D.cut i a).vals j ⊆ D.vals j := image_mono _ (filter_subset _ _)
  have eq : (D.cut i a).vals j = D.vals j :=
    eq_of_subset_of_card_le sub (hk.symm ▸ D.scalar j)
  rw [eq] at hj hk hb
  have hcut : ∀ y ∈ D.vals j, (D.bad i a ∪ D.bad j y).card + g ≤ d := by
    intro y hy
    rw [← eq] at hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    change x ∈ D.fib i a at hx
    obtain ⟨hx,he'⟩ := mem_filter.mp hx
    change (D.bad i a ∪ D.bad j (D.row j x)).card + g ≤ d
    rw [← he']
    exact (Nat.add_le_add_right
      (card_le_card (union_subset (D.part i x) (D.part j x))) _).trans (D.budget x hx)
  have htop : d < (d/g + 1) * g := (Nat.div_lt_iff_lt_mul hg).mp (by omega)
  by_cases big : d/g = 6
  · have hb3 : D.rankAt j b = 3 := ((D.local_shape hl ht he hr hj).1 b hb).2 big
    have hb3' := (Nat.le_div_iff_mul_le hg).mp (show 3 ≤ (d - (D.bad j b).card)/g from hb3.ge)
    have hlocal : 2 ≤ (D.cut i a).rankAt j b := by
      change (D.cut i a).rankAt j b + u = D.rankAt i a at hsum
      have := hu big
      omega
    have h2 := (Nat.le_div_iff_mul_le hg).mp hlocal
    change 2*g ≤ d - (D.bad i a).card - (D.bad j b \ D.bad i a).card at h2
    have hUnion : (D.bad i a ∪ D.bad j b).card + 2*g ≤ d := by
      have := card_union_le (D.bad i a) (D.bad j b \ D.bad i a)
      rw [union_sdiff_self_eq_union] at this
      omega
    apply D.cannot_overlap hl hk (hmax j hj) hcut hb hUnion
    rw [big] at htop
    omega
  · obtain ⟨_,⟨x,hx,hx2⟩,_⟩ := D.local_shape hl ht he hr hj
    apply D.cannot_overlap hl hk (hmax j hj) hcut hx (hcut x hx)
    have hx3 : (d/g = 4 ∧ 2 ≤ D.rankAt j x) ∨ (d/g = 5 ∧ 3 ≤ D.rankAt j x) := by omega
    rcases hx3 with ⟨heq,hs⟩ | ⟨heq,hs⟩
    · have := (Nat.le_div_iff_mul_le hg).mp hs
      rw [heq] at htop
      omega
    · have := (Nat.le_div_iff_mul_le hg).mp hs
      rw [heq] at htop
      omega

/-- Proposition 3. The abstract tree maximum is unattainable by a true
candidate family once the scalar bound is at least three and the root
parameter is at least four. -/
theorem strict_bound (hl : 3 ≤ L) (ht : 4*g ≤ d) : D.P.card < F (L-1) (d/g) := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    have hcard := D.card_bound (by omega) D.P (Subset.refl _) ∅ (fun _ _ => empty_subset _)
    rw [card_empty, Nat.sub_zero] at hcard
    apply lt_of_le_of_ne hcard
    intro he
    apply D.next_level hl ((Nat.le_div_iff_mul_le D.gap).mpr ht) he
    intro i hi b hb
    have hg := D.gap
    have hmore : 0 < ((D.vals i).erase b).card := by rw [card_erase_of_mem hb]; omega
    obtain ⟨a,ha⟩ := card_pos.mp hmore
    obtain ⟨hne,ha⟩ := mem_erase.mp ha
    have hd := (D.distAt i ha hb hne).trans (card_union_le _ _)
    have hba := D.budgetAt i a ha
    have hbb := D.budgetAt i b hb
    have hsm : d - (D.bad i b).card < d := by omega
    by_contra! hn
    have htt : 4*g ≤ d - (D.bad i b).card := (Nat.le_div_iff_mul_le hg).mp hn
    have hstrict : (D.fib i b).card < F (L-1) (D.rankAt i b) :=
      ih _ hsm (D.cut i b) htt
    exact (ne_of_lt hstrict) ((D.profile hl he hi).2.1 b hb)

end
end Interleaved.Model
