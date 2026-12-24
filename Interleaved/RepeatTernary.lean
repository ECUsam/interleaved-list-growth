import Interleaved.RepeatLayers

/-!
# Five ternary words

Construct the exceptional list directly from two-erasure recovery.
This works in every labeling of the coordinates and symbols.
-/

namespace Interleaved.Repeat
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000

variable {J A : Type*} [Fintype J] [Fintype A] {q g : ℕ} {C P : Finset (J → A)}

lemma one_agreement (h : Perfect C 3) {x z : J → A} {i : J} (he : x i = z i) :
    (errors z x).card ≤ 3 := by
  have hs : errors z x ⊆ (univ : Finset J).erase i := by
    intro k hk
    exact mem_erase.mpr ⟨by rintro rfl;exact bad.mp hk he,mem_univ _⟩
  have := card_le_card hs
  rw [card_erase_of_mem (mem_univ _),card_univ,h.length] at this
  exact this

lemma two_agreements (h : Perfect C 3) {x z : J → A} {i j : J} (ne : i ≠ j)
    (hi : x i = z i) (hj : x j = z j) : (errors z x).card ≤ 2 := by
  have hs : errors z x ⊆ ((univ : Finset J).erase i).erase j := by
    intro k hk
    refine mem_erase.mpr ⟨?_,mem_erase.mpr ⟨?_,mem_univ _⟩⟩
    · rintro rfl; exact bad.mp hk hj
    · rintro rfl; exact bad.mp hk hi
  have := card_le_card hs
  rw [card_erase_of_mem (by simp [ne.symm]),card_erase_of_mem (mem_univ _),
    card_univ,h.length] at this
  exact this

omit [Fintype A] in
lemma outside {x z : J → A} {S : Finset J} (he : errors z x = S)
    {i : J} (hi : i ∉ S) : x i = z i := by
  by_contra ne
  exact hi (he ▸ bad.mpr ne)

omit [Fintype A] in
lemma inside {x z : J → A} {S : Finset J} (he : errors z x = S)
    {i : J} (hi : i ∈ S) : x i ≠ z i := bad.mp (he.symm ▸ hi)

lemma third (h : Perfect C 3) {a b d e : A} (ab : a ≠ b) (da : d ≠ a) (db : d ≠ b)
    (ea : e ≠ a) (eb : e ≠ b) : e = d := by
  have hv : ({d,a,b} : Finset A) = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    simp [h.fieldSize,ab,da,db]
  have he : e ∈ ({d,a,b} : Finset A) := by rw [hv];exact mem_univ _
  simpa [ea,eb] using he

lemma ternary (h : Perfect C 3) :
    ∃ z w : J → A, ∃ S : Finset (J → A), S ⊆ C ∧ S.card = 5 ∧
      ∀ y ∈ S, (errors z y).card + (errors w y).card ≤ 4 := by
  obtain ⟨j,a,b,c,ja,jb,jc,ab,ac,bc,_⟩ :=
    card_eq_four.mp (show (univ : Finset J).card = 4 by rw [card_univ,h.length])
  obtain ⟨z,x,hx,ex⟩ := one_away h j
  obtain ⟨u,hu,eu⟩ := find_pair h hx ex (pair_size ab) (by simp [ja,jb])
  obtain ⟨s,hs,es⟩ := find_pair h hx ex (pair_size ac) (by simp [ja,jc])
  obtain ⟨t,ht,et⟩ := find_pair h hx ex (pair_size bc) (by simp [jb,jc])
  have xu : x ≠ u := by
    intro e;rw [e,eu] at ex
    have := congrArg card ex
    simp [ab] at this
  have xs : x ≠ s := by
    intro e;rw [e,es] at ex
    have := congrArg card ex
    simp [ac] at this
  have xt : x ≠ t := by
    intro e;rw [e,et] at ex
    have := congrArg card ex
    simp [bc] at this
  have us : u ≠ s := by
    intro e;rw [e,es] at eu
    have : b ∈ ({a,c} : Finset J) := by rw [eu];simp
    simp [ab.symm,bc] at this
  have ut : u ≠ t := by
    intro e;rw [e,et] at eu
    have : a ∈ ({b,c} : Finset J) := by rw [eu];simp
    simp [ab,ac] at this
  have st : s ≠ t := by
    intro e;rw [e,et] at es
    have : a ∈ ({b,c} : Finset J) := by rw [es];simp
    simp [ab,ac] at this
  have xa : x a = z a := outside ex (by simp [ja.symm])
  have xb : x b = z b := outside ex (by simp [jb.symm])
  have xc : x c = z c := outside ex (by simp [jc.symm])
  have uj : u j = z j := outside eu (by simp [ja,jb])
  have uc : u c = z c := outside eu (by simp [ac.symm,bc.symm])
  have sa : s a ≠ z a := inside es (by simp)
  have tb : t b ≠ z b := inside et (by simp)
  have ub : u b ≠ z b := inside eu (by simp)
  have su : s a ≠ u a := fun e => us.symm (common_letter h hs hu
    (by rw [es,pair_size ac]) (by rw [eu,pair_size ab]) sa e)
  have tu : t b ≠ u b := fun e => ut.symm (common_letter h ht hu
    (by rw [et,pair_size bc]) (by rw [eu,pair_size ab]) tb e)
  obtain ⟨v,hv,agree⟩ := h.recover {j,b} (pair_size jb) (changed z a (s a))
  have va : v a = s a := by rw [agree a (by simp [ja.symm,ab])];simp [changed]
  have vc : v c = z c := by rw [agree c (by simp [jc.symm,bc.symm])];simp [changed,ac.symm]
  have vx : v ≠ x := fun e => sa (va.symm.trans ((congrFun e a).trans xa))
  have vu : v ≠ u := fun e => su (va.symm.trans (congrFun e a))
  have vs : v ≠ s := fun e => inside es (i := c) (by simp) ((congrFun e c).symm.trans vc)
  have vt : v ≠ t := fun e => inside et (i := c) (by simp) ((congrFun e c).symm.trans vc)
  have vb : v b = t b := by
    apply third h ub.symm tb tu
    · intro e
      have := (h.dist x hx v hv vx.symm).trans
        (two_agreements h bc (e.trans xb.symm) (vc.trans xc.symm))
      omega
    · intro e
      have := (h.dist u hu v hv vu.symm).trans
        (two_agreements h bc e (vc.trans uc.symm))
      omega
  let w := changed v j (z j)
  have wj : w j = z j := by simp [w,changed]
  have wc : w c = z c := by simp [w,changed,jc.symm,vc]
  have wa : w a = s a := by simp [w,changed,ja.symm,va]
  have wb : w b = t b := by simp [w,changed,jb.symm,vb]
  have ev : (errors w v).card ≤ 1 := by
    have hs : errors w v ⊆ {j} := by
      intro i hi
      by_contra hn
      have hn' : i ≠ j := fun e => hn (mem_singleton.mpr e)
      exact bad.mp hi (by simp [w,changed,hn'])
    simpa using card_le_card hs
  refine ⟨z,w,{v,x,u,s,t},?_,?_,?_⟩
  · simp [insert_subset_iff,hx,hu,hs,ht,hv]
  · simp [vx,vu,vs,vt,xu,xs,xt,us,ut,st]
  intro y hy
  simp only [mem_insert,mem_singleton] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl
  · exact Nat.add_le_add (one_agreement h vc) ev
  · rw [ex,card_singleton]
    exact Nat.add_le_add_left (one_agreement h (xc.trans wc.symm)) _
  · rw [eu,pair_size ab]
    exact Nat.add_le_add_left (two_agreements h jc (uj.trans wj.symm) (uc.trans wc.symm)) _
  · rw [es,pair_size ac]
    have sj : y j = z j := outside es (by simp [ja,jc])
    exact Nat.add_le_add_left (two_agreements h ja (sj.trans wj.symm) wa.symm) _
  · rw [et,pair_size bc]
    have tj : y j = z j := outside et (by simp [jb,jc])
    exact Nat.add_le_add_left (two_agreements h jb (tj.trans wj.symm) wb.symm) _

end
end Interleaved.Repeat
