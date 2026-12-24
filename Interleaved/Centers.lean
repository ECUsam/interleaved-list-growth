import Interleaved.Threshold
import Interleaved.RepeatBase

/-! Passing between codewords and errors without a rank assumption on a matrix. -/
namespace Interleaved.Threshold
open Finset Plane
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
variable {K I J : Type} [Field K] [Fintype J] [Fintype I] [Fintype K]
  {C : Submodule K (J → K)} {g L P : ℕ}

omit [Fintype I] [Fintype K] in
lemma joint_sub (Y X : I → J → K) : joint (Y-X) = columns Y X := by
  ext j
  simp only [mem_joint, Pi.sub_apply, sub_ne_zero, mem_columns, ne_comm]

theorem at_center (C : Submodule K (J → K)) (g : ℕ) (Y : I → J → K) :
    (words C g Y).card = (ball C.mkQ (C.mkQ ∘ Y) g).card := by
  have iff (X : I → J → K) : X ∈ words C g Y ↔ Y-X ∈ ball C.mkQ (C.mkQ ∘ Y) g := by
    rw [mem_words,mem_ball,joint_sub]
    simp [sub_eq_self]
  apply card_bij (fun X _ => Y-X) (fun X hx => (iff X).mp hx)
  · intro a _ b _ e
    exact sub_right_injective e
  · intro R hR
    exact ⟨Y-R,(iff _).mpr (by rwa [sub_sub_cancel]),sub_sub_cancel _ _⟩

lemma scalar_word (C : Submodule K (J → K)) (g : ℕ) (Y : Unit → J → K) :
    (words C g Y).card =
    (univ.filter fun x => x ∈ C ∧ (errors (Y ()) x).card ≤ 2*g).card := by
  have he (X : Unit → J → K) : columns Y X = errors (Y ()) (X ()) := by
    ext j
    simp only [mem_columns,Repeat.bad]
    exact ⟨fun ⟨_,h⟩ => h,fun h => ⟨(),h⟩⟩
  apply card_bij (fun X _ => X ())
  · intro X hx
    obtain ⟨hc,h⟩ := mem_words.mp hx
    exact mem_filter.mpr ⟨mem_univ _,hc (),by rwa [← he]⟩
  · intro X _ Z _ hz
    funext u
    exact hz
  · intro x hx
    obtain ⟨_,hc,hd⟩ := mem_filter.mp hx
    exact ⟨fun _ => x,mem_words.mpr ⟨fun _ => hc,by rw [he];exact hd⟩,rfl⟩

theorem scalar_check (h : Peak C g Unit L) : Scalar C.mkQ g L := by
  intro v
  obtain ⟨y,rfl⟩ := C.mkQ_surjective v
  apply le_trans _ (h.1 (fun _ => y))
  rw [at_center]
  let f (e : J → K) : Unit → J → K := fun _ => e
  have hi : Function.Injective f := fun _ _ he => congrFun he ()
  rw [← card_image_of_injective _ hi]
  apply card_le_card
  intro R hr
  obtain ⟨e,he,rfl⟩ := mem_image.mp hr
  obtain ⟨_,hy,hc⟩ := mem_filter.mp he
  exact mem_ball.mpr ⟨fun _ => hy,by simpa [joint,f,supp] using hc⟩

theorem peak_exists (C : Submodule K (J → K)) (g : ℕ) (I : Type) [Fintype I] :
    ∃ n, Peak C g I n := by
  obtain ⟨Y,_,hy⟩ := exists_max_image univ (fun Y : I → J → K => (words C g Y).card)
    univ_nonempty
  exact ⟨_,fun Z => hy Z (mem_univ _),Y,le_rfl⟩

end
end Interleaved.Threshold
