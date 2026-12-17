import Pilot.PhaseRecovery.TwoSteps
import Pilot.PhaseRecovery.Alignment
import Pilot.PhaseRecovery.Distance

open Finset
noncomputable section
namespace PhaseRecovery.Laurent

variable {p : ℤ}

theorem conv_at (A B : Poly) (k i : ℤ) :
    (A*B) k = A i * B (k-i) + ∑ j ∈ A.support.erase i, A j * B (k-j) := by
  rw [conv]
  by_cases h : i ∈ A.support
  · exact (add_sum_erase _ (fun j => A j * B (k-j)) h).symm
  · rw [erase_eq_of_not_mem h,not_ne_iff.mp (mt Finsupp.mem_support_iff.mpr h),zero_mul,zero_add]

theorem survives_mul (hp : Prime p) (A B : Poly) (ha : (keys p A).Nonempty)
    (hb : (keys p B).Nonempty) : (keys p (A*B)).Nonempty := by
  let a := (keys p A).min' ha
  let b := (keys p B).min' hb
  have ha' := (keys_mem p a A).mp (min'_mem _ ha)
  have hb' := (keys_mem p b B).mp (min'_mem _ hb)
  refine ⟨a+b,(keys_mem _ _ _).mpr ?_⟩
  rw [conv_at A B (a+b) a,add_sub_cancel_left]
  intro h
  have ht : p ∣ ∑ j ∈ A.support.erase a, A j * B (a+b-j) := by
    apply Finset.dvd_sum
    intro j hj
    by_cases h1 : p ∣ A j
    · exact dvd_mul_of_dvd_left h1 _
    refine dvd_mul_of_dvd_right ?_ _
    by_contra h2
    have h3 : a ≤ j := min'_le _ _ ((keys_mem _ _ _).mpr h1)
    have h4 : b ≤ a+b-j := min'_le _ _ ((keys_mem _ _ _).mpr h2)
    exact (mem_erase.mp hj).1 (by omega)
  exact (hp.dvd_or_dvd ((dvd_add_left ht).mp h)).elim ha' hb'

theorem survives_diff (hp : Prime p) (a : ℤ) (ha : a ≠ 0) : (keys p (diff a)).Nonempty := by
  refine ⟨0,(keys_mem _ _ _).mpr ?_⟩
  rw [diff,Finsupp.sub_apply,mono_apply,if_neg ha,sub_zero,show (1:Poly) 0 = 1 by change mono 0 1 0 = 1; simp [mono_apply]]
  exact hp.not_dvd_one

theorem different_at (hp : Prime p) (X Y : Finset ℤ) (A B : Poly)
    (h : A * binary X = B * binary Y) (ha : (keys p A).Nonempty) (hne : X ≠ Y) :
    ∃ i, ¬p ∣ A i - B i := by
  have hd : (keys p (binary X - binary Y)).Nonempty := by
    by_contra hn
    apply hne
    ext x
    have hx : p ∣ (binary X - binary Y) x := by
      by_contra hx; exact hn ⟨x,(keys_mem _ _ _).mpr hx⟩
    rw [Finsupp.sub_apply,binary_apply,binary_apply] at hx
    by_cases h1 : x ∈ X <;> by_cases h2 : x ∈ Y <;> simp [h1,h2,hp.not_dvd_one] at hx ⊢
  obtain ⟨j,hj⟩ := survives_mul hp A _ ha hd
  rw [keys_mem,mul_sub,h,← sub_mul,conv] at hj
  by_contra! he
  apply hj
  apply Finset.dvd_sum
  intro i _
  exact dvd_mul_of_dvd_left (by rw [Finsupp.sub_apply,← neg_sub (A i) (B i),dvd_neg]; exact he i) _

theorem isolate (p : ℤ) (X : Finset ℤ) (A : Poly) (x i : ℤ)
    (h : ¬ ∃ j ∈ (keys p A).erase i, x+(i-j) ∈ X) :
    p ∣ (A * binary X) (x+i) - A i * binary X x := by
  rw [conv_at A _ _ i,add_sub_cancel_right,add_sub_cancel_left]
  apply Finset.dvd_sum
  intro j hj
  by_cases hd : p ∣ A j
  · exact dvd_mul_of_dvd_left hd _
  have hm : x+(i-j) ∉ X := fun hm => h ⟨j,mem_erase.mpr ⟨(mem_erase.mp hj).1,
    (keys_mem _ _ _).mpr hd⟩,hm⟩
  rw [binary_apply,add_sub_assoc]
  rw [if_neg hm,mul_zero]; exact dvd_zero _

theorem rev_count (p : ℤ) (A : Poly) : (keys p (rev A)).card = (keys p A).card := by
  have he : keys p (rev A) = (keys p A).image (fun i => -i) := by
    ext i
    rw [keys_mem,rev_apply,mem_image]
    exact ⟨fun h => ⟨-i,(keys_mem _ _ _).mpr h,neg_neg i⟩,by
      rintro ⟨j,hj,rfl⟩; rw [neg_neg]; exact (keys_mem _ _ _).mp hj⟩
  rw [he,card_image_of_injective _ neg_injective]

theorem shift_count (p w : ℤ) (A : Poly) : (keys p (mono w 1*A)).card = (keys p A).card := by
  have he : keys p (mono w 1*A) = (keys p A).image (fun i => w+i) := by
    ext i
    rw [keys_mem,mono,AddMonoidAlgebra.single_mul_apply,one_mul,mem_image]
    exact ⟨fun h => ⟨-w+i,(keys_mem _ _ _).mpr h,by ring⟩,by
      rintro ⟨j,hj,rfl⟩; rw [neg_add_cancel_left]; exact (keys_mem _ _ _).mp hj⟩
  rw [he,card_image_of_injective _ (add_right_injective w)]

theorem diff_count (p a : ℤ) (A : Poly) : (keys p (diff (-a)*A)).card = (keys p (diff a*A)).card := by
  have he : keys p (diff (-a)*A) = keys p (mono (-a) 1 * (diff a*A)) := by
    ext i
    rw [keys_mem,keys_mem,mono,AddMonoidAlgebra.single_mul_apply,one_mul,diff_apply,diff_apply,
      neg_neg,show a+i-a = i by ring,show i- -a = a+i by ring,← neg_sub (A i) (A (a+i)),dvd_neg]
  rw [he,shift_count]

theorem rev_diff (a : ℤ) : rev (diff a) = diff (-a) := by
  have h : ∀ P Q : Poly, rev (P-Q) = rev P - rev Q := by
    intro P Q; ext i; rw [rev_apply,Finsupp.sub_apply,Finsupp.sub_apply,rev_apply,rev_apply]
  rw [diff,h,rev_one,rev_mono,diff]

theorem shift_binary (Y : Finset ℤ) (w : ℤ) :
    binary (Y.image (fun y => w+y)) = mono w 1 * binary Y := by
  ext j
  rw [binary_apply,mono,AddMonoidAlgebra.single_mul_apply,one_mul,binary_apply]
  have h : j ∈ Y.image (fun y => w+y) ↔ -w+j ∈ Y := by
    rw [mem_image]
    exact ⟨by rintro ⟨i,hi,rfl⟩; simpa using hi,fun hj => ⟨_,hj,by ring⟩⟩
  simp only [h]

theorem neg_binary (Y : Finset ℤ) : binary (Y.image (fun y => -y)) = rev (binary Y) := by
  ext j
  rw [binary_apply,rev_apply,binary_apply]
  have h : j ∈ Y.image (fun y => -y) ↔ -j ∈ Y := by
    rw [mem_image]
    exact ⟨by rintro ⟨i,hi,rfl⟩; simpa using hi,fun hj => ⟨_,hj,neg_neg j⟩⟩
  simp only [h]

end PhaseRecovery.Laurent
#print axioms PhaseRecovery.Laurent.survives_mul
#print axioms PhaseRecovery.Laurent.different_at
