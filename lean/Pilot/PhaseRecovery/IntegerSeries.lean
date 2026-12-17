import Pilot.PhaseRecovery.ThreeTest

open Filter MeasureTheory AddCircle Finset Real
noncomputable section
namespace PhaseRecovery.Laurent
open Torus Littlewood Outer

theorem directional_sub (P Q R : Poly) (δ : ℝ) (i : ℤ) :
    directional P δ (Q-R) i = directional P δ Q i - directional P δ R i := by
  let S := (Q-R).support ∪ (Q.support ∪ R.support)
  rw [directional_sum _ _ _ _ S subset_union_left,
    directional_sum _ _ _ _ S (subset_union_left.trans subset_union_right),
    directional_sum _ _ _ _ S (subset_union_right.trans subset_union_right),← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  change ((Q j-R j:ℤ):ℝ)*_ = _
  rw [Int.cast_sub,sub_mul]

theorem directional_shift (P Q : Poly) (δ : ℝ) (i k d : ℤ) :
    directional P δ (mono (-k) d * Q) i = (d:ℝ)*directional P δ Q (i+k) := by
  let D := traceFactor (wave P) δ
  have he : (fun t => D t * wave (mono (-k) d * Q) t) =
      fun t => (d:ℂ) * (fourier (-k) t * (D t * wave Q t)) := by
    funext t
    rw [wave_mul,wave_mono]; ring
  change (moment (fun t => D t * wave (mono (-k) d * Q) t) (-i)).re =
    (d:ℝ)*(moment (fun t => D t * wave Q t) (-(i+k))).re
  rw [he,show -(i+k) = -k + -i by omega,← moment_shift]
  simp only [moment,mul_assoc,integral_const_mul,Complex.mul_re,Complex.intCast_re,Complex.intCast_im,
    zero_mul,sub_zero]

theorem directional_lead (P R : Poly) (δ : ℝ) (j : ℤ) (h : ∀ i > j, R i = 0) :
    directional P δ R j = R j := by
  by_cases hj : j ∈ R.support
  · exact directional_top P δ R hj (fun i hi => le_of_not_gt fun hg => Finsupp.mem_support_iff.mp hi (h i hg))
  · have hn := not_ne_iff.mp (mt Finsupp.mem_support_iff.mpr hj)
    rw [hn,Int.cast_zero]
    apply directional_vanish P δ R (b := j-1) _ (by omega)
    intro i hi
    by_contra! hg
    have hne := Finsupp.mem_support_iff.mp hi
    rcases (show i=j ∨ j < i by omega) with rfl|hlt
    · exact hne hn
    · exact hne (h _ hlt)

theorem first_discrepancy (P Q : Poly) {b : ℤ} (hP : ∀ j ∈ P.support, j ≤ b)
    (hQ : ∀ j ∈ Q.support, j ≤ b) (he : Q b = P b) (hne : P ≠ Q) (δ : ℝ) :
    ∃ k : ℤ, 0 < k ∧ (P-Q) (b-k) ≠ 0 ∧ (∀ i > b-k, (P-Q) i = 0) ∧
      (∀ l < k, headCoeff P δ b P l = headCoeff P δ b Q l) ∧
      headCoeff P δ b P k - headCoeff P δ b Q k = ((P b * (P-Q) (b-k):ℤ):ℝ) := by
  have hh : (P-Q).support.Nonempty := Finsupp.support_nonempty_iff.mpr (sub_ne_zero.mpr hne)
  let j := (P-Q).support.max' hh
  have hj : (P-Q) j ≠ 0 := Finsupp.mem_support_iff.mp (max'_mem _ hh)
  have hh' (i : ℤ) (hi : j < i) : (P-Q) i = 0 := by
    by_contra h
    exact (not_le.mpr hi) (le_max' _ _ (Finsupp.mem_support_iff.mpr h))
  have hjb : j < b := by
    change P j - Q j ≠ 0 at hj
    by_contra! h
    rcases h.eq_or_lt with h|h
    · rw [← h,he,sub_self] at hj; exact hj rfl
    have hp : P j = 0 := by by_contra hn; exact (not_le.mpr h) (hP j (Finsupp.mem_support_iff.mpr hn))
    have hq : Q j = 0 := by by_contra hn; exact (not_le.mpr h) (hQ j (Finsupp.mem_support_iff.mpr hn))
    exact hj (by rw [hp,hq,sub_self])
  refine ⟨b-j,by omega,by rwa [sub_sub_cancel],by rwa [sub_sub_cancel],?_,?_⟩
  · intro l hl
    have h := directional_lead P (P-Q) δ (b-l) (fun i hi => hh' i (by omega))
    rw [directional_sub,hh' _ (by omega : j < b-l),Int.cast_zero,sub_eq_zero] at h
    rw [headCoeff,headCoeff,h]
  · rw [headCoeff,headCoeff,sub_sub_cancel,← mul_sub,← directional_sub,
      directional_lead P _ _ _ hh',Int.cast_mul]

def residue (P Q : Poly) (k d : ℤ) := P-Q-mono (-k) d * Q

theorem residue_apply (P Q : Poly) (k d i : ℤ) :
    residue P Q k d i = (P-Q) i - d*Q (i+k) := by
  change (P-Q) i - (mono (-k) d * Q) i = _
  rw [mono,AddMonoidAlgebra.single_mul_apply,neg_neg,add_comm k]

theorem residue_top (P Q : Poly) {b k d : ℤ} (hb : |P b| = 1) (he : Q b = P b)
    (hq : ∀ j ∈ Q.support, j ≤ b) (hh : ∀ i > b-k, (P-Q) i = 0)
    (hd : d = P b * (P-Q) (b-k)) (i : ℤ) (hi : b-k ≤ i) : residue P Q k d i = 0 := by
  rw [residue_apply]
  rcases hi.eq_or_lt with rfl|hlt
  · rw [sub_add_cancel,he,hd]
    have h2 : P b * P b = 1 := by rw [← sq,← sq_abs,hb,one_pow]
    rw [mul_comm (P b),mul_assoc,h2,mul_one,sub_self]
  · have hz : Q (i+k) = 0 := by
      by_contra hn
      have := hq _ (Finsupp.mem_support_iff.mpr hn)
      omega
    rw [hh _ hlt,hz,mul_zero,sub_self]

theorem second_discrepancy (P Q : Poly) {b k d : ℤ} (hb : |P b| = 1) (he : Q b = P b)
    (hq : ∀ j ∈ Q.support, j ≤ b) (hh : ∀ i > b-k, (P-Q) i = 0)
    (hd : d = P b * (P-Q) (b-k)) (hk : 0 < k) (δ : ℝ) :
    ∃ l m : ℤ, 0 < l ∧ l ≤ k ∧ (l < k → m ≠ 0) ∧
      headCoeff P δ b P (k+l) - headCoeff P δ b Q (k+l) = (d:ℝ)*headCoeff P δ b Q l + (m:ℝ) := by
  let R := residue P Q k d
  let S := insert (b-2*k) R.support
  have hS : S.Nonempty := ⟨_,mem_insert_self _ _⟩
  let j := S.max' hS
  have hj : j = b-2*k ∨ R j ≠ 0 := by
    have h : j ∈ S := max'_mem _ hS
    simpa only [S,mem_insert,Finsupp.mem_support_iff] using h
  have hl : b-2*k ≤ j := le_max' S _ (mem_insert_self _ _)
  have hu : j < b-k := by
    rcases hj with ha|ha
    · omega
    · exact lt_of_not_ge (fun h => ha (residue_top P Q hb he hq hh hd j h))
  have hh' (i : ℤ) (hi : j < i) : R i = 0 := by
    by_contra hn
    exact (not_le.mpr hi) (le_max' S i (mem_insert_of_mem (Finsupp.mem_support_iff.mpr hn)))
  refine ⟨b-k-j,P b * R j,by omega,by omega,?_,?_⟩
  · intro h
    have hp : P b ≠ 0 := by intro h0; simp [h0] at hb
    exact mul_ne_zero hp (hj.resolve_left (by omega))
  · have ht := directional_lead P R δ j hh'
    unfold R residue at ht
    rw [directional_sub,directional_sub,directional_shift] at ht
    simp only [headCoeff,show b-(k+(b-k-j))=j by omega,show b-(b-k-j)=j+k by omega,Int.cast_mul]
    unfold R residue
    rw [← ht]
    ring

end PhaseRecovery.Laurent
#print axioms PhaseRecovery.Laurent.first_discrepancy
#print axioms PhaseRecovery.Laurent.second_discrepancy
