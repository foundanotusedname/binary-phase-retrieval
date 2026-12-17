import Pilot.PhaseRecovery.FilterNorm
import Mathlib.Data.Finset.Lattice.Fold

open Finset
noncomputable section
namespace PhaseRecovery.Laurent
open NegativeMoment (coeff)

def Lstar (X : Finset ℤ) : ℝ := (((supp X).erase 0).sup (C X) : ℕ)

theorem cle (X : Finset ℤ) (i : ℤ) (hi : i ≠ 0) : (C X i:ℝ) ≤ Lstar X := by
  unfold Lstar
  apply Nat.cast_le.mpr
  by_cases h : C X i = 0
  · rw [h]; exact Nat.zero_le _
  obtain ⟨a,ha⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
  obtain ⟨ha,hb⟩ := mem_filter.mp ha
  exact Finset.le_sup (f := C X) (mem_erase.mpr ⟨hi,mem_image.mpr
    ⟨(a,a+i),mem_product.mpr ⟨ha,hb⟩,by simp⟩⟩)

theorem auto_binary (X : Finset ℤ) (i : ℤ) : (binary X * rev (binary X)) (0-i) = C X i := by
  rw [conv,binary_support,C,card_filter,Nat.cast_sum]
  refine sum_congr rfl fun a ha => ?_
  rw [rev_apply,show -(0-i-a) = a+i by ring,binary_apply,if_pos ha,one_mul,binary_apply]
  simp

theorem filtered_second (H : Poly) (X : Finset ℤ) :
    max ((X.card:ℝ)*en H-Lstar X*(wt H^2-en H)) 0 ≤ en (H*binary X) := by
  refine max_le ?_ (en_nonneg _)
  let A := H * rev H
  let S := insert 0 A.support
  have hs : A.support ⊆ S := subset_insert _ _
  have h0 : (A 0:ℝ) = en H := (en_eq H).symm
  have hnn : 0 ≤ Lstar X := Nat.cast_nonneg _
  have hw : wt A ≤ wt H^2 := by simpa only [A,wt_rev,sq] using wt_mul H (rev H)
  have he : en (H*binary X) = ∑ i ∈ S, (A i:ℝ) * C X i := by
    rw [en_eq,corr,rev_mul,show H*binary X*(rev H*rev (binary X)) = A*(binary X*rev (binary X)) by unfold A; ring,conv_real]
    simp only [auto_binary,Int.cast_natCast]
    refine sum_subset hs fun i _ hi => ?_
    rw [not_ne_iff.mp (mt Finsupp.mem_support_iff.mpr hi),Int.cast_zero,zero_mul]
  have hu : (X.card+Lstar X:ℝ)*en H ≤ en (H*binary X) + Lstar X * wt A := by
    rw [he,wt,mass_on (by simp) hs,mul_sum,← sum_add_distrib]
    have hsum : (∑ i ∈ S, if (0:ℤ) = i then (X.card+Lstar X:ℝ)*en H else 0) =
        (X.card+Lstar X:ℝ)*en H := by rw [sum_ite_eq,if_pos (mem_insert_self _ _)]
    rw [← hsum]
    refine sum_le_sum fun i _ => ?_
    by_cases hi : i = 0
    · subst i
      have e : C X 0 = X.card := by
        unfold C
        exact congrArg Finset.card (filter_true_of_mem fun a ha => by simpa using ha)
      rw [if_pos rfl,h0,e,abs_of_nonneg (en_nonneg _)]
      exact le_of_eq (by ring)
    rw [if_neg (Ne.symm hi)]
    have h := mul_le_mul_of_nonneg_left (cle X i hi) (abs_nonneg (A i:ℝ))
    linarith only [h,mul_le_mul_of_nonneg_right (neg_abs_le (A i:ℝ)) (Nat.cast_nonneg (α := ℝ) (C X i))]
  linarith only [hu,mul_le_mul_of_nonneg_left hw hnn]

theorem wt_cube (H : Poly) : wt (H^3) ≤ wt H ^ 3 := by
  rw [pow_succ,sq,pow_succ (wt H),sq]
  exact (wt_mul _ _).trans (mul_le_mul_of_nonneg_right (wt_mul _ _) (wt_nonneg _))

theorem coeff_bound (H Q : Poly) (a : ℝ) (hq : ∀ j, |(Q j:ℝ)| ≤ a) (i : ℤ) :
    |((H*Q) i:ℝ)| ≤ wt H * a := by
  rw [conv_real,wt,mass,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hq _) (abs_nonneg _)

def tail (X : Finset ℤ) : Poly := (binary X ^ 3).filter (fun j => 6 < coeff X j)

theorem tail_apply (X : Finset ℤ) (j : ℤ) :
    tail X j = if 6 < coeff X j then (coeff X j:ℤ) else 0 := by
  rw [tail,Finsupp.filter_apply,binary_cube]

theorem tail_energy (X : Finset ℤ) : en (tail X) ≤ 7*(M X:ℝ) := by
  have h : (tail X).support ⊆ NegativeMoment.keys X := by
    intro j hj
    rw [Finsupp.mem_support_iff,tail_apply] at hj
    rw [NegativeMoment.mem_keys]; split at hj <;> omega
  rw [en,mass_on (by simp) h]
  refine le_trans (le_of_eq (sum_congr rfl fun j _ => ?_)) (large_coeff_sq X)
  rw [tail_apply]; split <;> simp

theorem small_cube (X : Finset ℤ) (i : ℤ) : |(((binary X ^ 3 - tail X) i):ℝ)| ≤ 6 := by
  rw [Finsupp.sub_apply,binary_cube,tail_apply]
  split
  · simp
  next h => rw [sub_zero,Int.cast_natCast,Nat.abs_cast]; exact_mod_cast le_of_not_gt h

theorem point_filter (d t a : ℝ) (h : |d-t| ≤ a) :
    d^2 ≤ 4*t^2 + (2*a)^8 * (|d|⁻¹)^6 := by
  by_cases hd : d = 0
  · subst d; norm_num; positivity
  rcases le_total |d| (2*a) with h1|h1
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    calc
      _ = |d|^8 * (|d|⁻¹)^6 := by
        rw [inv_pow,show (8:ℕ) = 2 + 6 from rfl,pow_add,mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ (abs_ne_zero.mpr hd)),mul_one,sq_abs]
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) h1 _) (by positivity)
  have h2 : |d| ≤ 2*|t| := by linarith only [h1,h,abs_add_le (d-t) t,show |d-t+t|=|d| by rw [sub_add_cancel]]
  refine le_add_of_le_of_nonneg ?_ (by positivity)
  simpa only [mul_pow,sq_abs,show (2:ℝ)^2 = 4 by norm_num] using pow_le_pow_left₀ (abs_nonneg _) h2 2

theorem upper_filter (H : Poly) (X : Finset ℤ) :
    en ((H*binary X)^3) ≤ 28*wt H^6*M X+(12*wt H^3)^8 * negSix (H*binary X) := by
  let D := (H*binary X)^3
  let T := H^3 * tail X
  let S := D.support ∪ T.support
  have hH := wt_nonneg H
  have he : en T ≤ (wt H^3)^2 * (7*M X) := by
    exact (young _ _).trans (mul_le_mul (pow_le_pow_left₀ (wt_nonneg _) (wt_cube H) _) (tail_energy X)
      (en_nonneg _) (sq_nonneg _))
  have hs : en D ≤ 4 * en T + (12*wt H^3)^8 * negSix (H*binary X) := by
    have hD : D.support ⊆ S := subset_union_left
    have hT : T.support ⊆ S := subset_union_right
    rw [en,en,negSix,mass_on (by simp) hD,mass_on (by simp) hT,mass_on (by simp) hD,
      mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have h : |(D i:ℝ)-T i| ≤ wt H^3*6 := by
      rw [← Int.cast_sub,← Finsupp.sub_apply,show D-T = H^3*(binary X^3-tail X) by
        unfold D T; rw [mul_pow,mul_sub]]
      exact (coeff_bound _ _ 6 (small_cube X) i).trans (mul_le_mul_of_nonneg_right (wt_cube _) (by norm_num))
    have hp := point_filter _ _ _ h
    rw [show 2*(wt H^3*6) = 12*wt H^3 by ring] at hp
    exact hp
  exact hs.trans (add_le_add (by linarith only [he]) le_rfl)

theorem theorem_B6 {ι : Type*} (X : Finset ℤ) (H : Poly) (I : Finset ι) (P : ι → Poly)
    (hz : H*binary X = ∏ i ∈ I, P i) :
    (max ((X.card:ℝ)*en H-Lstar X*(wt H^2-en H)) 0)^3 ≤
      28*wt H^6*M X+(12*wt H^3)^8 * ∏ i ∈ I, omega (P i).support.card := by
  refine (pow_le_pow_left₀ (le_max_right _ _) (filtered_second H X) 3).trans ?_
  refine (unweighted_jensen _).trans ((upper_filter H X).trans ?_)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (theorem_B4_product _ I P hz) (by positivity))

end PhaseRecovery.Laurent
#print axioms PhaseRecovery.Laurent.filtered_second
#print axioms PhaseRecovery.Laurent.theorem_B6
