import Pilot.PhaseRecovery.TwoSteps
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Finset
noncomputable section
namespace PhaseRecovery.Laurent

theorem en_triangle (P Q : Poly) : Real.sqrt (en (P+Q)) ≤ Real.sqrt (en P) + Real.sqrt (en Q) := by
  let S := P.support ∪ Q.support
  have hp : P.support ⊆ S := subset_union_left
  have hq : Q.support ⊆ S := subset_union_right
  have he : en (P+Q) = en P + en Q + 2*corr P Q := by
    have h : (P+Q).support ⊆ S := Finsupp.support_add
    rw [corr_on P Q S hp,en,en,en,mass_on (by simp) h,mass_on (by simp) hp,mass_on (by simp) hq,
      mul_sum,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    change ((↑(P i + Q i):ℝ)^2) = (P i:ℝ)^2+(Q i:ℝ)^2+2*((P i:ℝ)*Q i)
    rw [Int.cast_add]; ring
  have hc : corr P Q ≤ Real.sqrt (en P)*Real.sqrt (en Q) := by
    rw [← Real.sqrt_mul (en_nonneg P)]
    exact (le_abs_self _).trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (corr_cs P Q))
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [he,add_sq,Real.sq_sqrt (en_nonneg _),Real.sq_sqrt (en_nonneg _)]
  linarith only [hc]

theorem two_upper (a b : ℤ) (X : Finset ℤ) :
    Real.sqrt (en (two (3*a) (3*b)*binary X^3)) ≤
      12*Real.sqrt (mass (mark 9) ((two a b*binary X)^3)) + 52*Real.sqrt (25*(X.card:ℝ)^2+7*M X) := by
  let G := two (3*a) (3*b)
  let K := mass (mark 9) ((two a b*binary X)^3)
  let R := en (rem6 X)
  have hr : 0 ≤ R := en_nonneg _
  have hk : 0 ≤ K := mass_nonneg (mark_nonneg _) _
  have hu : Real.sqrt (en (G*thin X)) ≤ 12*Real.sqrt K + 48*Real.sqrt R := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    have h : en (G*thin X) ≤ 144*(K+16*R) := (two_thin _ _ _).trans
      (mul_le_mul_of_nonneg_left (two_mod a b X) (by norm_num))
    rw [add_sq,mul_pow,mul_pow,Real.sq_sqrt hk,Real.sq_sqrt hr]
    linarith only [h,mul_nonneg (Real.sqrt_nonneg K) (Real.sqrt_nonneg R)]
  have hv : Real.sqrt (en (G*rem6 X)) ≤ 4*Real.sqrt R := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt hr]
    exact (young _ _).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (wt_nonneg _) (two_wt _ _) _) hr)
  change Real.sqrt (en (G*binary X^3)) ≤ 12*Real.sqrt K + _
  rw [show G*binary X^3 = G*thin X+G*rem6 X by unfold rem6; ring]
  refine (en_triangle _ _).trans ?_
  have he : Real.sqrt R ≤ Real.sqrt (25*(X.card:ℝ)^2+7*M X) := Real.sqrt_le_sqrt (rem6_en X)
  linarith only [he,hu,hv]

theorem two_lower (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) (X : Finset ℤ) :
    2*Real.sqrt ((max ((X.card:ℝ)-3*Lstar X) 0)^3) ≤ Real.sqrt (en (two a b*binary X^3)) := by
  let G := two a b
  let D := max ((X.card:ℝ)-3*Lstar X) 0
  have hd : 0 ≤ D := le_max_right _ _
  have hg : 4 ≤ en G := two_en _ _ ha hb
  have hp : 0 < en G := by linarith
  have hw : wt G ^ 2 ≤ 4*en G := by
    have h : wt G ^ 2 ≤ 4^2 := pow_le_pow_left₀ (wt_nonneg _) (two_wt _ _) _
    linarith only [h,hg]
  have hl : D*en G ≤ en (G*binary X) := by
    unfold D
    rw [max_mul_of_nonneg _ _ hp.le,zero_mul]
    refine (max_le_max ?_ le_rfl).trans (filtered_second G X)
    have hL : 0 ≤ Lstar X := Nat.cast_nonneg _
    linarith only [mul_le_mul_of_nonneg_left hw hL]
  have hh : 4*D^3 ≤ en (G*binary X^3) := by
    apply le_of_mul_le_mul_right _ (pow_pos hp 2)
    refine le_trans ?_ (weighted_jensen G (binary X))
    refine le_trans ?_ (pow_le_pow_left₀ (mul_nonneg hd hp.le) hl 3)
    rw [mul_pow]
    linarith only [mul_le_mul_of_nonneg_right hg (show 0 ≤ D^3*en G^2 by positivity)]
  change 2*Real.sqrt (D^3) ≤ Real.sqrt (en (G*binary X^3))
  rw [← Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2),← Real.sqrt_mul (sq_nonneg _)]
  exact Real.sqrt_le_sqrt (by norm_num; exact hh)

theorem theorem_B5 (X : Finset ℤ) (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) :
    2*(max ((X.card:ℝ)-3*Lstar X) 0)^((3:ℝ)/2) ≤
      12*Real.sqrt ((keys 9 ((two a b*binary X)^3)).card:ℝ) + 52*Real.sqrt (25*(X.card:ℝ)^2+7*M X) := by
  have h := (two_lower (3*a) (3*b) (by omega) (by omega) X).trans (two_upper a b X)
  rw [mark_eq,Real.sqrt_eq_rpow,← Real.rpow_natCast_mul (le_max_right _ _)] at h
  norm_num only [Nat.cast_ofNat,show (3:ℝ)*(1/2)=3/2 by ring] at h
  exact h

end PhaseRecovery.Laurent
#print axioms PhaseRecovery.Laurent.theorem_B5
