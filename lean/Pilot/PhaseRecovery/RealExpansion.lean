import Pilot.PhaseRecovery.OuterAnalytic
import Pilot.PhaseRecovery.PowerExpansion

open AddCircle MeasureTheory Filter Finset
open scoped ComplexConjugate
noncomputable section
namespace PhaseRecovery.Outer
open Torus Littlewood

theorem char_reflect (n : ℤ) (t : T) : fourier n (-t) = fourier (-n) t := by
  simp only [fourier_apply,smul_neg,neg_smul]

theorem real_poly_even (S : Finset ℤ) (a : ℤ → ℝ) (t : T) :
    poly S (fun j => (a j:ℂ)) (-t) = conj (poly S (fun j => (a j:ℂ)) t) := by
  simp only [poly,char_reflect,fourier_neg,map_sum,map_mul,Complex.conj_ofReal]

theorem even_coeff (l : T → ℝ) (he : ∀ t, l (-t) = l t) (n : ℤ) :
    ((fourierCoeff (fun t => (l t:ℂ)) n).re:ℂ) = fourierCoeff (fun t => (l t:ℂ)) n := by
  have h : conj (fourierCoeff (fun t => (l t:ℂ)) n) = fourierCoeff (fun t => (l t:ℂ)) n := by
    rw [← fourier_conjugate,fourierCoeff_eq_intervalIntegral _ _ 0,
      fourierCoeff_eq_intervalIntegral _ _ (-1)]
    simp only [zero_add,neg_add_cancel,div_one,one_smul]
    have hneg := intervalIntegral.integral_comp_neg (a := (0:ℝ)) (b := 1)
      (fun x : ℝ => fourier (-n) (x : T) • (l x:ℂ))
    rw [neg_zero] at hneg
    rw [← hneg]
    simp only [AddCircle.coe_neg,char_reflect,he]
  apply Complex.ext
  · simp
  · have hi := congrArg Complex.im h
    simp only [Complex.conj_im] at hi
    simp only [Complex.ofReal_im]
    linarith

theorem real_expansion (l : T → ℝ) (he : ∀ t, l (-t) = l t)
    (hs : Summable (fourierCoeff (fun t => (l t:ℂ)))) :
    ∃ d : ℕ → ℝ, Summable d ∧ d 0 = 1 ∧
      ∀ z : ℂ, ‖z‖ ≤ 1 → valSeries d z = diskFactor (fun t => (l t:ℂ)) z := by
  let f := fun t => (l t:ℂ)
  let a := fun n : ℕ => if n = 0 then (0:ℝ) else -(fourierCoeff f n).re
  have ha : Summable a := by
    refine Summable.of_norm_bounded _ (hs.norm.comp_injective Nat.cast_injective) ?_
    intro n
    change ‖a n‖ ≤ ‖fourierCoeff f n‖
    unfold a
    split
    · rw [norm_zero]; exact norm_nonneg _
    · rw [norm_neg,Real.norm_eq_abs]; exact Complex.abs_re_le_norm _
  have hev (z : ℂ) (hz : ‖z‖ ≤ 1) : valSeries a z = -halfSeries f z := by
    rw [valSeries,(disk_sum ha hz).tsum_eq_zero_add,halfSeries,← tsum_neg]
    simp only [a,if_pos rfl,Complex.ofReal_zero,zero_mul,zero_add,Nat.succ_ne_zero,if_false,
      Complex.ofReal_neg,Nat.cast_succ,f,even_coeff l he,neg_mul]
  obtain ⟨d,hd,h⟩ := exponential_series ha
  have hv (z : ℂ) (hz : ‖z‖ ≤ 1) : valSeries d z = diskFactor f z := by
    rw [h z hz,hev z hz,diskFactor]
  refine ⟨d,hd,?_,hv⟩
  have hzero := hv 0 (by simp)
  rw [valSeries,(disk_sum hd (show ‖(0:ℂ)‖ ≤ 1 by simp)).tsum_eq_zero_add,disk_zero] at hzero
  simpa using hzero

theorem poly_expansion (S : Finset ℤ) (a : ℤ → ℝ) (τ : ℝ) :
    ∃ d : ℕ → ℝ, Summable d ∧ d 0 = 1 ∧
      ∀ z : ℂ, ‖z‖ ≤ 1 → valSeries d z =
        diskFactor (fun t => (logProfile (poly S (fun j => (a j:ℂ))) τ t:ℂ)) z := by
  refine real_expansion _ ?_ (logProfile_summable _ _ _)
  intro t
  simp only [logProfile,real_poly_even,Complex.norm_conj]

end PhaseRecovery.Outer
#print axioms PhaseRecovery.Outer.poly_expansion
