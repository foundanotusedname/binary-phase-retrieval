import Pilot.PhaseRecovery.Outer
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open AddCircle MeasureTheory Filter
open scoped Real
open scoped ContDiff ComplexConjugate
noncomputable section
namespace PhaseRecovery.Outer
open Torus Littlewood

/-- A full period on the unit circle, with the same normalization as `moment`. -/
theorem circle_interval (f : T → ℂ) (n : ℤ) :
    fourierCoeff f n = fourierCoeffOn (show (0:ℝ) < 1 by norm_num) (fun x : ℝ => f x) n := by
  rw [fourierCoeff_eq_intervalIntegral f n 0, fourierCoeffOn_eq_integral]
  rw [sub_zero,zero_add]

theorem smooth_step {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hp : f 1 = f 0)
    {n : ℤ} (hn : n ≠ 0) :
    ‖fourierCoeffOn (show (0:ℝ) < 1 by norm_num) f n‖ =
      (1 / (2 * π * |(n:ℝ)|)) * ‖fourierCoeffOn (show (0:ℝ) < 1 by norm_num) (deriv f) n‖ := by
  rw [fourierCoeffOn_of_hasDerivAt zero_lt_one hn
    (fun x _ => ((contDiff_infty_iff_deriv.mp hf).1 x).hasDerivAt)
    ((contDiff_infty_iff_deriv.mp hf).2.continuous.intervalIntegrable _ _)]
  simp only [hp,sub_self,mul_zero,zero_sub,Complex.ofReal_one,Complex.ofReal_zero,sub_zero,
    one_mul,norm_mul,norm_neg,norm_div,norm_one,Complex.norm_I,mul_one,Complex.norm_real,
    abs_of_pos Real.pi_pos,Complex.norm_intCast,Real.norm_eq_abs]
  norm_num

set_option maxHeartbeats 700000 in
theorem smooth_summable {f : T → ℂ} (hf : ContDiff ℝ ∞ (fun x : ℝ => f x)) :
    Summable (fourierCoeff f) := by
  let g := fun x : ℝ => f x
  have hp : (fun x : ℝ => g (x+1)) = g := by
    funext x
    exact congrArg f (AddCircle.coe_add_period (1:ℝ) x)
  have h0 : g 1 = g 0 := by simpa only [zero_add] using congrFun hp 0
  have h1 : deriv g 1 = deriv g 0 := by
    simpa only [zero_add,hp] using (deriv_comp_add_const g 1 0).symm
  let u := deriv (deriv g)
  let B : ℝ := ∫ x in (0:ℝ)..1, ‖u x‖
  have hB (n : ℤ) : ‖fourierCoeffOn (show (0:ℝ) < 1 by norm_num) u n‖ ≤ B := by
    rw [fourierCoeffOn_eq_integral]
    rw [sub_zero]
    simp only [div_one,one_smul,smul_eq_mul]
    refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans_eq ?_
    simp only [char_norm,one_mul,norm_mul,B]
  refine Summable.of_norm_bounded_eventually (fun n : ℤ => (B/(2*π)^2)*(1/(n:ℝ)^2))
    ((Real.summable_one_div_int_pow.mpr (by decide : 1 < 2)).mul_left _) ?_
  filter_upwards [eventually_cofinite_ne (0:ℤ)] with n hn
  rw [circle_interval, smooth_step hf h0 hn, smooth_step (contDiff_infty_iff_deriv.mp hf).2 h1 hn]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hB n) (by positivity))
    (by positivity)).trans_eq ?_
  rw [← mul_assoc,← sq,div_pow,mul_pow,sq_abs]
  ring

def logProfile (U : T → ℂ) (τ : ℝ) (t : T) : ℝ := Real.log (1 + ‖U t‖^2/τ^2)

theorem logProfile_cont {U : T → ℂ} (hc : Continuous U) (τ : ℝ) :
    Continuous (logProfile U τ) :=
  (continuous_const.add ((hc.norm.pow 2).div_const (τ^2))).log (fun _ => by positivity)

theorem poly_smooth (S : Finset ℤ) (a : ℤ → ℂ) :
    ContDiff ℝ ∞ (fun x : ℝ => poly S a x) := by
  unfold poly
  refine ContDiff.sum fun j _ => contDiff_const.mul ?_
  simp only [fourier_coe_apply]
  have h : ContDiff ℝ ∞ (fun x : ℝ => (x:ℂ)) := Complex.ofRealCLM.contDiff
  exact ((contDiff_const.mul h).div_const _).cexp

theorem logProfile_summable (S : Finset ℤ) (a : ℤ → ℂ) (τ : ℝ) :
    Summable (fourierCoeff (fun t => (logProfile (poly S a) τ t : ℂ))) := by
  apply smooth_summable
  have h : ContDiff ℝ ∞ (fun x : ℝ => logProfile (poly S a) τ x) := by
    unfold logProfile
    exact (contDiff_const.add ((ContDiff.norm_sq ℂ (poly_smooth S a)).div_const (τ^2))).log (fun _ => by positivity)
  exact Complex.ofRealCLM.contDiff.comp h

end PhaseRecovery.Outer
#print axioms PhaseRecovery.Outer.smooth_summable
#print axioms PhaseRecovery.Outer.logProfile_summable
