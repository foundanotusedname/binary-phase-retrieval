import Pilot.PhaseRecovery.Residues
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open MeasureTheory Finset
open scoped ComplexConjugate
noncomputable section
namespace PhaseRecovery.Orbit
open Torus Littlewood

theorem geom_mean (b : ℂ) (hb : ‖b‖ < 1) :
    (∫ t : T, (1-b*fourier 1 t)⁻¹) = 1 := by
  let f := fun (n : ℕ) (t : T) => (b * fourier 1 t)^n
  have hc (n : ℕ) : Continuous (f n) := (continuous_const.mul (fourier 1).continuous).pow n
  have hn (t : T) : ‖b * fourier 1 t‖ = ‖b‖ := by rw [norm_mul,char_norm,mul_one]
  have hs : Summable (fun n => ∫ t, ‖f n t‖) := by
    have h (n : ℕ) : (∫ t, ‖f n t‖) = ‖b‖^n := by
      simp only [f,norm_pow,hn]
      rw [volume_haar,integral_const,measureReal_univ_eq_one,one_smul]
    simp_rw [h]
    exact summable_geometric_of_lt_one (norm_nonneg _) hb
  have he (n : ℕ) : (∫ t, f n t) = if n = 0 then 1 else 0 := by
    simp only [f,mul_pow,← Fejer.one_pow,integral_const_mul,char_integral]
    by_cases h : n=0 <;> simp [h]
  have ht (t : T) : (∑' n, f n t) = (1-b*fourier 1 t)⁻¹ := by
    exact (hasSum_geometric_of_norm_lt_one (show ‖b * fourier 1 t‖ < 1 by rw [hn]; exact hb)).tsum_eq
  have ha := hasSum_integral_of_summable_integral_norm (F := f) (fun n => int_cont (hc n)) hs
  simp only [ht,he] at ha
  exact ha.unique (hasSum_ite_eq 0 (1:ℂ))

theorem poisson_re (z : ℂ) (hz : ‖z‖ < 1) :
    (1-‖z‖^2)/‖1-z‖^2 = 2*((1-z)⁻¹).re-1 := by
  have hn : 1-z ≠ 0 := sub_ne_zero.mpr fun he => by rw [← he,norm_one] at hz; exact (lt_irrefl _ hz)
  have hp : 0 < Complex.normSq (1-z) := Complex.normSq_pos.mpr hn
  rw [Complex.inv_re,← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq]
  field_simp
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.one_re,Complex.sub_im,Complex.one_im]
  ring

def poisson (b : ℂ) (t : T) : ℝ := (1-‖b‖^2)/‖1-b*fourier 1 t‖^2

theorem denom_ne (b : ℂ) (hb : ‖b‖ < 1) (t : T) : 1-b*fourier 1 t ≠ 0 := by
  intro h
  have he := congrArg norm (sub_eq_zero.mp h)
  rw [norm_one,norm_mul,char_norm,mul_one] at he
  linarith

theorem poisson_cont (b : ℂ) (hb : ‖b‖ < 1) : Continuous (poisson b) := by
  exact continuous_const.div (((continuous_const.sub (continuous_const.mul
    (fourier 1).continuous)).norm).pow 2) (fun t => pow_ne_zero 2 (norm_ne_zero_iff.mpr (denom_ne b hb t)))

theorem poisson_mean (b : ℂ) (hb : ‖b‖ < 1) : (∫ t, poisson b t) = 1 := by
  let g : T → ℂ := fun t => (1-b*fourier 1 t)⁻¹
  have hc : Continuous g := (continuous_const.sub (continuous_const.mul (fourier 1).continuous)).inv₀ (denom_ne b hb)
  have hr : Continuous (fun t => (g t).re) := Complex.continuous_re.comp hc
  have he (t : T) : poisson b t = 2*(g t).re-1 := by
    have h := poisson_re (b*fourier 1 t) (by rw [norm_mul,char_norm,mul_one]; exact hb)
    rwa [norm_mul,char_norm,mul_one] at h
  have hi : (∫ t, (g t).re) = (∫ t, g t).re := Complex.reCLM.integral_comp_comm (int_cont hc)
  have hmean : (∫ t, g t) = 1 := geom_mean b hb
  simp_rw [he]
  rw [integral_sub (int_cont (continuous_const.mul hr)) (int_cont continuous_const),integral_const_mul,
    hi,hmean,Complex.one_re,volume_haar,integral_const,measureReal_univ_eq_one,one_smul]
  norm_num

end PhaseRecovery.Orbit
#print axioms PhaseRecovery.Orbit.poisson_mean
