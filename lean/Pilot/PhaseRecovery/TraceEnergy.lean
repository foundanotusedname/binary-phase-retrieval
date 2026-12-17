import Pilot.PhaseRecovery.RealExpansion

open MeasureTheory AddCircle Finset
open scoped ComplexConjugate
noncomputable section
namespace PhaseRecovery.Outer
open Torus Littlewood

theorem log_sq_upper (x : ℝ) (hx : 0 ≤ x) : Real.log (1+x^2) ≤ x := by
  rw [Real.log_le_iff_le_exp (by positivity)]
  have h := Real.add_one_le_exp (x/8)
  have hh := pow_le_pow_left₀ (by positivity) h 8
  rw [← Real.exp_nat_mul,show (↑(8:ℕ):ℝ) * (x/8) = x by norm_num; ring] at hh
  refine le_trans ?_ hh
  have h4 : 0 ≤ x^4 := by positivity
  have h5 : 0 ≤ x^5 := by positivity
  have h6 : 0 ≤ x^6 := by positivity
  have h7 : 0 ≤ x^7 := by positivity
  have h8 : 0 ≤ x^8 := by positivity
  have h3 : 0 ≤ x*(x-3)^2 := mul_nonneg hx (sq_nonneg _)
  nlinarith only [hx,h3,h4,h5,h6,h7,h8,pow_nonneg hx 3]

theorem log_mean_upper {U : T → ℂ} (hc : Continuous U) {τ : ℝ} (ht : 0 < τ) :
    (∫ t, logProfile U τ t) ≤ l1 U/τ := by
  rw [l1,← integral_div]
  apply integral_mono (int_cont (logProfile_cont hc τ)) (int_cont (hc.norm.div_const τ))
  intro t
  unfold logProfile
  rw [← div_pow]
  exact log_sq_upper _ (by positivity)

theorem product_scalar {x τ b : ℝ} (hx : 0 ≤ x) (ht : 0 < τ) (hb : 0 ≤ b) :
    b / (1 + x^2/τ^2) * x^2 ≤ b * τ * x / 2 := by
  have hp : 0 < 1 + x^2/τ^2 := by positivity
  rw [div_mul_eq_mul_div,div_le_iff₀ hp]
  field_simp
  rw [le_div_iff₀ (by positivity)]
  nlinarith only [mul_nonneg (mul_nonneg (mul_nonneg hb hx) ht.le) (sq_nonneg (τ-x))]

def traceFactor (U : T → ℂ) (τ : ℝ) (t : T) : ℂ :=
  diskFactor (fun x => (logProfile U τ x:ℂ)) (fourier (-1) t)

theorem trace_cont {U : T → ℂ} {τ : ℝ}
    (hs : Summable (fourierCoeff (fun t => (logProfile U τ t:ℂ)))) :
    Continuous (traceFactor U τ) := by
  let f := fun t => (logProfile U τ t:ℂ)
  have he : Continuous (fun t : T => halfSeries f (fourier (-1) t)) := by
    refine continuous_tsum (fun n => continuous_const.mul ((fourier (-1)).continuous.pow (n+1)))
      (pos_summable hs) ?_
    intro n t
    exact half_bound f n (char_norm (-1) t).le
  exact he.neg.cexp

theorem trace_identity (S : Finset ℤ) (a : ℤ → ℝ) (τ : ℝ) (t : T) :
    ‖traceFactor (poly S (fun j => (a j:ℂ))) τ t‖^2 =
      Real.exp (∫ x, logProfile (poly S (fun j => (a j:ℂ))) τ x) /
      (1 + ‖poly S (fun j => (a j:ℂ)) t‖^2/τ^2) := by
  have h := exact_boundary S (fun j => (a j:ℂ)) τ (-t)
  simpa only [traceFactor,char_reflect,real_poly_even,Complex.norm_conj] using h

theorem trace_energy (S : Finset ℤ) (a : ℤ → ℝ) {τ : ℝ} (ht : 0 < τ)
    (hs : l1 (poly S (fun j => (a j:ℂ)))/τ ≤ 1/4) :
    let U := poly S (fun j => (a j:ℂ))
    l2 (traceFactor U τ)^2 ≤ 1+2*(l1 U/τ) ∧
      l2 (fun t => traceFactor U τ t * U t)^2 ≤ τ*l1 U := by
  intro U
  have hu : Continuous U := continuous_poly _ _
  have hd : Continuous (traceFactor U τ) := trace_cont (logProfile_summable _ _ _)
  have ha : 0 ≤ l1 U/τ := div_nonneg (integral_nonneg fun _ => norm_nonneg _) ht.le
  have hb : Real.exp (∫ x, logProfile U τ x) ≤ 1+2*(l1 U/τ) :=
    exp_bound ha hs ((log_mean_upper hu ht).trans (by linarith))
  have hb' : Real.exp (∫ x, logProfile U τ x) ≤ 2 := by linarith
  constructor
  · rw [l2_sq]
    have h (t : T) : ‖traceFactor U τ t‖^2 ≤ 1+2*(l1 U/τ) := by
      rw [trace_identity]
      exact (div_le_self (Real.exp_pos _).le (le_add_of_nonneg_right (by positivity))).trans hb
    have hi := integral_mono (int_cont (hd.norm.pow 2)) (int_cont continuous_const) h
    rwa [volume_haar,integral_const,measureReal_univ_eq_one,one_smul,← volume_haar] at hi
  · rw [l2_sq,l1,← integral_const_mul]
    refine integral_mono (int_cont ((hd.mul hu).norm.pow 2)) (int_cont (continuous_const.mul hu.norm)) ?_
    intro t
    dsimp only
    rw [norm_mul,mul_pow,trace_identity]
    refine (product_scalar (norm_nonneg _) ht (Real.exp_pos _).le).trans ?_
    nlinarith only [mul_le_mul_of_nonneg_right hb' (mul_nonneg ht.le (norm_nonneg (U t)))]

end PhaseRecovery.Outer
#print axioms PhaseRecovery.Outer.trace_energy
