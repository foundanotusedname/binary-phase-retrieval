import Pilot.PhaseRecovery.Poisson

open MeasureTheory Finset Real
open scoped ComplexConjugate
noncomputable section
namespace PhaseRecovery.Orbit
open Torus

def circlePt (x : ℝ) := fourier 1 (x : T)

theorem pt_unit (x : ℝ) : ‖circlePt x‖ = 1 := char_norm _ _

theorem pt_deriv (x : ℝ) : HasDerivAt circlePt (2*π*Complex.I*circlePt x) x := by
  simpa only [circlePt,Int.cast_one,Complex.ofReal_one,mul_one,div_one] using hasDerivAt_fourier 1 1 x

theorem pt_cont : Continuous circlePt := continuous_iff_continuousAt.mpr fun x => (pt_deriv x).continuousAt

def velocity (a : ℂ) (x : ℝ) : ℂ :=
  2*π*Complex.I*circlePt x * (1-a*conj a) / (1-conj a*circlePt x)^2

theorem interior_den {a : ℂ} (ha : ‖a‖ < 1) (x : ℝ) : 1-conj a*circlePt x ≠ 0 :=
  denom_ne (conj a) (by rwa [Complex.norm_conj]) x

theorem velocity_deriv {a : ℂ} (ha : ‖a‖ < 1) (x : ℝ) :
    HasDerivAt (fun u => blaschke a (circlePt u)) (velocity a x) x := by
  have hd := pt_deriv x
  have hh := (hd.sub_const a).div ((hd.const_mul (conj a)).const_sub 1) (interior_den ha x)
  convert hh using 1
  unfold velocity
  ring

theorem velocity_cont {a : ℂ} (ha : ‖a‖ < 1) : Continuous (velocity a) := by
  exact ((continuous_const.mul pt_cont).mul continuous_const).div
    ((continuous_const.sub (continuous_const.mul pt_cont)).pow 2)
    (fun x => pow_ne_zero 2 (interior_den ha x))

theorem velocity_speed {a : ℂ} (ha : ‖a‖ < 1) (x : ℝ) :
    ‖velocity a x‖ = 2*π*poisson (conj a) x := by
  have hh : 0 ≤ 1-‖a‖^2 := by nlinarith [norm_nonneg a]
  have he : ‖1-a*conj a‖ = 1-‖a‖^2 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,← Complex.ofReal_one,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hh]
  rw [velocity,norm_div,norm_mul,he,norm_mul,pt_unit,mul_one,norm_mul,Complex.norm_I,mul_one,
    norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pi_pos,norm_pow,
    poisson,Complex.norm_conj,← mul_div_assoc]
  rfl

theorem velocity_mass {a : ℂ} (ha : ‖a‖ < 1) :
    (∫ x in (0:ℝ)..1, ‖velocity a x‖) = 2*π := by
  have hi := UnitAddCircle.intervalIntegral_preimage 0 (poisson (conj a))
  rw [zero_add,poisson_mean _ (by rwa [Complex.norm_conj])] at hi
  simp_rw [velocity_speed ha]
  rw [intervalIntegral.integral_const_mul,hi,mul_one]

def variation (n : ℕ) (p : ℕ → ℝ) (f : ℂ → ℂ) : ℝ :=
  ∑ k ∈ range n, ‖f (circlePt (p (k+1))) - f (circlePt (p k))‖

theorem interior_variation {a : ℂ} (ha : ‖a‖ < 1) (n : ℕ) (p : ℕ → ℝ)
    (h0 : p 0 = 0) (h1 : p n = 1) (hp : ∀ k < n, p k ≤ p (k+1)) :
    variation n p (blaschke a) ≤ 2*π := by
  have hc := velocity_cont ha
  calc
    _ ≤ ∑ k ∈ range n, ∫ x in p k..p (k+1), ‖velocity a x‖ := by
      refine sum_le_sum fun k hk => ?_
      have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := p k) (b := p (k+1))
        (fun x _ => velocity_deriv ha x) (hc.intervalIntegrable _ _)
      rw [← he]
      exact intervalIntegral.norm_integral_le_integral_norm (hp k (mem_range.mp hk))
    _ = _ := by
      rw [intervalIntegral.sum_integral_adjacent_intervals (fun _ _ => hc.norm.intervalIntegrable _ _),h0,h1,velocity_mass ha]

theorem exterior_rewrite {a z : ℂ} (ha : a ≠ 0) :
    blaschke a z = phase a * (blaschke (conj a)⁻¹ z)⁻¹ := by
  have hac : conj a ≠ 0 := by simpa using ha
  have h1 : 1-conj ((conj a)⁻¹)*z = -(z-a)/a := by
    rw [map_inv₀,starRingEnd_self_apply]; field_simp
  have h2 : z-(conj a)⁻¹ = -(1-conj a*z)/conj a := by field_simp; ring
  rw [blaschke,blaschke,phase,h1,h2,inv_div,div_div_div_comm,neg_div_neg_eq]
  rw [mul_div_cancel₀ _ (div_ne_zero ha hac)]

theorem exterior_variation {a : ℂ} (ha : 1 < ‖a‖) (n : ℕ) (p : ℕ → ℝ)
    (h0 : p 0 = 0) (h1 : p n = 1) (hp : ∀ k < n, p k ≤ p (k+1)) :
    variation n p (blaschke a) ≤ 2*π := by
  have hne : a ≠ 0 := norm_pos_iff.mp (by linarith)
  let b := (conj a)⁻¹
  have hb : ‖b‖ < 1 := by unfold b; rw [norm_inv,Complex.norm_conj]; exact inv_lt_one_of_one_lt₀ ha
  have he (x : ℝ) : blaschke a (circlePt x) = phase a * conj (blaschke b (circlePt x)) := by
    have hx : circlePt x ≠ b := fun h => by rw [← h,pt_unit] at hb; exact (lt_irrefl _ hb)
    have hu := unit_mul (blaschke_norm (pt_unit x) hx)
    rw [exterior_rewrite hne,inv_eq_of_mul_eq_one_right hu]
  refine le_trans (le_of_eq ?_) (interior_variation hb n p h0 h1 hp)
  unfold variation
  refine sum_congr rfl fun k _ => ?_
  rw [he,he,← mul_sub,← map_sub,norm_mul,phase_norm hne,Complex.norm_conj,one_mul]

theorem blaschke_variation (a : ℂ) (n : ℕ) (p : ℕ → ℝ)
    (h0 : p 0 = 0) (h1 : p n = 1) (hp : ∀ k < n, p k ≤ p (k+1))
    (hn : ∀ k ≤ n, circlePt (p k) ≠ a) : variation n p (blaschke a) ≤ 2*π := by
  rcases lt_trichotomy ‖a‖ 1 with ha | ha | ha
  · exact interior_variation ha n p h0 h1 hp
  · have he : variation n p (blaschke a) = 0 := by
      unfold variation
      refine sum_eq_zero fun k hk => ?_
      have h := mem_range.mp hk
      rw [boundary_root ha (hn _ h),boundary_root ha (hn _ h.le),sub_self,norm_zero]
    rw [he]; positivity
  · exact exterior_variation ha n p h0 h1 hp

theorem variation_mul (n : ℕ) (p : ℕ → ℝ) (f g : ℂ → ℂ)
    (hf : ∀ k ≤ n, ‖f (circlePt (p k))‖ = 1) (hg : ∀ k ≤ n, ‖g (circlePt (p k))‖ = 1) :
    variation n p (fun z => f z * g z) ≤ variation n p f + variation n p g := by
  unfold variation
  rw [← sum_add_distrib]
  refine sum_le_sum fun k hk => ?_
  have h := mem_range.mp hk
  let z := circlePt (p k)
  let w := circlePt (p (k+1))
  change ‖f w * g w - f z * g z‖ ≤ ‖f w - f z‖ + ‖g w - g z‖
  rw [show f w * g w - f z * g z = (f w - f z)*g w + f z*(g w - g z) by ring]
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_mul,norm_mul,show ‖g w‖ = 1 from hg _ h,show ‖f z‖ = 1 from hf _ h.le,mul_one,one_mul]

end PhaseRecovery.Orbit
#print axioms PhaseRecovery.Orbit.blaschke_variation