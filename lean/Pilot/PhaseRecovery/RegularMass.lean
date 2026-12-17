import Pilot.PhaseRecovery.DiskPair
import Pilot.PhaseRecovery.Mahler

open Filter MeasureTheory Finset AddCircle
open scoped Topology
noncomputable section
namespace PhaseRecovery.Laurent
open Torus Littlewood Outer

def regularLog (P : Poly) (δ : ℝ) (t : T) := Real.log (δ^2+‖wave P t‖^2)

def smoothMass (P : Poly) (δ : ℝ) := Real.exp (∫ t, regularLog P δ t)

theorem wave_cont (P : Poly) : Continuous (wave P) := continuous_poly _ _

theorem regularLog_cont (P : Poly) {δ : ℝ} (hδ : 0 < δ) :
    Continuous (regularLog P δ) := by
  unfold regularLog
  exact (continuous_const.add ((wave_cont P).norm.pow 2)).log (fun t => by positivity)

theorem wave_real (P : Poly) : wave P = poly P.support (fun j => (↑(P j:ℝ):ℂ)) := by
  simp only [wave,Complex.ofReal_intCast]

theorem trace_wave_cont (P : Poly) (δ : ℝ) : Continuous (traceFactor (wave P) δ) :=
  trace_cont (logProfile_summable _ _ _)

theorem trace_wave_mean (P : Poly) (δ : ℝ) : moment (traceFactor (wave P) δ) 0 = 1 ∧
    ∀ j < 0, moment (traceFactor (wave P) δ) j = 0 := by
  rw [wave_real]
  obtain ⟨d,hd,h0,hv⟩ := poly_expansion P.support (fun j => (P j:ℝ)) δ
  have he : traceFactor (poly P.support (fun j => (↑(P j:ℝ):ℂ))) δ =
      fun x => valSeries d (fourier (-1) x) := funext fun x => (hv _ (char_norm (-1) x).le).symm
  rw [he,series_moment hd]
  refine ⟨by simp [h0],fun j hj => ?_⟩
  rw [series_moment hd,if_pos hj]

theorem smoothMass_identity (P : Poly) {δ : ℝ} (hδ : 0 < δ) :
    smoothMass P δ = δ^2 * Real.exp (∫ t, logProfile (wave P) δ t) := by
  have he : regularLog P δ = fun t => Real.log (δ^2) + logProfile (wave P) δ t := by
    funext t
    rw [regularLog,logProfile,← Real.log_mul (by positivity) (by positivity),mul_add,mul_one,
      mul_div_cancel₀ _ (by positivity)]
  have ht : (∫ _t : T, Real.log (δ^2)) = Real.log (δ^2) := by
    rw [volume_haar,integral_const,measureReal_univ_eq_one,one_smul]
  rw [smoothMass,he,integral_add (integrable_const _) (int_cont (logProfile_cont (wave_cont P) δ)),
    ht,Real.exp_add,Real.exp_log (by positivity)]

theorem trace_wave_bound (P : Poly) {δ : ℝ} (hδ : 0 < δ) (t : T) :
    ‖traceFactor (wave P) δ t‖^2 * (δ^2 + ‖wave P t‖^2) = smoothMass P δ := by
  rw [smoothMass_identity P hδ,wave_real,trace_identity]
  have he (x : ℝ) : δ^2+x^2 = δ^2*(1+x^2/δ^2) := by
    rw [mul_add,mul_one,mul_div_cancel₀ _ (by positivity)]
  rw [he,mul_left_comm,div_mul_cancel₀ _ (by positivity)]

theorem wave_outer_energy (P Q : Poly) (he : ∀ t, ‖wave Q t‖ = ‖wave P t‖)
    {δ : ℝ} (hδ : 0 < δ) :
    l2 (fun t => traceFactor (wave P) δ t * wave Q t)^2 ≤ smoothMass P δ := by
  have hc := (trace_wave_cont P δ).mul (wave_cont Q)
  rw [l2_sq]
  have h (t : T) : ‖traceFactor (wave P) δ t * wave Q t‖^2 ≤ smoothMass P δ := by
    rw [norm_mul,mul_pow,he,← trace_wave_bound P hδ t]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (sq_nonneg _)
  have hb := integral_mono (int_cont (hc.norm.pow 2)) (int_cont continuous_const) h
  rwa [volume_haar,integral_const,measureReal_univ_eq_one,one_smul,← volume_haar] at hb

theorem leading_moment (P : Poly) {b : ℤ} (hb : b ∈ P.support) (ht : ∀ j ∈ P.support, j ≤ b)
    (δ : ℝ) : (moment (fun t => traceFactor (wave P) δ t * wave P t) (-b)).re = P b := by
  obtain ⟨h0,hv⟩ := trace_wave_mean P δ
  have hp := product_coeff (trace_wave_cont P δ) P.support (fun j => (P j:ℝ)) b
  simp only [Complex.ofReal_intCast] at hp
  change (moment (fun t => traceFactor (wave P) δ t * poly P.support (fun j => (P j:ℂ)) t) (-b)).re = _
  rw [hp,sum_eq_single_of_mem b hb]
  · rw [sub_self,h0,Complex.one_re,mul_one]
  · intro j hj hne
    rw [hv _ (sub_neg.mpr (lt_of_le_of_ne (ht j hj) hne)),Complex.zero_re,mul_zero]

theorem smoothMass_lower (P : Poly) {b : ℤ} (hb : b ∈ P.support) (ht : ∀ j ∈ P.support, j ≤ b)
    {δ : ℝ} (hδ : 0 < δ) : (P b:ℝ)^2 ≤ smoothMass P δ := by
  have hc := (trace_wave_cont P δ).mul (wave_cont P)
  have h := (mean_bound (-b)).trans (l1_le_l2 hc)
  change |(moment (fun t => traceFactor (wave P) δ t * wave P t) (-b)).re| ≤ _ at h
  rw [leading_moment P hb ht δ] at h
  have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hh
  exact hh.trans (wave_outer_energy P P (fun _ => rfl) hδ)

theorem int_abs_lower {z : ℤ} (h : z ≠ 0) : (1:ℤ) ≤ |z| := by
  have hz : 0 < |z| := abs_pos.mpr h
  omega

theorem regularLog_nonneg (P : Poly) (hn : P ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    0 ≤ ∫ t, regularLog P δ t := by
  have h : P.support.Nonempty := Finsupp.support_nonempty_iff.mpr hn
  let b := P.support.max' h
  have hb : b ∈ P.support := max'_mem _ _
  have hv := Finsupp.mem_support_iff.mp hb
  have hh : (1:ℝ) ≤ |(P b:ℝ)| := by exact_mod_cast int_abs_lower hv
  have he := pow_le_pow_left₀ (by norm_num) hh 2
  rw [sq_abs] at he
  replace he := he.trans (smoothMass_lower P hb (fun j hj => le_max' _ _ hj) hδ)
  rw [one_pow,smoothMass,Real.one_le_exp_iff] at he
  exact he

end PhaseRecovery.Laurent
#print axioms PhaseRecovery.Laurent.smoothMass_lower
#print axioms PhaseRecovery.Laurent.regularLog_nonneg
