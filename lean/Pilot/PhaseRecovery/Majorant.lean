import Pilot.PhaseRecovery.FejerSpan
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Calculus.MeanValue

open MeasureTheory AddCircle Finset
open scoped ComplexConjugate
noncomputable section
namespace PhaseRecovery.Littlewood
open Torus

theorem exp_diff_bound (z : ℂ) (hz : 0 ≤ z.re) : ‖Complex.exp (-z) - 1‖ ≤ ‖z‖ := by
  let f : ℝ → ℂ := fun t => Complex.exp ((t:ℂ) * (-z))
  have hd (x : ℝ) : HasDerivAt f (Complex.exp ((x:ℂ)*(-z)) * (-z)) x := by
    simpa only [Complex.ofRealCLM_apply,Complex.ofReal_one,one_mul] using ((Complex.ofRealCLM.hasDerivAt (x := x)).mul_const (-z)).cexp
  have hb (x : ℝ) (hx : x ∈ Set.Ico (0:ℝ) 1) : ‖Complex.exp ((x:ℂ)*(-z)) * (-z)‖ ≤ ‖z‖ := by
    rw [norm_mul,norm_neg,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero,Complex.neg_re]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos hx.1 (neg_nonpos.mpr hz)))
  have he := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := f)
    (f' := fun x => Complex.exp ((x:ℂ)*(-z)) * (-z)) (fun x _ => (hd x).hasDerivWithinAt) hb
  simpa [f] using he

theorem re_lift (p : C(T,ℂ)) (hp : p ∈ Submodule.span ℂ (Set.range (@fourier (1:ℝ)))) :
    ∀ c : ℂ, ∃ H : T → ℂ, Lower H ∧ ∀ x, (H x).re = (c * p x).re := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨j,rfl⟩ := hp
    intro c
    by_cases hj : j ≤ 0
    · exact ⟨_,(Lower.const c).mul (Lower.char j hj), fun _ => rfl⟩
    · refine ⟨_,(Lower.const (conj c)).mul (Lower.char (-j) (by omega)), fun x => ?_⟩
      simp only [fourier_neg,← map_mul,Complex.conj_re]
  | zero => exact fun c => ⟨_,Lower.const 0,fun x => by simp⟩
  | add p q _ _ ihp ihq =>
    intro c
    obtain ⟨H,hH,he⟩ := ihp c
    obtain ⟨G,hG,hg⟩ := ihq c
    exact ⟨_,hH.add hG,fun x => by simp only [ContinuousMap.add_apply,mul_add,Complex.add_re,he,hg]⟩
  | smul a p _ ih =>
    intro c
    obtain ⟨H,hH,he⟩ := ih (c*a)
    exact ⟨_,hH,fun x => by rw [he,ContinuousMap.smul_apply,smul_eq_mul,mul_assoc]⟩

theorem normalize_im {H : T → ℂ} (hH : Lower H) :
    ∃ G : T → ℂ, Lower G ∧ (∀ t, (G t).re = (H t).re) ∧ (∫ t, G t).im = 0 := by
  let c := Complex.I * ((∫ t, H t).im : ℂ)
  refine ⟨_, hH.sub (Lower.const c), fun t => by simp [c], ?_⟩
  rw [integral_sub (int_cont hH.cont) (int_cont continuous_const)]
  have he : (∫ _t : T, c) = c := by rw [volume_haar,integral_const,measureReal_univ_eq_one,one_smul]
  rw [he]; simp [c]

theorem re_control {H : T → ℂ} (hH : Lower H) (hm : (∫ t, H t).im = 0) :
    l2 H ^ 2 ≤ 2 * ∫ x, (H x).re ^ 2 := by
  have he (x : T) : ‖H x‖^2 = 2*(H x).re^2 - ((H x)^2).re := by
    rw [sq (H x),Complex.mul_re]; nlinarith [Complex.sq_norm_sub_sq_re (H x)]
  have hr : Continuous (fun x => (H x).re) := Complex.continuous_re.comp hH.cont
  have hi : (∫ t, ((H t)^2).re) = (∫ t, (H t)^2).re :=
    Complex.reCLM.integral_comp_comm (int_cont (hH.cont.pow 2))
  have hc : Continuous (fun x => ((H x)^2).re) := Complex.continuous_re.comp (hH.cont.pow 2)
  rw [l2_sq]
  simp_rw [he]
  rw [integral_sub (int_cont (continuous_const.mul (hr.pow 2))) (int_cont hc),
    integral_const_mul,hi,hH.mean_square,sq (∫ t, H t),Complex.mul_re,hm]
  nlinarith [sq_nonneg (∫ t, H t).re]

theorem upper_poly {f : T → ℂ} (hf : Continuous f) {δ : ℝ} (hd : 0 < δ) :
    ∃ H : T → ℂ, Lower H ∧ (∫ t, H t).im = 0 ∧ ∀ x, ‖f x‖ ≤ (H x).re ∧ (H x).re ≤ ‖f x‖+2*δ := by
  let F : C(T,ℂ) := ⟨fun x => ((‖f x‖+δ : ℝ) : ℂ),Complex.continuous_ofReal.comp (hf.norm.add continuous_const)⟩
  obtain ⟨p,hp,hdist⟩ := PhaseRecovery.Fejer.span_approx F hd
  obtain ⟨q,hq,he⟩ := re_lift p hp 1
  obtain ⟨H,hH,hh,hi⟩ := normalize_im hq
  refine ⟨H,hH,hi,fun x => ?_⟩
  rw [hh,he,one_mul]
  have hn : ‖F x - p x‖ < δ := (ContinuousMap.norm_coe_le_norm (F-p) x).trans_lt (by rwa [← dist_eq_norm])
  have hr := abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt hn)
  rw [Complex.sub_re,show (F x).re = ‖f x‖ + δ from rfl] at hr
  constructor <;> linarith

theorem majorant {f : T → ℂ} (hf : Continuous f) (hfpos : 0 < l2 f) :
    ∃ H : T → ℂ, Lower H ∧ (∀ x, ‖f x‖ ≤ (H x).re) ∧ l2 H ≤ 2*l2 f := by
  let δ := l2 f/8
  obtain ⟨H,hH,hi,hp⟩ := upper_poly hf (show 0 < δ by unfold δ; positivity)
  refine ⟨H,hH,fun x => (hp x).1,?_⟩
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have hb (x : T) : (H x).re^2 ≤ (3/2:ℝ)*‖f x‖^2 + 12*δ^2 := by
    have h0 := (norm_nonneg (f x)).trans (hp x).1
    refine (pow_le_pow_left₀ h0 (hp x).2 2).trans ?_
    nlinarith [sq_nonneg (‖f x‖-4*δ)]
  have hr : Continuous (fun x => (H x).re) := Complex.continuous_re.comp hH.cont
  have hq : (∫ x, (H x).re^2) ≤ (3/2:ℝ)*(l2 f)^2 + 12*δ^2 := by
    have hh := integral_mono (int_cont (hr.pow 2)) (int_cont (((continuous_const (y := (3/2:ℝ))).mul
      (hf.norm.pow 2)).add (continuous_const (y := 12*δ^2)))) hb
    have hconst : (∫ _x : T, 12*δ^2) = 12*δ^2 := by
      rw [volume_haar,integral_const,measureReal_univ_eq_one,one_smul]
    rw [integral_add (int_cont (continuous_const.mul (hf.norm.pow 2))) (int_cont continuous_const),
      integral_const_mul,hconst,← l2_sq] at hh
    exact hh
  apply (sq_le_sq₀ (show 0 ≤ l2 H from Real.sqrt_nonneg _) (by positivity : 0 ≤ 2*l2 f)).mp
  have he := re_control hH hi
  unfold δ at hq
  nlinarith [sq_nonneg (l2 f)]

end PhaseRecovery.Littlewood
#print axioms PhaseRecovery.Littlewood.exp_diff_bound
#print axioms PhaseRecovery.Littlewood.majorant
