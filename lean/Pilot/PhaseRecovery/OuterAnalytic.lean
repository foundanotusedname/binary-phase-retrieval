import Pilot.PhaseRecovery.PeriodicDecay
import Mathlib.Analysis.Complex.LocallyUniformLimit

open AddCircle MeasureTheory Filter
open scoped ComplexConjugate
noncomputable section
namespace PhaseRecovery.Outer
open Torus Littlewood

def halfSeries (f : T → ℂ) (z : ℂ) :=
  ∑' n : ℕ, fourierCoeff f (↑n+1) * z^(n+1)

def diskFactor (f : T → ℂ) (z : ℂ) := Complex.exp (-halfSeries f z)

theorem pos_summable {f : T → ℂ} (hs : Summable (fourierCoeff f)) :
    Summable (fun n : ℕ => ‖fourierCoeff f (↑n+1)‖) :=
  hs.norm.comp_injective (show Function.Injective (fun n : ℕ => (n:ℤ)+1) from by
    intro a b h
    dsimp only at h
    omega)

theorem half_bound (f : T → ℂ) (n : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖fourierCoeff f (↑n+1) * z^(n+1)‖ ≤ ‖fourierCoeff f (↑n+1)‖ := by
  rw [norm_mul,norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)

theorem half_differentiable {f : T → ℂ} (hs : Summable (fourierCoeff f)) :
    DifferentiableOn ℂ (halfSeries f) (Metric.ball 0 1) := by
  refine Complex.differentiableOn_tsum_of_summable_norm
    (F := fun (n : ℕ) (z : ℂ) => fourierCoeff f (↑n+1) * z^(n+1))
    (pos_summable hs) (fun n => ((differentiable_const _).mul (differentiable_id.pow _)).differentiableOn)
    Metric.isOpen_ball ?_
  intro n z hz
  exact half_bound f n (by simpa [Metric.mem_ball] using (Metric.mem_ball.mp hz).le)

theorem disk_analytic {f : T → ℂ} (hs : Summable (fourierCoeff f)) :
    AnalyticOnNhd ℂ (diskFactor f) (Metric.ball 0 1) := by
  intro z hz
  exact (((half_differentiable hs).analyticOnNhd Metric.isOpen_ball z hz).neg).cexp'

theorem disk_zero (f : T → ℂ) : diskFactor f 0 = 1 := by
  simp [diskFactor,halfSeries]

theorem disk_ne (f : T → ℂ) (z : ℂ) : diskFactor f z ≠ 0 := Complex.exp_ne_zero _

theorem fourier_conjugate (l : T → ℝ) (j : ℤ) :
    fourierCoeff (fun t => (l t:ℂ)) (-j) = conj (fourierCoeff (fun t => (l t:ℂ)) j) := by
  rw [fourierCoeff,fourierCoeff,← integral_conj]
  simp only [smul_eq_mul,map_mul,Complex.conj_ofReal,← fourier_neg]

theorem half_identity (l : T → ℝ) (hs : Summable (fourierCoeff (fun t => (l t:ℂ)))) (t : T) :
    (∑' j : ℤ, fourierCoeff (fun x => (l x:ℂ)) j * fourier j t) =
      (↑(∫ x, l x) : ℂ) + halfSeries (fun x => (l x:ℂ)) (fourier 1 t) +
        conj (halfSeries (fun x => (l x:ℂ)) (fourier 1 t)) := by
  let f := fun x => (l x : ℂ)
  let v := fun j : ℤ => fourierCoeff f j * fourier j t
  have hv : Summable v := by
    exact Summable.of_norm_bounded _ hs.norm (fun j => by simp only [v,f,norm_mul,char_norm,mul_one,le_refl])
  have hp : Summable (fun n : ℕ => v n) := hv.comp_injective Nat.cast_injective
  have hn : Summable (fun n : ℕ => v (-(↑n+1))) := hv.comp_injective
    (show Function.Injective (fun n : ℕ => -((n:ℤ)+1)) by intro a b h; dsimp only at h; omega)
  have he : v 0 = (↑(∫ x, l x) : ℂ) := by
    simp only [v,f,fourierCoeff,neg_zero,fourier_zero,one_smul,mul_one,integral_complex_ofReal,volume_haar]
  have hpos : (∑' n : ℕ, v (↑n+1)) = halfSeries f (fourier 1 t) := by
    refine tsum_congr fun n => ?_
    simp only [v,fourier_add,Fejer.one_pow,pow_succ]
  have hneg (n : ℕ) : v (-(↑n+1)) = conj (v (↑n+1)) := by
    simp only [v,f,fourier_conjugate,fourier_neg,map_mul]
  change (∑' j : ℤ, v j) = _
  rw [tsum_of_nat_of_neg_add_one hp hn,hp.tsum_eq_zero_add]
  simp only [Nat.cast_zero,Nat.cast_succ,he,hneg,← Complex.conj_tsum,hpos]
  rfl

theorem half_real (l : T → ℝ) (hc : Continuous l)
    (hs : Summable (fourierCoeff (fun t => (l t:ℂ)))) (t : T) :
    2 * (halfSeries (fun x => (l x:ℂ)) (fourier 1 t)).re = l t - ∫ x, l x := by
  let f : C(T,ℂ) := ⟨fun x => (l x:ℂ),Complex.continuous_ofReal.comp hc⟩
  have he := (has_pointwise_sum_fourier_series_of_summable (f := f) hs t).tsum_eq
  change (∑' j : ℤ, fourierCoeff (fun x => (l x:ℂ)) j * fourier j t) = (l t:ℂ) at he
  rw [half_identity l hs t] at he
  have hh := congrArg Complex.re he
  simp only [Complex.add_re,Complex.ofReal_re,Complex.conj_re] at hh
  linarith

theorem exact_boundary (S : Finset ℤ) (a : ℤ → ℂ) (τ : ℝ) (t : T) :
    ‖diskFactor (fun x => (logProfile (poly S a) τ x:ℂ)) (fourier 1 t)‖^2 =
      Real.exp (∫ x, logProfile (poly S a) τ x) / (1 + ‖poly S a t‖^2/τ^2) := by
  have h := half_real _ (logProfile_cont (continuous_poly S a) τ) (logProfile_summable S a τ) t
  rw [diskFactor,Complex.norm_exp,Complex.neg_re,sq,← Real.exp_add,
    (show ∀ x : ℝ, -x + -x = -(2*x) by intro x; ring),h,neg_sub,Real.exp_sub]
  unfold logProfile
  rw [Real.exp_log (by positivity)]

end PhaseRecovery.Outer
#print axioms PhaseRecovery.Outer.disk_analytic
#print axioms PhaseRecovery.Outer.exact_boundary
