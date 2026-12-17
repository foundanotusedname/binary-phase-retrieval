import Pilot.PhaseRecovery.Fejer

open MeasureTheory AddCircle Finset
open scoped ComplexConjugate
noncomputable section
namespace PhaseRecovery.Fejer
open Torus Clip Littlewood

theorem kernel_sum (n : ℕ) (x : T) :
    (kernel n x : ℂ) = ∑ i ∈ band n, ∑ j ∈ band n, fourier (i-j) x / n := by
  rw [kernel,Complex.ofReal_div,Complex.ofReal_natCast,← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
  unfold chars
  rw [map_sum,sum_mul,Finset.sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum,Finset.sum_div]
  exact sum_congr rfl fun j _ => by rw [sub_eq_add_neg,fourier_add,fourier_neg]

def approx (n : ℕ) (f : T → ℂ) : C(T,ℂ) :=
  ∑ i ∈ band n, ∑ j ∈ band n, (moment (fun t => f (-t)) (i-j) / (n:ℂ)) • fourier (i-j)

theorem approx_mem (n : ℕ) (f : T → ℂ) : approx n f ∈ Submodule.span ℂ (Set.range (@fourier (1:ℝ))) := by
  apply Submodule.sum_mem
  intro i _
  apply Submodule.sum_mem
  intro j _
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i-j,rfl⟩)

theorem smooth_eq {f : T → ℂ} (hf : Continuous f) (n : ℕ) (x : T) : smooth n f x = approx n f x := by
  let q := fun (i j : ℤ) (y : T) => (f (-y) * fourier (i-j) y) * fourier (i-j) x / (n:ℂ)
  have hq (i j : ℤ) : Continuous (q i j) :=
    ((((hf.comp continuous_neg).mul (fourier (i-j)).continuous).mul continuous_const).div_const _)
  have hswap : smooth n f x = ∫ y, (kernel n (x- -y) : ℂ) * f (-y) := by
    rw [smooth,← integral_sub_right_eq_self (fun y => (kernel n y : ℂ)*f (x-y)) (-x)]
    simp only [sub_neg_eq_add,show ∀ y : T, x-(y+x) = -y by intro y; abel, add_comm x]
  have he (y : T) : (kernel n (x- -y) : ℂ) * f (-y) = ∑ i ∈ band n, ∑ j ∈ band n, q i j y := by
    have ht (j : ℤ) : fourier (-j) (-y) = fourier j y := by simp only [fourier_apply,neg_smul,smul_neg,neg_neg]
    simp only [kernel_sum,sum_mul,char_sub,ht]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    unfold q; ring
  rw [hswap]
  simp_rw [he]
  rw [integral_finset_sum _ (fun i _ => int_cont (continuous_finset_sum _ fun j _ => hq i j))]
  simp only [approx,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finset_sum _ (fun j _ => int_cont (hq i j))]
  refine sum_congr rfl fun j _ => ?_
  unfold q moment
  rw [integral_div,integral_mul_const]; ring

theorem span_approx (F : C(T,ℂ)) {ε : ℝ} (he : 0 < ε) :
    ∃ p ∈ Submodule.span ℂ (Set.range (@fourier (1:ℝ))), dist F p < ε := by
  obtain ⟨n,hn⟩ := uniform F.continuous (show 0 < ε/2 by positivity)
  refine ⟨approx n F,approx_mem _ _,?_⟩
  rw [dist_comm,dist_eq_norm]
  refine lt_of_le_of_lt ?_ (show ε/2 < ε by linarith)
  apply (ContinuousMap.norm_le _ (by positivity : 0 ≤ ε/2)).mpr
  intro x
  rw [ContinuousMap.sub_apply,← smooth_eq F.continuous]
  exact (hn n le_rfl x).le

end PhaseRecovery.Fejer
#print axioms PhaseRecovery.Fejer.span_approx
