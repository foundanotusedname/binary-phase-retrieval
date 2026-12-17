import Pilot.PhaseRecovery.WeakMahler

open Filter MeasureTheory AddCircle Finset Real
open scoped Topology
noncomputable section
namespace PhaseRecovery.Laurent
open Torus Littlewood Outer

/-- Coefficients, numbered from the leading exponent and adjusted to make the leading entry one. -/
def headCoeff (P : Poly) (δ : ℝ) (b : ℤ) (Q : Poly) (n : ℤ) : ℝ :=
  (P b:ℝ) * directional P δ Q (b-n)

def testWave (S : Finset ℤ) (a : ℤ → ℝ) := poly S (fun j => (a j:ℂ))

theorem testWave_energy (S : Finset ℤ) (a : ℤ → ℝ) :
    l2 (testWave S a)^2 = ∑ i ∈ S, (a i)^2 := by
  rw [testWave,l2_sq,parseval]
  simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem test_coeff {F : T → ℂ} (hc : Continuous F) (S : Finset ℤ) (a : ℤ → ℝ) (k : ℤ) :
    (moment (fun t => F t * testWave S a t) k).re = ∑ j ∈ S, a j * (moment F (j+k)).re := by
  simpa only [neg_neg,sub_neg_eq_add,testWave] using product_coeff hc S a (-k)

theorem square_test (P Q : Poly) (he : ∀ t, ‖wave Q t‖ = ‖wave P t‖)
    {b : ℤ} (hb : |P b| = 1) {δ : ℝ} (hδ : 0 < δ) (n : ℤ) (S : Finset ℤ) (a : ℤ → ℝ) :
    |∑ i ∈ S, a i * ∑ j ∈ S, a j * headCoeff P δ b Q (n+i+j)| ≤
      √(smoothMass P δ) * ∑ i ∈ S, (a i)^2 := by
  let F := fun t => traceFactor (wave P) δ t * wave Q t
  let V := testWave S a
  have hc : Continuous F := (trace_wave_cont P δ).mul (wave_cont Q)
  have hv : Continuous V := continuous_poly _ _
  have hpt (t : T) : ‖F t‖ ≤ √(smoothMass P δ) := by
    apply Real.le_sqrt_of_sq_le
    unfold F
    rw [norm_mul,mul_pow,he,← trace_wave_bound P hδ t]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (sq_nonneg _)
  have hi : l1 (fun t => F t * V t * V t) ≤ √(smoothMass P δ) * ∑ i ∈ S, (a i)^2 := by
    rw [l1,← testWave_energy,l2_sq,← integral_const_mul]
    refine integral_mono (int_cont (((hc.mul hv).mul hv).norm))
      (int_cont (continuous_const.mul (hv.norm.pow 2))) ?_
    intro t
    change ‖F t * V t * V t‖ ≤ √(smoothMass P δ) * ‖V t‖^2
    rw [norm_mul,norm_mul,mul_assoc,← sq]
    exact mul_le_mul_of_nonneg_right (hpt _) (sq_nonneg _)
  have h := (mean_bound (D := fun t => F t*V t*V t) (n-b)).trans hi
  have heq : (∑ i ∈ S, a i * ∑ j ∈ S, a j * headCoeff P δ b Q (n+i+j)) =
      (P b:ℝ) * (moment (fun t => F t*V t*V t) (n-b)).re := by
    rw [test_coeff (hc.mul hv) S a,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [test_coeff hc S a,mul_sum,mul_sum,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [headCoeff,directional,show -(b-(n+i+j)) = j+(i+(n-b)) by omega]
    unfold F
    ring
  rw [heq,abs_mul,show |(P b:ℝ)| = 1 by exact_mod_cast hb,one_mul]
  exact h

theorem head_top (P Q : Poly) (δ : ℝ) {b : ℤ} (hb : |P b| = 1) (he : Q b = P b)
    (hu : ∀ j ∈ Q.support, j ≤ b) : headCoeff P δ b Q 0 = 1 := by
  have hm : b ∈ Q.support := Finsupp.mem_support_iff.mpr (by rw [he]; intro h; simp [h] at hb)
  rw [headCoeff,sub_zero,directional_top P δ Q hm hu,he,← sq,← sq_abs,
    show |(P b:ℝ)| = 1 by exact_mod_cast hb,one_pow]

theorem head_neg (P Q : Poly) (δ : ℝ) {b : ℤ} (hu : ∀ j ∈ Q.support, j ≤ b)
    {n : ℤ} (hn : n < 0) : headCoeff P δ b Q n = 0 := by
  rw [headCoeff,directional_vanish _ _ _ hu (by omega : b < b-n),mul_zero]

def test2 (k : ℤ) (x : ℝ) (i : ℤ) := if i=0 then 1 else if i = -k then x else (0:ℝ)

theorem first_test (P Q : Poly) (he : ∀ t, ‖wave Q t‖ = ‖wave P t‖)
    {b : ℤ} (hb : |P b| = 1) (hq : Q b = P b) (hu : ∀ i ∈ Q.support, i ≤ b)
    {δ : ℝ} (hδ : 0 < δ) {k : ℤ} (hk : 0 < k) (x : ℝ) :
    |headCoeff P δ b Q k + 2*x| ≤ √(smoothMass P δ)*(1+x^2) := by
  have h := square_test P Q he hb hδ k {0,-k} (test2 k x)
  simp only [sum_pair (by omega : (0:ℤ) ≠ -k),test2,if_pos rfl,if_true,if_neg (by omega : -k ≠ 0),
    add_zero,add_neg_cancel,zero_add,head_top P Q δ hb hq hu,head_neg P Q δ hu (by omega : -k < 0),
    mul_zero,add_zero,one_mul,mul_one,one_pow] at h
  convert h using 1 <;> ring_nf

def test3 (k : ℤ) (x y : ℝ) (i : ℤ) := if i=0 then 1 else if i = -k then x else y

theorem second_test (P Q : Poly) (he : ∀ t, ‖wave Q t‖ = ‖wave P t‖)
    {b : ℤ} (hb : |P b| = 1) (hq : Q b = P b) (hu : ∀ i ∈ Q.support, i ≤ b)
    {δ : ℝ} (hδ : 0 < δ) {k : ℤ} (hk : 0 < k) (x y : ℝ) :
    |headCoeff P δ b Q (2*k) + 2*x*headCoeff P δ b Q k + x^2 + 2*y| ≤
      √(smoothMass P δ)*(1+x^2+y^2) := by
  have h := square_test P Q he hb hδ (2*k) {0,-k,-(2*k)} (test3 k x y)
  have h0 : (0:ℤ) ∉ ({-k,-(2*k)} : Finset ℤ) := by simp only [mem_insert,mem_singleton]; omega
  simp only [sum_insert h0,sum_pair (by omega : -k ≠ -(2*k)),test3,if_pos rfl,if_true,
    if_neg (by omega : -k ≠ 0),if_neg (by omega : -(2*k) ≠ 0),if_neg (by omega : -(2*k) ≠ -k),
    add_zero,show 2*k + -k = k by omega,add_neg_cancel,zero_add,
    show k + -(2*k) = -k by omega,head_top P Q δ hb hq hu,
    head_neg P Q δ hu (by omega : -k < 0),head_neg P Q δ hu (by omega : -(2*k) < 0)] at h
  convert h using 1 <;> ring_nf

end PhaseRecovery.Laurent
#print axioms PhaseRecovery.Laurent.square_test
#print axioms PhaseRecovery.Laurent.second_test
