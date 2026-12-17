import Pilot.PhaseRecovery.Littlewood
import Pilot.PhaseRecovery.CyclicExponent

noncomputable section
namespace PhaseRecovery.Lattice
open Real

theorem log_aux {n : ℝ} (hn : 3 ≤ n) :
    1/2 ≤ log n ∧ log n ≤ n ∧ log n ≤ 2*√n := by
  have hp : 0 < n := by linarith
  have h := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at h
  have hi : n⁻¹ ≤ 1/2 := by rw [← one_div,div_le_div_iff₀ hp (by norm_num)]; linarith
  have hs := log_le_sub_one_of_pos (sqrt_pos_of_pos hp)
  rw [log_sqrt hp.le] at hs
  exact ⟨by linarith,by linarith [log_le_sub_one_of_pos hp],by linarith⟩

theorem align_real {n t e a : ℝ} (hn : 3 ≤ n) (ht : 0 ≤ t) (he : 0 ≤ e) (ha : 0 ≤ a)
    (hne : n*e ≤ a) (hsmall : 10000*a ≤ n^3)
    (hal : t*(n*(n-1)*(n-2)-a) ≤ (n-2)*(2*a+e)) :
    n^2 * (2*t) ≤ 16*a := by
  have hp : 0 < n-2 := by linarith
  have h1 : 2*n^2 ≤ 3*(n*(n-1)) := by nlinarith
  have h2 : n ≤ 3*(n-2) := by linarith
  have h3 : n^3 ≤ 3*n^2*(n-2) := by nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg n)]
  have h4 : n^2*(n-2) ≤ 2*(n*(n-1)*(n-2)-a) := by
    linarith [mul_le_mul_of_nonneg_right h1 hp.le]
  have h5 : e ≤ a := by nlinarith
  apply le_of_mul_le_mul_right _ hp
  linarith only [hal,mul_le_mul_of_nonneg_left h4 ht,mul_le_mul_of_nonneg_left h5 hp.le,
    mul_nonneg ha hp.le]

theorem small_cube {n a : ℝ} (hn : 3 ≤ n) (ha : 0 ≤ a)
    (hs : 100000000*a^2 ≤ n^5*log n) : 10000*a ≤ n^3 := by
  have hn0 : 0 ≤ n := by linarith
  have he := mul_le_mul_of_nonneg_left (log_aux hn).2.1 (pow_nonneg hn0 5)
  apply (sq_le_sq₀ (by positivity : 0 ≤ 10000*a) (by positivity : 0 ≤ n^3)).mp
  linarith only [hs,he]

theorem window_real {n m e a : ℝ} (hn : 3 ≤ n) (hm : 0 ≤ m) (_he : 0 ≤ e) (ha : 0 ≤ a)
    (hne : n*e ≤ a) (hs : 100000000*a^2 ≤ n^5*log n)
    (hup : n^2*m ≤ 16*a) (hlo : (n-2*m)^2 ≤ 2*m*e) :
    m ≤ n/16 ∧ n ≤ m^4 := by
  have hn0 : 0 < n := by linarith
  have hc := small_cube hn ha hs
  have h16 : m ≤ n/16 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hn0)
    linarith only [hc,hup,ha]
  refine ⟨h16,?_⟩
  have hlow : n^2 ≤ 8*m*e := by
    nlinarith [sq_nonneg (n/2 - 2*m),mul_nonneg hn0.le (show 0 ≤ n/2-2*m by linarith)]
  have h3 : n^3 ≤ 8*m*a := by
    linarith only [mul_le_mul_of_nonneg_left hlow hn0.le,mul_le_mul_of_nonneg_left hne hm]
  have h4 : n ≤ m^2 * log n / 2 := by
    apply le_of_mul_le_mul_left _ (pow_pos hn0 5)
    linarith only [pow_le_pow_left₀ (by positivity) h3 2,mul_le_mul_of_nonneg_left hs (sq_nonneg m),
      mul_nonneg (sq_nonneg m) (sq_nonneg a)]
  have h5 : √n ≤ m^2 := by
    apply le_of_mul_le_mul_right _ (sqrt_pos_of_pos hn0)
    rw [← sq,Real.sq_sqrt hn0.le]
    linarith only [h4,mul_le_mul_of_nonneg_left (log_aux hn).2.2 (sq_nonneg m)]
  have hx := pow_le_pow_left₀ (sqrt_nonneg _) h5 2
  rw [Real.sq_sqrt hn0.le] at hx
  linarith only [hx]

end PhaseRecovery.Lattice
#print axioms PhaseRecovery.Lattice.window_real
