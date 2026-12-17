import Pilot.PhaseRecovery.Window
import Mathlib.Analysis.Asymptotics.Defs

open Real Filter Asymptotics
noncomputable section
namespace PhaseRecovery.Box

def loss : ℝ := log 56 + log (3*262144)

theorem loss_pos : 0 < loss :=
  add_pos (log_pos (by norm_num)) (log_pos (by norm_num))

theorem log_rank {n r : ℕ} (hn : 9 ≤ n) (hr : 0 < r)
    (hb : n^3 ≤ 56*(r*262144)^r) :
    3*log (n:ℝ) ≤ (r:ℝ)*(log (log n) + loss) := by
  have hn' : (9:ℝ) ≤ n := by exact_mod_cast hn
  have hr0 : (0:ℝ) < r := by exact_mod_cast hr
  have hr1 : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hnine : 1 ≤ log 9 := by
    rw [show (9:ℝ) = 3^2 by norm_num,Real.log_pow]
    push_cast
    linarith [(Lattice.log_aux (n := 3) le_rfl).1]
  have hl : 1 ≤ log n := hnine.trans (Real.log_le_log (by norm_num) hn')
  have hpos : 0 < log n := by linarith
  by_cases hbig : 3*log n ≤ (r:ℝ)
  · have h56 : 1 ≤ log 56 := hnine.trans (Real.log_le_log (by norm_num) (by norm_num))
    have h1 : 1 ≤ log (log n) + loss := by
      unfold loss
      linarith [log_nonneg hl,log_nonneg (show (1:ℝ) ≤ 3*262144 by norm_num)]
    exact hbig.trans (le_mul_of_one_le_right hr0.le h1)
  have hb' : (n:ℝ)^3 ≤ 56*((r:ℝ)*262144)^r := by exact_mod_cast hb
  have hn0 : (0:ℝ) < n := by linarith
  have hh := log_le_log (by positivity) hb'
  rw [log_pow,log_mul (by norm_num) (by positivity),log_pow] at hh
  push_cast at hh
  have hupper := log_le_log (show 0 < (r:ℝ)*262144 by positivity)
    (show (r:ℝ)*262144 ≤ log n * (3*262144) by linarith)
  rw [log_mul hpos.ne' (by norm_num)] at hupper
  unfold loss
  linarith only [hh,mul_le_mul_of_nonneg_left hupper hr0.le,
    mul_le_mul_of_nonneg_right hr1 (log_nonneg (by norm_num : (1:ℝ) ≤ 56))]

theorem rank_epsilon {n r : ℕ} (hn : 9 ≤ n) (hr : 0 < r)
    (hb : n^3 ≤ 56*(r*262144)^r) {δ : ℝ} (hδ : 0 < δ)
    (ht : 3*loss/δ < log (log n)) :
    (3-δ)*log n / log (log n) ≤ (r:ℝ) := by
  have hp := loss_pos
  have hn1 : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
  have hl := log_pos hn1
  have hll := lt_trans (by positivity : 0 < 3*loss/δ) ht
  have hc : (3-δ)*(log (log n)+loss) ≤ 3*log (log n) := by
    linarith [(div_lt_iff₀ hδ).mp ht, mul_pos hδ hp]
  apply (div_le_iff₀ hll).mpr
  apply le_of_mul_le_mul_right _ (add_pos hll hp)
  linarith only [mul_le_mul_of_nonneg_right hc hl.le,
    mul_le_mul_of_nonneg_right (log_rank hn hr hb) hll.le]

end PhaseRecovery.Box
#print axioms PhaseRecovery.Box.rank_epsilon
