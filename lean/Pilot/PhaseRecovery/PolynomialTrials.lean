import Pilot.PhaseRecovery.LogBudget
import Pilot.PhaseRecovery.Dedup

open Filter Real Finset
namespace PhaseRecovery.LinearPool
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem choices_polynomial (a : ℝ) (ha : 0 < a) :
    ∃ d : ℕ, ∀ᶠ n : ℕ in atTop, ∀ X : Finset G, X.card = n →
      (M X:ℝ) ≤ a*(n:ℝ)^(5/2:ℝ)*√(log n) → 2^freeBudget X ≤ n^d := by
  obtain ⟨d,hd⟩ := exists_nat_gt (201600 * (max 1 a)^2 * log 2)
  refine ⟨d,?_⟩
  filter_upwards [eventual_logarithmic (G := G) a ha,eventually_ge_atTop 2] with n h hn X hx hm
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have h0 : (0:ℝ) < n := by linarith
  have hlog : log ((2:ℝ)^freeBudget X) ≤ log ((n:ℝ)^d) := by
    rw [log_pow,log_pow]
    calc
      _ ≤ 201600 * (max 1 a)^2 * log n * log 2 :=
        mul_le_mul_of_nonneg_right (h X hx hm) (log_nonneg (by norm_num))
      _ = 201600 * (max 1 a)^2 * log 2 * log n := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hd.le (log_nonneg h1)
  have hh := (log_le_log_iff (by positivity : (0:ℝ) < 2^freeBudget X) (by positivity : (0:ℝ) < (n:ℝ)^d)).mp hlog
  exact_mod_cast hh

theorem trial_polynomial (a : ℝ) (ha : 0 < a) :
    ∃ d : ℕ, ∀ᶠ n : ℕ in atTop, ∀ X : Finset G, X.card = n →
      (M X:ℝ) ≤ a*(n:ℝ)^(5/2:ℝ)*√(log n) →
      (trialSets (supp X) (C X) (poolSlack X) (freeBudget X)).card ≤ n^d := by
  obtain ⟨d,hd⟩ := choices_polynomial (G := G) a ha
  refine ⟨(4+d)+1,?_⟩
  filter_upwards [hd,eventually_ge_atTop 2] with n h hn X hx hm
  have hs : (supp X).card ≤ n^2 := (table_size X).trans_eq (by rw [hx])
  have hpow := h X hx hm
  calc
    _ ≤ _ := trialSets_card _ _ _ _
    _ ≤ n^2 + (n^2)^2*n^d := by gcongr
    _ ≤ n^(4+d) + n^(4+d) := by
      rw [← pow_mul,← pow_add]
      exact Nat.add_le_add (Nat.pow_le_pow_right (by omega) (by omega)) le_rfl
    _ = n^(4+d)*2 := by ring
    _ ≤ _ := by rw [pow_succ n (4+d)]; exact Nat.mul_le_mul_left _ hn

end PhaseRecovery.LinearPool
#print axioms PhaseRecovery.LinearPool.trial_polynomial
