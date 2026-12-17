import Pilot.PhaseRecovery.Budget

open Filter Real
namespace PhaseRecovery.LinearPool
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Explicit logarithmic bound once the seventh power of log is dominated by n. -/
theorem logarithmic (X : Finset G) (a : ℝ) (ha : 1 ≤ a) (hn : 3 ≤ X.card)
    (hl : 1 ≤ log X.card) (ht : (1000*a)^14 * (log X.card)^7 < X.card)
    (hm : (M X:ℝ) ≤ a*(X.card:ℝ)^(5/2:ℝ)*√(log X.card)) :
    (freeBudget X:ℝ) ≤ 201600*a^2*log X.card := by
  let z := a*√(X.card:ℝ)*√(log X.card)
  have ha0 : 0 < a := by linarith
  have hn0 : (0:ℝ) < X.card := by exact_mod_cast (show 0 < X.card by omega)
  have hl0 : 0 ≤ log X.card := by linarith
  have hz : 0 ≤ z := by unfold z; positivity
  have hz2 : z^2 = a^2*X.card*log X.card := by
    unfold z
    rw [mul_pow,mul_pow,sq_sqrt hl0,sq_sqrt hn0.le]
  have hz3 : (X.card:ℝ) ≤ z^2 := by
    rw [hz2]
    exact (le_mul_of_one_le_left hn0.le (show 1 ≤ a^2 by nlinarith)).trans
      (le_mul_of_one_le_right (by positivity) hl)
  have ht' : (1000*z)^7 < (X.card:ℝ)^4 := by
    apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
    calc
      _ = ((1000*a)^14 * (log X.card)^7) * (X.card:ℝ)^7 := by
        rw [← pow_mul,show 7*2 = 2*7 by decide,pow_mul,mul_pow,hz2]
        ring
      _ < (X.card:ℝ)*(X.card:ℝ)^7 := mul_lt_mul_of_pos_right ht (by positivity)
      _ = _ := by ring
  have hsmall : 1000*z ≤ (X.card:ℝ) := by
    have h1 : (1:ℝ) ≤ X.card := by exact_mod_cast (show 1 ≤ X.card by omega)
    by_contra! h
    exact (lt_irrefl _) (ht'.trans_le ((pow_le_pow_right₀ h1 (by decide : 4 ≤ 7)).trans
      (pow_le_pow_left₀ hn0.le h.le 7)))
  have hm' : (M X:ℝ) ≤ (X.card:ℝ)^2*z := by
    refine hm.trans_eq ?_
    have hr : (X.card:ℝ)^(5/2:ℝ) = (X.card:ℝ)^2*√(X.card:ℝ) := by
      apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
      rw [five_halves_sq,mul_pow,sq_sqrt hn0.le]
      ring
    unfold z
    rw [hr]
    ring
  obtain ⟨he,_,hw⟩ := pool_scale X hn hz hsmall hm'
  apply le_of_mul_le_mul_right _ hn0
  exact (budget_scale hn hz hz3 ht' he hw).trans_eq (by rw [hz2]; ring)

theorem eventual_logarithmic (a : ℝ) (_ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, ∀ X : Finset G, X.card = n →
      (M X:ℝ) ≤ a*(n:ℝ)^(5/2:ℝ)*√(log n) →
      (freeBudget X:ℝ) ≤ 201600*(max 1 a)^2*log n := by
  let c := (1000 * max 1 a)^14
  have hc : 0 < c := by unfold c; positivity
  have hlim := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 7 one_ne_zero).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 3,hlim.eventually (gt_mem_nhds (one_div_pos.mpr hc)),
    hlog.eventually (eventually_ge_atTop 1)] with n hn ht hl X hx hm
  subst n
  have hn0 : (0:ℝ) < X.card := by exact_mod_cast (show 0 < X.card by omega)
  apply logarithmic X _ (le_max_left _ _) hn hl
  · simp only [Function.comp_apply,one_mul,add_zero] at ht
    have h := (div_lt_div_iff₀ hn0 hc).mp ht
    unfold c at h
    linarith only [h]
  · exact hm.trans (by gcongr; exact le_max_right _ _)

end PhaseRecovery.LinearPool
#print axioms PhaseRecovery.LinearPool.eventual_logarithmic

