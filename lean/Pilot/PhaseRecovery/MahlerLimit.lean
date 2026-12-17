import Pilot.PhaseRecovery.RegularMass

open Filter MeasureTheory Finset AddCircle
open scoped Topology ENNReal
noncomputable section
namespace PhaseRecovery.Laurent
open Torus Littlewood Outer

/-- Monotone limit with a uniform lower bound on the integrals. -/
theorem decreasing_integrable (g : ℕ → T → ℝ) (G : T → ℝ)
    (hg : ∀ n, Continuous (g n)) (hG : AEStronglyMeasurable G volume)
    (hm : ∀ t, Antitone fun n => g n t) (hb : ∀ n, 0 ≤ ∫ t, g n t)
    (ht : ∀ᵐ t ∂volume, Tendsto (fun n => g n t) atTop (𝓝 (G t))) : Integrable G := by
  let F := fun n t => g 0 t - g n t
  let H := fun t => g 0 t - G t
  have hc (n : ℕ) : Continuous (F n) := (hg 0).sub (hg n)
  have hp (n : ℕ) : 0 ≤ᵐ[volume] F n := Eventually.of_forall fun t => sub_nonneg.mpr (hm t (Nat.zero_le n))
  have hh : 0 ≤ᵐ[volume] H := by
    filter_upwards [ht] with t ht'
    exact sub_nonneg.mpr (le_of_tendsto ht' (Eventually.of_forall fun n => hm t (Nat.zero_le n)))
  have hn := lintegral_tendsto_of_tendsto_of_monotone (μ := (volume : Measure T))
    (f := fun n t => ENNReal.ofReal (F n t)) (F := fun t => ENNReal.ofReal (H t))
    (fun n => (ENNReal.continuous_ofReal.comp (hc n)).aemeasurable)
    (Eventually.of_forall fun t i j hij => ENNReal.ofReal_le_ofReal (sub_le_sub_left (hm t hij) _))
    (ht.mono fun t h => (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_const_nhds.sub h))
  have he : (∫⁻ t, ENNReal.ofReal (H t)) ≤ ENNReal.ofReal (∫ t, g 0 t) := by
    refine le_of_tendsto hn (Eventually.of_forall fun n => ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal (int_cont (hc n)) (hp n)]
    apply ENNReal.ofReal_le_ofReal
    rw [show (∫ t, F n t) = (∫ t, g 0 t) - ∫ t, g n t from
      integral_sub (int_cont (hg 0)) (int_cont (hg n))]
    exact sub_le_self _ (hb n)
  have hH : Integrable H := ⟨(hg 0).aestronglyMeasurable.sub hG,
    (hasFiniteIntegral_iff_ofReal hh).mpr (he.trans_lt ENNReal.ofReal_lt_top)⟩
  have hsub : G = fun t => g 0 t - H t := by funext t; simp only [H,sub_sub_cancel]
  rw [hsub]
  exact (int_cont (hg 0)).sub hH

def noise (n : ℕ) := (1:ℝ)/((n:ℝ)+1)

theorem noise_pos (n : ℕ) : 0 < noise n := by unfold noise; positivity

theorem regular_anti (P : Poly) (t : T) : Antitone fun n => regularLog P (noise n) t := by
  intro i j hij
  have hh : noise j ≤ noise i := by
    unfold noise
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
  exact Real.log_le_log (by have := noise_pos i; have := noise_pos j; positivity)
    (add_le_add (pow_le_pow_left₀ (noise_pos j).le hh 2) le_rfl)

theorem regular_limit (P : Poly) (hn : P ≠ 0) :
    ∀ᵐ t ∂volume, Tendsto (fun n => regularLog P (noise n) t) atTop (𝓝 (2 * Real.log ‖wave P t‖)) := by
  obtain ⟨j,hj⟩ := (show P.support.Nonempty from Finsupp.support_nonempty_iff.mpr hn)
  have hnz : ∀ᵐ t ∂volume, wave P t ≠ 0 := by
    simpa only [wave,add_zero] using Orbit.ae_shift_ne P.support (fun i => (P i:ℂ))
      ⟨j,hj,by change (P j:ℂ) ≠ 0; exact_mod_cast Finsupp.mem_support_iff.mp hj⟩ 0
  filter_upwards [hnz] with t ht
  have h0 : Tendsto noise atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have he : Tendsto (fun n => noise n^2 + ‖wave P t‖^2) atTop (𝓝 (‖wave P t‖^2)) := by
    simpa using (h0.pow 2).add_const (‖wave P t‖^2)
  simpa only [regularLog,Real.log_pow,Nat.cast_ofNat] using
    (Real.continuousAt_log (pow_ne_zero 2 (norm_ne_zero_iff.mpr ht))).tendsto.comp he

theorem log_wave_integrable (P : Poly) : Integrable (fun t : T => Real.log ‖wave P t‖) := by
  by_cases hn : P = 0
  · subst P; simp [wave,poly]
  have hh := decreasing_integrable (fun n => regularLog P (noise n))
    (fun t => 2*Real.log ‖wave P t‖) (fun n => regularLog_cont _ (noise_pos n))
    (measurable_const.mul (wave_cont P).norm.measurable.log).aestronglyMeasurable
    (regular_anti P) (fun n => regularLog_nonneg _ hn (noise_pos n)) (regular_limit P hn)
  simpa only [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] using hh.div_const 2

theorem smoothMass_limit (P : Poly) (hn : P ≠ 0) :
    Tendsto (fun n => smoothMass P (noise n)) atTop (𝓝 (mahler P ^ 2)) := by
  have hh := integral_tendsto_of_tendsto_of_antitone
    (fun n => int_cont (regularLog_cont P (noise_pos n))) ((log_wave_integrable P).const_mul 2)
    (Eventually.of_forall (regular_anti P)) (regular_limit P hn)
  rw [integral_const_mul] at hh
  rw [mahler,sq,← Real.exp_add,← two_mul]
  exact Real.continuous_exp.continuousAt.tendsto.comp hh

theorem leading_le_mahler (P : Poly) {b : ℤ} (hb : b ∈ P.support) (ht : ∀ j ∈ P.support, j ≤ b) :
    |(P b:ℝ)| ≤ mahler P := by
  have hn : P ≠ 0 := Finsupp.support_nonempty_iff.mp ⟨b,hb⟩
  apply (sq_le_sq₀ (abs_nonneg _) (Real.exp_pos _).le).mp
  rw [sq_abs]
  exact ge_of_tendsto (smoothMass_limit P hn) (Eventually.of_forall fun n => smoothMass_lower P hb ht (noise_pos n))

theorem one_le_mahler (P : Poly) : 1 ≤ mahler P := by
  by_cases hn : P = 0
  · subst P; simp [mahler,wave,poly]
  have h : P.support.Nonempty := Finsupp.support_nonempty_iff.mpr hn
  have hb := max'_mem P.support h
  refine le_trans ?_ (leading_le_mahler P hb fun j hj => le_max' _ _ hj)
  have he := Finsupp.mem_support_iff.mp hb
  exact_mod_cast int_abs_lower he

end PhaseRecovery.Laurent
#print axioms PhaseRecovery.Laurent.log_wave_integrable
#print axioms PhaseRecovery.Laurent.smoothMass_limit
#print axioms PhaseRecovery.Laurent.one_le_mahler
