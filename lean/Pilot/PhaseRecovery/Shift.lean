import Pilot.PhaseRecovery.Zeros

open MeasureTheory Real Finset Filter
open scoped ComplexConjugate Topology
noncomputable section
namespace PhaseRecovery.Orbit
open Torus

def delta (W : Finset ℤ) (u : ℤ → ℂ) (h t : T) : ℝ := ‖phi W u (t+h) - phi W u t‖^2

theorem measurable_phi (W : Finset ℤ) (u : ℤ → ℂ) : Measurable (phi W u) := by
  have hc := continuous_poly W u
  exact (hc.measurable.div ((continuous_star.comp hc).measurable)).neg

theorem measurable_delta (W : Finset ℤ) (u : ℤ → ℂ) (h : T) : Measurable (delta W u h) := by
  have hφ := measurable_phi W u
  exact ((hφ.comp (measurable_id.add measurable_const)).sub hφ).norm.pow_const 2

theorem delta_bound (W : Finset ℤ) (u : ℤ → ℂ) (h t : T) : ‖delta W u h t‖ ≤ 4 := by
  rw [delta,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  have hh := (norm_sub_le (phi W u (t+h)) (phi W u t)).trans (add_le_add (phi_bound _ _ _) (phi_bound _ _ _))
  exact (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans_eq (by norm_num)

theorem shift_integrable (W : Finset ℤ) (u : ℤ → ℂ) (h k : T) :
    Integrable (fun t => delta W u h (t+k)) := by
  exact (integrable_const (4:ℝ)).mono' (((measurable_delta W u h).comp
    (measurable_id.add measurable_const)).aestronglyMeasurable) (Eventually.of_forall fun t => delta_bound W u h (t+k))

theorem rational_shift (W : Finset ℤ) (hw : W.Nonempty) (u : ℤ → ℂ) (hu : ∃ w ∈ W, u w ≠ 0)
    (a : ℤ) {q : ℕ} (hq : 0 < q) :
    (∫ t, delta W u (step a q) t) ≤ 8*π*(W.sup' hw fun w => ‖w • step a q‖) := by
  let h := step a q
  let F := fun (k : ℕ) (t : T) => delta W u h (t+k • h)
  have hi (k : ℕ) : Integrable (F k) := shift_integrable W u h _
  have hb : ∀ᵐ t : T, (∑ k ∈ range q, F k t) ≤ 8*π*(radius W a q : ℝ) := by
    filter_upwards [ae_orbit W u hu h] with t ht
    have he (k : ℕ) : F k t = ‖phi W u (t+(k+1) • h) - phi W u (t+k • h)‖^2 := by
      unfold F delta
      rw [add_smul,one_smul,add_assoc]
    simp_rw [he]
    exact orbit_square W u t a hq (fun k _ => ht k)
  have hsum := integral_mono_ae (integrable_finset_sum _ (fun i _ => hi i)) (integrable_const _) hb
  have he (k : ℕ) : (∫ t, F k t) = ∫ t, delta W u h t := integral_add_right_eq_self (μ := volume) (delta W u h) (k • h)
  rw [integral_finset_sum _ (fun i _ => hi i)] at hsum
  have hconst : (∫ _t : T, 8*π*(radius W a q : ℝ)) = 8*π*(radius W a q : ℝ) := by
    rw [volume_haar,integral_const,measureReal_univ_eq_one,one_smul]
  simp only [he,sum_const,card_range,nsmul_eq_mul,hconst] at hsum
  rw [radius_eq W hw a hq,← mul_div_assoc,le_div_iff₀ (by positivity : (0:ℝ) < q),mul_comm]
  exact hsum

theorem continuous_shift (W : Finset ℤ) (u : ℤ → ℂ) (hu : ∃ w ∈ W, u w ≠ 0) :
    Continuous (fun h => ∫ t, delta W u h t) := by
  apply continuous_iff_continuousAt.mpr
  intro h
  refine tendsto_integral_filter_of_dominated_convergence (μ := (volume : Measure T))
    (F := fun h t => delta W u h t) (f := delta W u h) (fun _ => (4:ℝ))
    (Eventually.of_forall fun v => (measurable_delta W u v).aestronglyMeasurable)
    (Eventually.of_forall fun v => Eventually.of_forall fun t => delta_bound W u v t)
    (integrable_const _) ?_
  filter_upwards [ae_shift_ne W u hu h] with t ht
  have hc : Continuous (fun x : T => poly W u (t+x)) :=
    (continuous_poly W u).comp (continuous_const.add continuous_id)
  have hcc : Continuous (fun x : T => conj (poly W u (t+x))) := continuous_star.comp hc
  have hph : ContinuousAt (fun x : T => phi W u (t+x)) h :=
    (hc.continuousAt.div hcc.continuousAt (by simpa using ht)).neg
  exact ((hph.sub continuousAt_const).norm.pow 2).tendsto

theorem B7 (W : Finset ℤ) (hw : W.Nonempty) (u : ℤ → ℂ) (hu : ∃ w ∈ W, u w ≠ 0) (h : T) :
    (∫ t, ‖phi W u (t+h)-phi W u t‖^2) ≤ 8*π*(W.sup' hw fun w => ‖w • h‖) := by
  have hr : Continuous (fun x : T => 8*π*(W.sup' hw fun w => ‖w • x‖)) := by
    apply continuous_const.mul
    exact Continuous.finset_sup'_apply (f := fun (w : ℤ) (t : T) => ‖w • t‖) hw (fun w _ => (continuous_const_smul w).norm)
  have hl := continuous_shift W u hu
  have he : Continuous (fun x : ℝ => (x:T)) := AddCircle.continuous_mk' 1
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective h
  have hh : IsClosed {y : ℝ | (∫ t, delta W u (y:T) t) ≤ 8*π*(W.sup' hw fun w => ‖w • (y:T)‖)} :=
    isClosed_le (hl.comp he) (hr.comp he)
  refine (Rat.denseRange_cast (𝕜 := ℝ)).induction_on
    (p := fun y : ℝ => (∫ t, delta W u (y:T) t) ≤ 8*π*(W.sup' hw fun w => ‖w • (y:T)‖)) x hh ?_
  intro r
  simpa only [Rat.cast_def,step] using rational_shift W hw u hu r.num r.den_pos

end PhaseRecovery.Orbit
#print axioms PhaseRecovery.Orbit.rational_shift
#print axioms PhaseRecovery.Orbit.B7