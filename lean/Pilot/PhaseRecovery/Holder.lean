import Pilot.PhaseRecovery.Shift
import Pilot.PhaseRecovery.Sixth
import Mathlib.Data.Real.Pi.Bounds

open Finset MeasureTheory Real Filter
open scoped ComplexConjugate
noncomputable section
namespace PhaseRecovery.Coherence
open Torus Clip Littlewood Orbit Moments

theorem weighted_amgm (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    3*a*b*c ≤ a^3+b^3+c^3 := by
  have he := mul_nonneg (add_nonneg (add_nonneg ha hb) hc)
    (add_nonneg (add_nonneg (sq_nonneg (a-b)) (sq_nonneg (b-c))) (sq_nonneg (c-a)))
  linarith only [he]

theorem weighted_point (n d x y : ℝ) (hn : 0 ≤ n) (hd : 0 ≤ d) (h4 : d ≤ 4) :
    48*n*(d*x^2*y^2) ≤ 65536*n^3*d+x^6+y^6 := by
  have he := weighted_amgm (16*n*d) (x^2) (y^2) (by positivity) (sq_nonneg _) (sq_nonneg _)
  have hh : d^3 ≤ 16*d := by nlinarith [mul_nonneg hd (show 0 ≤ 16-d^2 by nlinarith)]
  linarith only [he,mul_le_mul_of_nonneg_left hh (pow_nonneg hn 3)]

def cost (X W : Finset ℤ) (u : ℤ → ℂ) (h t : T) :=
  delta W u h t * ‖chars X (t+h)‖^2 * ‖chars X t‖^2

theorem upper_point (X W : Finset ℤ) (u : ℤ → ℂ) (h t : T) :
    48*(X.card:ℝ)*cost X W u h t ≤
    65536*(X.card:ℝ)^3*delta W u h t+‖chars X (t+h)‖^6+‖chars X t‖^6 := by
  have h4 := delta_bound W u h t
  rw [Real.norm_eq_abs] at h4
  exact weighted_point _ _ _ _ (Nat.cast_nonneg _) (sq_nonneg _) ((le_abs_self _).trans h4)

theorem delta_small (W : Finset ℤ) (hw : W.Nonempty) (u : ℤ → ℂ) (hu : ∃ w ∈ W, u w ≠ 0)
    (h : T) (hb : ∀ w ∈ W, ‖w • h‖ ≤ 1/262144) : (∫ t, delta W u h t) ≤ 1/8192 := by
  have hm : (W.sup' hw fun w => ‖w • h‖) ≤ 1/262144 := Finset.sup'_le hw _ hb
  refine (B7 W hw u hu h).trans ((mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 8*π)).trans ?_)
  linarith [Real.pi_lt_four]

theorem cost_bound (X W : Finset ℤ) (hx : X.Nonempty) (hw : W.Nonempty)
    (u : ℤ → ℂ) (hu : ∃ w ∈ W, u w ≠ 0) (h : T) (hb : ∀ w ∈ W, ‖w • h‖ ≤ 1/262144)
    (hm : M X ≤ X.card^3) : (∫ t, cost X W u h t) ≤ 11*(X.card:ℝ)^2/24 := by
  have hv := chars_cont X
  have hvh : Continuous (fun t => chars X (t+h)) := hv.comp (continuous_id.add continuous_const)
  have hi : Integrable (delta W u h) := (integrable_const (4:ℝ)).mono'
    (measurable_delta W u h).aestronglyMeasurable (Eventually.of_forall (delta_bound W u h))
  have hg : Integrable (fun t => 65536*(X.card:ℝ)^3*delta W u h t) := hi.const_mul _
  have hx6 := int_cont (hv.norm.pow 6)
  have hh6 := int_cont (hvh.norm.pow 6)
  have hc : Integrable (cost X W u h) := by
    have hbnd := int_cont (((continuous_const (y := (4:ℝ))).mul (hvh.norm.pow 2)).mul (hv.norm.pow 2))
    refine hbnd.mono' (((measurable_delta W u h).mul (hvh.norm.pow 2).measurable).mul
      (hv.norm.pow 2).measurable).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    unfold cost
    rw [norm_mul,norm_mul,Real.norm_eq_abs (‖chars X (t+h)‖^2),Real.norm_eq_abs (‖chars X t‖^2),
      abs_of_nonneg (sq_nonneg _),abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (delta_bound W u h t) (sq_nonneg _)) (sq_nonneg _)
  have hgh : Integrable (fun t => 65536*(X.card:ℝ)^3*delta W u h t + ‖chars X (t+h)‖^6) := hg.add hh6
  have hghx : Integrable (fun t => 65536*(X.card:ℝ)^3*delta W u h t + ‖chars X (t+h)‖^6 + ‖chars X t‖^6) := hgh.add hx6
  have he := integral_mono (hc.const_mul (48*(X.card:ℝ))) hghx (upper_point X W u h)
  rw [integral_const_mul,integral_add hgh hx6,integral_add hg hh6,integral_const_mul,
    integral_add_right_eq_self (fun t => ‖chars X t‖^6) h] at he
  have hs := mul_le_mul_of_nonneg_left (delta_small W hw u hu h hb)
    (by positivity : 0 ≤ 65536*(X.card:ℝ)^3)
  have hn : (0:ℝ) < X.card := by exact_mod_cast Finset.card_pos.mpr hx
  apply le_of_mul_le_mul_left _ hn
  linarith only [he,hs,sixth_bound X hm]

end PhaseRecovery.Coherence
#print axioms PhaseRecovery.Coherence.cost_bound
