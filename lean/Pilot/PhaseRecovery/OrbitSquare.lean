import Pilot.PhaseRecovery.ProductVariation

open Finset Real
open scoped ComplexConjugate
noncomputable section
namespace PhaseRecovery.Orbit
open Torus

def phi (W : Finset ℤ) (u : ℤ → ℂ) (t : T) := -phase (poly W u t)

theorem phi_bound (W : Finset ℤ) (u : ℤ → ℂ) (t : T) : ‖phi W u t‖ ≤ 1 := by
  rw [phi,norm_neg]
  by_cases h : poly W u t = 0
  · simp [h,phase]
  · exact (phase_norm h).le

theorem orbit_variation (W : Finset ℤ) (u : ℤ → ℂ) (t : T) (a : ℤ) {q : ℕ}
    (hq : 0 < q) (hn : ∀ k : ℕ, k ≤ q → poly W u (t+k • step a q) ≠ 0) :
    (∑ k ∈ range q, ‖phi W u (t+(k+1) • step a q) - phi W u (t+k • step a q)‖) ≤
      4*π*(radius W a q : ℝ) := by
  let p := fun k : ℕ => (k:ℝ)/q
  let c := fun w => u w * fourier w t
  let r := short a q
  let D := radius W a q
  let P := sample W c r D
  have hp0 : p 0 = 0 := by simp [p]
  have hpq : p q = 1 := div_self (by positivity : (q:ℝ) ≠ 0)
  have hp (k : ℕ) (_ : k < q) : p k ≤ p (k+1) :=
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) (Nat.cast_nonneg q)
  have hz (k : ℕ) : circlePt (p k) = fourier 1 (step k q) := by simp [circlePt,p,step]
  have he (k : ℕ) : P.eval (circlePt (p k)) = (circlePt (p k))^D * poly W u (t+k • step a q) := by
    have hcomm : k • step a q = a • step k q := by
      unfold step
      rw [← AddCircle.coe_nsmul,← AddCircle.coe_zsmul,nsmul_eq_mul,zsmul_eq_mul,Int.cast_natCast]
      congr 1; ring
    rw [hz,hcomm]
    exact (sampled_values W u t (step k q) q D a r (step_order _ hq) (short_le W a q)
      (fun w _ => short_mod a q w)).1
  have hP (k : ℕ) (hk : k ≤ q) : P.eval (circlePt (p k)) ≠ 0 := by
    rw [he]
    exact mul_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.mp (by rw [pt_unit]; norm_num))) (hn k hk)
  have hv := ratio_variation P (2*D) (degree_le W c r D (short_le W a q)) hp0 hpq hp hP
  have hphi (k : ℕ) : phi W u (t+k • step a q) = -ratio P (2*D) (circlePt (p k)) := by
    have eq := short_sample W u t a hq (k:ℤ)
    simp only [natCast_zsmul,neg_div] at eq
    rw [phi,phase,ratio,hz]
    unfold P
    rw [← reflection_eval W c r D (short_le W a q) (step k q)]
    exact eq
  refine le_trans (le_of_eq ?_) (hv.trans_eq ?_)
  · unfold variation
    refine sum_congr rfl fun k _ => ?_
    rw [hphi,hphi,neg_sub_neg,norm_sub_rev]
  · unfold D; push_cast; ring

theorem orbit_square (W : Finset ℤ) (u : ℤ → ℂ) (t : T) (a : ℤ) {q : ℕ}
    (hq : 0 < q) (hn : ∀ k : ℕ, k ≤ q → poly W u (t+k • step a q) ≠ 0) :
    (∑ k ∈ range q, ‖phi W u (t+(k+1) • step a q) - phi W u (t+k • step a q)‖^2) ≤
      8*π*(radius W a q : ℝ) := by
  have h := mul_le_mul_of_nonneg_left (orbit_variation W u t a hq hn) (show (0:ℝ) ≤ 2 by norm_num)
  rw [Finset.mul_sum] at h
  refine le_trans (sum_le_sum fun k _ => ?_) (h.trans_eq (by ring))
  rw [sq]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact (norm_sub_le _ _).trans ((add_le_add (phi_bound W u _) (phi_bound W u _)).trans_eq (by norm_num))

end PhaseRecovery.Orbit
#print axioms PhaseRecovery.Orbit.orbit_square
