import Pilot.PhaseRecovery.Orbit
import Mathlib.Analysis.Complex.Polynomial.Basic

open Polynomial Finset
open scoped ComplexConjugate
noncomputable section
namespace PhaseRecovery.Orbit
open Torus

def phase (z : ℂ) : ℂ := z / conj z

def blaschke (a z : ℂ) : ℂ := (z-a) / (1-conj a*z)

theorem unit_mul {z : ℂ} (hz : ‖z‖ = 1) : z * conj z = 1 := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hz]; norm_num

theorem phase_mul (x y : ℂ) : phase (x*y) = phase x * phase y := by
  rw [phase,phase,phase,map_mul,mul_div_mul_comm]

theorem phase_norm {x : ℂ} (hx : x ≠ 0) : ‖phase x‖ = 1 := by
  rw [phase,norm_div,Complex.norm_conj,div_self (norm_ne_zero_iff.mpr hx)]

theorem phase_blaschke (a : ℂ) {z : ℂ} (hz : ‖z‖ = 1) :
    phase (z-a) = z * blaschke a z := by
  have hn : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; norm_num)
  have he : 1-conj a*z = z * conj (z-a) := by rw [map_sub,mul_sub,unit_mul hz,mul_comm z (conj a)]
  rw [blaschke,he,phase,← mul_div_assoc,mul_div_mul_left _ _ hn]


theorem blaschke_norm {a z : ℂ} (hz : ‖z‖ = 1) (hne : z ≠ a) : ‖blaschke a z‖ = 1 := by
  have h := phase_norm (sub_ne_zero.mpr hne)
  rwa [phase_blaschke _ hz,norm_mul,hz,one_mul] at h

theorem boundary_root {a z : ℂ} (ha : ‖a‖ = 1) (hne : z ≠ a) : blaschke a z = -a := by
  have he : (-a)*(1-conj a*z) = z-a := by
    rw [neg_mul,mul_sub,mul_one,← mul_assoc,unit_mul ha]; ring
  have hh : 1-conj a*z ≠ 0 := fun h => by rw [h,mul_zero] at he; exact sub_ne_zero.mpr hne he.symm
  exact (div_eq_iff hh).mpr he.symm

theorem phase_prod (S : Multiset ℂ) {z : ℂ} (hz : ‖z‖ = 1) :
    phase ((S.map (fun a => z-a)).prod) = z^S.card * (S.map (fun a => blaschke a z)).prod := by
  induction S using Multiset.induction_on with
  | empty => simp [phase]
  | @cons a S ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,phase_mul,phase_blaschke a hz,ih,Multiset.card_cons,
      pow_succ,Multiset.map_cons,Multiset.prod_cons]; ring

theorem reflection_eval (W : Finset ℤ) (c : ℤ → ℂ) (r : ℤ → ℤ) (D : ℕ)
    (hr : ∀ w ∈ W, |r w| ≤ (D:ℤ)) (v : T) :
    (reflect W c r D).eval (fourier 1 v) = (fourier 1 v)^(2*D) * conj ((sample W c r D).eval (fourier 1 v)) := by
  have hneg (w : ℤ) (hw : w ∈ W) : |-r w| ≤ (D:ℤ) := by rw [abs_neg]; exact hr w hw
  have he : fourier 1 v ^ D * conj (fourier 1 v ^ D) = 1 := by
    rw [map_pow,← mul_pow,unit_mul (char_norm 1 v),one_pow]
  rw [reflect,eval_sample _ _ _ _ hneg,eval_sample W c r D hr,map_mul,map_sum,two_mul,pow_add]
  simp only [map_mul,fourier_neg]
  rw [← mul_assoc,mul_assoc (fourier 1 v ^ D) (fourier 1 v ^ D),he,mul_one]

theorem poly_phase (P : Polynomial ℂ) {z : ℂ} (hz : ‖z‖ = 1) :
    phase (P.eval z) = phase P.leadingCoeff *
      (z ^ P.natDegree * (P.roots.map (fun a => blaschke a z)).prod) := by
  rw [Polynomial.eval_eq_prod_roots_sub_of_splits_id (IsAlgClosed.splits P),phase_mul,phase_prod _ hz,
    Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits P)]

theorem fixed_factor (P : Polynomial ℂ) (N : ℕ) (hd : P.natDegree ≤ N) {z : ℂ} (hz : ‖z‖ = 1) :
    P.eval z / (z^N * conj (P.eval z)) =
      phase P.leadingCoeff * (P.roots.map (fun a => blaschke a z)).prod / z^(N-P.natDegree) := by
  have hn := norm_ne_zero_iff.mp (show ‖z‖ ≠ 0 by rw [hz]; norm_num)
  have he : z^N = z^P.natDegree * z^(N-P.natDegree) := by rw [← pow_add,Nat.add_sub_of_le hd]
  rw [mul_comm (z^N),← div_div,← phase,poly_phase P hz,he,
    show phase P.leadingCoeff * (z^P.natDegree * (P.roots.map (fun a => blaschke a z)).prod) =
      z^P.natDegree * (phase P.leadingCoeff * (P.roots.map (fun a => blaschke a z)).prod) by ring,
    mul_div_mul_left _ _ (pow_ne_zero _ hn)]

theorem sampled_factor (W : Finset ℤ) (c : ℤ → ℂ) (r : ℤ → ℤ) (D : ℕ)
    (hr : ∀ w ∈ W, |r w| ≤ (D:ℤ)) (v : T) :
    let P := sample W c r D
    let z := fourier 1 v
    P.eval z / (reflect W c r D).eval z = phase P.leadingCoeff *
      (P.roots.map (fun a => blaschke a z)).prod / z^(2*D-P.natDegree) := by
  dsimp only
  rw [reflection_eval W c r D hr v]
  exact fixed_factor _ _ (degree_le W c r D hr) (char_norm _ _)

end PhaseRecovery.Orbit
#print axioms PhaseRecovery.Orbit.sampled_factor
#print axioms PhaseRecovery.Orbit.boundary_root