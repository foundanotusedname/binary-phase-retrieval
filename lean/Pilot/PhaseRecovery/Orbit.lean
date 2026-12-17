import Pilot.PhaseRecovery.Fejer
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Defs

open AddCircle Finset
open scoped ComplexConjugate
noncomputable section
namespace PhaseRecovery.Orbit
open Torus

def sample (W : Finset ℤ) (c : ℤ → ℂ) (r : ℤ → ℤ) (D : ℕ) : Polynomial ℂ :=
  ∑ w ∈ W, Polynomial.C (c w) * Polynomial.X ^ ((D:ℤ) + r w).toNat

def reflect (W : Finset ℤ) (c : ℤ → ℂ) (r : ℤ → ℤ) (D : ℕ) : Polynomial ℂ :=
  sample W (fun w => conj (c w)) (fun w => -r w) D

theorem degree_le (W : Finset ℤ) (c : ℤ → ℂ) (r : ℤ → ℤ) (D : ℕ)
    (hr : ∀ w ∈ W, |r w| ≤ (D:ℤ)) : (sample W c r D).natDegree ≤ 2*D := by
  unfold sample
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro w hw
  have hh := abs_le.mp (hr w hw)
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)

theorem eval_sample (W : Finset ℤ) (c : ℤ → ℂ) (r : ℤ → ℤ) (D : ℕ)
    (hr : ∀ w ∈ W, |r w| ≤ (D:ℤ)) (v : T) :
    (sample W c r D).eval (fourier 1 v) = (fourier 1 v)^D * ∑ w ∈ W, c w * fourier (r w) v := by
  rw [sample,Polynomial.eval_finset_sum,mul_sum]
  refine sum_congr rfl fun w hw => ?_
  have hh := abs_le.mp (hr w hw)
  rw [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,
    ← Fejer.one_pow,Int.toNat_of_nonneg (by omega),fourier_add,Fejer.one_pow]
  ring

theorem mod_frequency (q : ℕ) (v : T) (hq : q • v = 0) {a w r : ℤ}
    (h : (q:ℤ) ∣ w*a-r) : fourier w (a • v) = fourier r v := by
  obtain ⟨l,hl⟩ := h
  have he : (w*a-r) • v = 0 := by rw [hl,mul_comm,mul_smul,natCast_zsmul,hq,smul_zero]
  rw [sub_smul,mul_smul,sub_eq_zero] at he
  rw [fourier_apply,fourier_apply,he]

theorem char_add (w : ℤ) (t h : T) : fourier w (t+h) = fourier w t * fourier w h := by
  simp only [fourier_apply,smul_add,AddCircle.toCircle_add,Circle.coe_mul]

theorem sampled_values (W : Finset ℤ) (u : ℤ → ℂ) (t v : T) (q D : ℕ) (a : ℤ)
    (r : ℤ → ℤ) (hq : q • v = 0) (hr : ∀ w ∈ W, |r w| ≤ (D:ℤ))
    (ha : ∀ w ∈ W, (q:ℤ) ∣ w*a-r w) :
    let c := fun w => u w * fourier w t
    let z := fourier 1 v
    let U := poly W u (t + a • v)
    (sample W c r D).eval z = z^D * U ∧ (reflect W c r D).eval z = z^D * conj U := by
  intro c z U
  have he : U = ∑ w ∈ W, c w * fourier (r w) v := by
    refine sum_congr rfl fun w hw => ?_
    rw [char_add,mod_frequency q v hq (ha w hw)]
    unfold c; ring
  have hneg (w : ℤ) (hw : w ∈ W) : |-r w| ≤ (D:ℤ) := by rw [abs_neg]; exact hr w hw
  unfold z
  rw [he,eval_sample W c r D hr,reflect,eval_sample _ _ _ _ hneg,map_sum]
  simp only [map_mul,fourier_neg,and_self]

theorem sampled_quotient (W : Finset ℤ) (u : ℤ → ℂ) (t v : T) (q D : ℕ) (a : ℤ)
    (r : ℤ → ℤ) (hq : q • v = 0) (hr : ∀ w ∈ W, |r w| ≤ (D:ℤ))
    (ha : ∀ w ∈ W, (q:ℤ) ∣ w*a-r w) :
    let c := fun w => u w * fourier w t
    let z := fourier 1 v
    let U := poly W u (t+a • v);
    (-U) / conj U = -((sample W c r D).eval z) / (reflect W c r D).eval z := by
  intro c z U
  obtain ⟨h1,h2⟩ := sampled_values W u t v q D a r hq hr ha
  have hz : z ≠ 0 := norm_ne_zero_iff.mp (by rw [show ‖z‖ = 1 from char_norm 1 v]; norm_num)
  rw [h1,h2,← mul_neg,mul_div_mul_left _ _ (pow_ne_zero D hz)]

end PhaseRecovery.Orbit
#print axioms PhaseRecovery.Orbit.sampled_quotient
