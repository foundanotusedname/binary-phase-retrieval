import Pilot.PhaseRecovery.Blaschke
import Mathlib.Analysis.Normed.Group.AddCircle

noncomputable section
open Finset
namespace PhaseRecovery.Orbit
open Torus

def step (a : ℤ) (q : ℕ) : T := ((a:ℝ)/(q:ℝ) : ℝ)

def short (a : ℤ) (q : ℕ) (w : ℤ) : ℤ :=
  w*a - (q:ℤ)*round ((w:ℝ)*a/q)

theorem short_mod (a : ℤ) (q : ℕ) (w : ℤ) : (q:ℤ) ∣ w*a-short a q w := by
  rw [short,sub_sub_cancel]
  exact dvd_mul_right _ _

theorem step_order (a : ℤ) {q : ℕ} (hq : 0 < q) : q • step a q = 0 := by
  have hp : (q:ℝ) ≠ 0 := by positivity
  unfold step
  rw [← AddCircle.coe_nsmul,nsmul_eq_mul,mul_div_cancel₀ _ hp]
  exact (AddCircle.coe_eq_zero_iff (1:ℝ)).mpr ⟨a,by rw [zsmul_eq_mul,mul_one]⟩

theorem short_norm (a : ℤ) {q : ℕ} (hq : 0 < q) (w : ℤ) :
    ‖w • step a q‖ = ((short a q w).natAbs:ℝ)/q := by
  have hp : (q:ℝ) ≠ 0 := by positivity
  rw [step,← AddCircle.coe_zsmul,zsmul_eq_mul,← mul_div_assoc,UnitAddCircle.norm_eq]
  rw [Int.cast_natAbs,Int.cast_abs,short]
  push_cast
  have he : (w:ℝ)*a/q - (round ((w:ℝ)*a/q):ℝ) =
      ((w:ℝ)*a - (q:ℝ)*(round ((w:ℝ)*a/q):ℝ))/q := by field_simp <;> ring
  rw [he,abs_div,abs_of_pos (show 0 < (q:ℝ) by positivity)]

def radius (W : Finset ℤ) (a : ℤ) (q : ℕ) := W.sup fun w => (short a q w).natAbs

theorem short_le (W : Finset ℤ) (a : ℤ) (q : ℕ) (w : ℤ) (hw : w ∈ W) :
    |short a q w| ≤ (radius W a q : ℤ) := by
  have h : (short a q w).natAbs ≤ radius W a q := le_sup (f := fun w => (short a q w).natAbs) hw
  rw [abs_le]
  omega

theorem radius_eq (W : Finset ℤ) (hw : W.Nonempty) (a : ℤ) {q : ℕ} (hq : 0 < q) :
    W.sup' hw (fun w => ‖w • step a q‖) = (radius W a q : ℝ) / q := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro w hw'
    rw [short_norm a hq]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (le_sup (f := fun w => (short a q w).natAbs) hw')) (Nat.cast_nonneg _)
  · obtain ⟨w,hw',he⟩ := Finset.exists_mem_eq_sup W hw (fun w => (short a q w).natAbs)
    rw [radius,he,← short_norm a hq]
    exact le_sup' (fun w => ‖w • step a q‖) hw'

theorem short_sample (W : Finset ℤ) (u : ℤ → ℂ) (t : T) (a : ℤ) {q : ℕ} (hq : 0 < q) (k : ℤ) :
    let c := fun w => u w * fourier w t
    let D := radius W a q
    let r := short a q
    let z := fourier 1 (step k q)
    let U := poly W u (t+k • step a q);
    (-U) / (starRingEnd ℂ) U = -((sample W c r D).eval z) / (reflect W c r D).eval z := by
  have he : k • step a q = a • step k q := by
    unfold step
    rw [← AddCircle.coe_zsmul,← AddCircle.coe_zsmul,zsmul_eq_mul,zsmul_eq_mul]
    congr 1; ring
  rw [he]
  exact sampled_quotient W u t _ q _ a _ (step_order k hq) (short_le W a q) (fun w _ => short_mod a q w)

end PhaseRecovery.Orbit
#print axioms PhaseRecovery.Orbit.short_sample
#print axioms PhaseRecovery.Orbit.radius_eq
