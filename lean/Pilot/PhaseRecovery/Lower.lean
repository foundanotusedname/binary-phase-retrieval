import Pilot.PhaseRecovery.Torus
import Mathlib.Analysis.SpecialFunctions.Exponential

open AddCircle MeasureTheory Finset
open scoped ComplexConjugate
noncomputable section
namespace PhaseRecovery.Littlewood
open Torus

def moment (f : T → ℂ) (k : ℤ) : ℂ := ∫ t, f t * fourier k t

/-- Finite expressions involving only frequencies at most zero. -/
inductive Lower : (T → ℂ) → Prop
  | const (z : ℂ) : Lower (fun _ => z)
  | char (j : ℤ) (hj : j ≤ 0) : Lower (fun t => fourier j t)
  | add {f g : T → ℂ} : Lower f → Lower g → Lower (fun t => f t + g t)
  | mul {f g : T → ℂ} : Lower f → Lower g → Lower (fun t => f t * g t)

theorem Lower.cont {f : T → ℂ} (hf : Lower f) : Continuous f := by
  induction hf with
  | const z => exact continuous_const
  | char j _ => exact (fourier j).continuous
  | add _ _ h k => exact h.add k
  | mul _ _ h k => exact h.mul k

theorem Lower.neg {f : T → ℂ} (hf : Lower f) : Lower (fun t => -f t) := by
  simpa only [neg_one_mul] using (Lower.const (-1)).mul hf

theorem Lower.sub {f g : T → ℂ} (hf : Lower f) (hg : Lower g) : Lower (fun t => f t - g t) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem Lower.power {f : T → ℂ} (hf : Lower f) (n : ℕ) : Lower (fun t => f t ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using Lower.const 1
  | succ n ih => simpa only [pow_succ] using ih.mul hf

theorem Lower.sum {ι : Type*} {f : ι → T → ℂ} (A : Finset ι) (hf : ∀ a ∈ A, Lower (f a)) :
    Lower (fun t => ∑ a ∈ A, f a t) := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa only [sum_empty] using Lower.const 0
  | @insert a A ha ih =>
    simp only [sum_insert ha]
    exact (hf a (mem_insert_self _ _)).add (ih fun x hx => hf x (mem_insert_of_mem hx))

theorem int_cont {E : Type*} [NormedAddCommGroup E] {f : T → E} (hf : Continuous f) :
    Integrable f := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem moment_add {f g : T → ℂ} (hf : Continuous f) (hg : Continuous g) (k : ℤ) :
    moment (fun t => f t + g t) k = moment f k + moment g k := by
  simp only [moment,add_mul]
  exact integral_add (int_cont (hf.mul (fourier k).continuous)) (int_cont (hg.mul (fourier k).continuous))

theorem moment_zero (f : T → ℂ) : moment f 0 = ∫ t, f t := by simp only [moment,fourier_zero,mul_one]

theorem moment_const (z : ℂ) (k : ℤ) : moment (fun _ => z) k = if k=0 then z else 0 := by
  rw [moment,integral_const_mul,char_integral,mul_ite,mul_one,mul_zero]

theorem moment_shift (f : T → ℂ) (j k : ℤ) :
    moment (fun t => fourier j t * f t) k = moment f (j+k) := by
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun t => by simp only [fourier_add]; ring

/-- A lower polynomial acts on all nonpositive moments by its mean, provided
    the second factor has no positive frequencies. -/
theorem Lower.action {f : T → ℂ} (hf : Lower f) : ∀ {g : T → ℂ}, Continuous g →
    (∀ k : ℤ, k < 0 → moment g k = 0) → ∀ k : ℤ, k ≤ 0 →
    moment (fun t => f t * g t) k = moment f 0 * moment g k := by
  induction hf with
  | const z =>
    intro g _ _ k _
    rw [moment_const,if_pos rfl]
    simp only [moment,mul_assoc,integral_const_mul]
  | char j hj =>
    intro g _ hg k hk
    rw [moment_shift,moment_zero,char_integral]
    by_cases he : j=0
    · simp [he]
    · rw [if_neg he,zero_mul,hg _ (by omega)]
  | @add f h hf hh ihf ihh =>
    intro g hgc hg k hk
    simp only [add_mul]
    rw [moment_add (hf.cont.mul hgc) (hh.cont.mul hgc),moment_add hf.cont hh.cont,
      ihf hgc hg k hk,ihh hgc hg k hk,add_mul]
  | @mul f h hf hh ihf ihh =>
    intro g hgc hg k hk
    have hh0 (i : ℤ) (hi : i < 0) : moment h i = 0 := by
      have he := ihh (continuous_const (y := (1:ℂ))) (fun j hj => by rw [moment_const,if_neg hj.ne]) i hi.le
      simpa only [moment_const,if_neg hi.ne,mul_zero,mul_one] using he
    have hhg (i : ℤ) (hi : i < 0) : moment (fun t => h t * g t) i = 0 := by
      rw [ihh hgc hg i hi.le,hg _ hi,mul_zero]
    simp only [mul_assoc]
    rw [ihf (hh.cont.mul hgc) hhg k hk,ihh hgc hg k hk,ihf hh.cont hh0 0 le_rfl,mul_assoc]

theorem Lower.vanish {f : T → ℂ} (hf : Lower f) (i : ℤ) (hi : i < 0) : moment f i = 0 := by
  have he := hf.action (continuous_const (y := (1:ℂ))) (fun j hj => by rw [moment_const,if_neg hj.ne]) i hi.le
  simpa only [moment_const,if_neg hi.ne,mul_zero,mul_one] using he

theorem Lower.mean_square {f : T → ℂ} (hf : Lower f) :
    (∫ t, (f t)^2) = (∫ t, f t)^2 := by
  simpa only [moment_zero,sq] using hf.action hf.cont hf.vanish 0 le_rfl

theorem Lower.exp_vanish {f : T → ℂ} (hf : Lower f) (i : ℤ) (hi : i < 0) :
    moment (fun t => Complex.exp (f t)) i = 0 := by
  let b : ℝ := ‖(⟨f,hf.cont⟩ : C(T,ℂ))‖
  have hb (x : T) : ‖f x‖ ≤ b := ContinuousMap.norm_coe_le_norm (⟨f,hf.cont⟩ : C(T,ℂ)) x
  let F := fun (n : ℕ) (x : T) => f x ^ n / (n.factorial : ℂ) * fourier i x
  have hc (n : ℕ) : Continuous (F n) := ((hf.cont.pow n).div_const _).mul (fourier i).continuous
  have hs : Summable (fun n => ∫ x, ‖F n x‖) := by
    apply Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _) _
      (Real.summable_pow_div_factorial b)
    intro n
    have he (x : T) : ‖F n x‖ ≤ b^n / (n.factorial : ℝ) := by
      unfold F
      rw [norm_mul,char_norm,mul_one,norm_div,norm_pow,Complex.norm_natCast]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hb x) n) (Nat.cast_nonneg _)
    calc
      _ ≤ ∫ _x : T, b^n / (n.factorial : ℝ) := integral_mono (int_cont (hc n).norm) (int_cont continuous_const) he
      _ = _ := by rw [volume_haar,integral_const,measureReal_univ_eq_one,one_smul]
  have hsum := hasSum_integral_of_summable_integral_norm (F := F) (fun n => int_cont (hc n)) hs
  have hzero (n : ℕ) : (∫ t, F n t) = 0 := by
    have hp := ((hf.power n).mul (Lower.const ((n.factorial : ℂ)⁻¹))).vanish i hi
    simpa only [F,div_eq_mul_inv,moment] using hp
  have hpt (x : T) : (∑' n, F n x) = Complex.exp (f x) * fourier i x := by
    rw [Complex.exp_eq_exp_ℂ]
    exact ((NormedSpace.expSeries_div_hasSum_exp ℂ (f x)).mul_right (fourier i x)).tsum_eq
  simp only [hpt,hzero] at hsum
  exact hsum.unique hasSum_zero

theorem Lower.exp_error {D : T → ℂ} (hD : Lower D) (i : ℤ) (hi : i < 0) :
    moment (fun t => Complex.exp (-D t) - 1) i = 0 := by
  have hc : Continuous (fun t => Complex.exp (-D t)) := hD.cont.neg.cexp
  simp only [sub_eq_add_neg]
  rw [moment_add hc continuous_const,hD.neg.exp_vanish i hi,moment_const,if_neg hi.ne,add_zero]

end PhaseRecovery.Littlewood
#print axioms PhaseRecovery.Littlewood.Lower.mean_square
#print axioms PhaseRecovery.Littlewood.Lower.exp_error