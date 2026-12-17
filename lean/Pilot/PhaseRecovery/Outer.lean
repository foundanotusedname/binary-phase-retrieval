import Pilot.PhaseRecovery.Majorant
import Pilot.PhaseRecovery.ClipNorm

open MeasureTheory AddCircle Finset
open scoped ComplexConjugate
noncomputable section
namespace PhaseRecovery.Outer
open Torus Littlewood

theorem mean_power {f : T → ℂ} (hf : Lower f) (n : ℕ) :
    moment (fun t => f t ^ n) 0 = moment f 0 ^ n := by
  induction n with
  | zero => simp only [pow_zero,moment_const,if_true]
  | succ n ih =>
    simp only [pow_succ]
    rw [(hf.power n).action hf.cont hf.vanish 0 le_rfl,ih]

theorem mean_exp {f : T → ℂ} (hf : Lower f) :
    moment (fun t => Complex.exp (f t)) 0 = Complex.exp (moment f 0) := by
  let b : ℝ := ‖(⟨f,hf.cont⟩ : C(T,ℂ))‖
  have hb (x : T) : ‖f x‖ ≤ b := ContinuousMap.norm_coe_le_norm (⟨f,hf.cont⟩ : C(T,ℂ)) x
  let F := fun (n : ℕ) (x : T) => f x ^ n / (n.factorial : ℂ)
  have hc (n : ℕ) : Continuous (F n) := (hf.cont.pow n).div_const _
  have hs : Summable (fun n => ∫ x, ‖F n x‖) := by
    apply Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _) _
      (Real.summable_pow_div_factorial b)
    intro n
    have he (x : T) : ‖F n x‖ ≤ b^n / (n.factorial : ℝ) := by
      unfold F
      rw [norm_div,norm_pow,Complex.norm_natCast]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hb x) n) (Nat.cast_nonneg _)
    calc
      _ ≤ ∫ _x : T, b^n / (n.factorial : ℝ) := integral_mono (int_cont (hc n).norm) (int_cont continuous_const) he
      _ = _ := by rw [volume_haar,integral_const,measureReal_univ_eq_one,one_smul]
  have hsum := hasSum_integral_of_summable_integral_norm (F := F) (fun n => int_cont (hc n)) hs
  have he (n : ℕ) : (∫ t, F n t) = moment f 0 ^ n / (n.factorial:ℂ) := by
    unfold F
    rw [integral_div,← moment_zero,mean_power hf]
  have hpt (x : T) : (∑' n, F n x) = Complex.exp (f x) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact (NormedSpace.expSeries_div_hasSum_exp ℂ (f x)).tsum_eq
  simp only [hpt,he] at hsum
  rw [moment_zero (fun t => Complex.exp (f t))]
  conv_rhs => rw [Complex.exp_eq_exp_ℂ]
  exact hsum.unique (NormedSpace.expSeries_div_hasSum_exp ℂ (moment f 0))

theorem test_poly {D : T → ℂ} (hd : Continuous D) (S : Finset ℤ) (f : ℤ → ℝ) :
    (∫ t, D t * poly S (fun k => (f k:ℂ)) t).re = ∑ k ∈ S, f k * (moment D k).re := by
  have he (t : T) : D t * poly S (fun k => (f k:ℂ)) t =
      ∑ k ∈ S, (f k:ℂ)*(D t*fourier k t) := by
    rw [poly,mul_sum]; exact sum_congr rfl fun _ _ => by ring
  simp_rw [he]
  rw [integral_finset_sum _ (fun k _ => int_cont (continuous_const.mul (hd.mul (fourier k).continuous)))]
  simp only [integral_const_mul,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,moment]

theorem real_bessel {D : T → ℂ} (hd : Continuous D) (S : Finset ℤ) :
    ∑ k ∈ S, (moment D k).re^2 ≤ (l2 D)^2 := by
  let c := fun k => (moment D k).re
  let P := poly S (fun k => (c k:ℂ))
  have h : l2 P ^2 = ∑ k ∈ S, (moment D k).re^2 := by
    rw [l2_sq,parseval]; simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs,c]
  have he : (∫ t, D t * P t).re = l2 P ^2 := by
    rw [h]; simpa only [sq,c] using test_poly hd S c
  have hle : (l2 P)^2 ≤ l2 D * l2 P := by
    rw [← he]
    exact (Complex.re_le_norm _).trans ((norm_integral_le_integral_norm _).trans
      (l1_mul hd (continuous_poly _ _)))
  rw [← h]
  nlinarith only [hle,sq_nonneg (l2 D-l2 P)]

theorem positive_coeff {D : T → ℂ} (hd : Continuous D) (hm : moment D 0 = 1)
    {c : ℝ} (he : l2 D ^ 2 ≤ 1+c) (S : Finset ℤ) (hs : ∀ k ∈ S, 0 < k) :
    ∑ k ∈ S, (moment D k).re^2 ≤ c := by
  have h := (real_bessel hd (insert 0 S)).trans he
  rw [sum_insert (fun h => (lt_irrefl _) (hs _ h)),hm,Complex.one_re,one_pow] at h
  linarith

theorem exp_bound {x a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/4) (hx : x ≤ 5/4*a) :
    Real.exp x ≤ 1+2*a := by
  have h := Real.add_one_le_exp (-x)
  rw [Real.exp_neg] at h
  have h' : (1-x)*Real.exp x ≤ 1 := by
    rw [sub_eq_neg_add]
    exact (mul_le_mul_of_nonneg_right h (Real.exp_pos x).le).trans_eq (inv_mul_cancel₀ (Real.exp_pos _).ne')
  apply le_of_mul_le_mul_left _ (show 0 < 1-x by linarith)
  nlinarith [mul_le_mul_of_nonneg_right hx ha]

theorem outer_aux {U : T → ℂ} (hc : Continuous U) {τ : ℝ} (ht : 0 < τ)
    (ha : 0 < l1 U) (hs : l1 U/τ ≤ 1/4) :
    ∃ H : T → ℂ, Lower H ∧ moment H 0 = 0 ∧
      (∀ t, ‖Complex.exp (H t)‖^2 ≤ 1+2*(l1 U/τ)) ∧
      (∀ t, ‖Complex.exp (H t)*U t‖^2 ≤ τ*‖U t‖) := by
  let a := l1 U/τ
  have ha0 : 0 < a := div_pos ha ht
  obtain ⟨F,hF,_,hf⟩ := upper_poly (hc.div_const (τ:ℂ)) (show 0 < a/8 by positivity)
  simp only [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht] at hf
  let I := moment F 0
  have hI : I.re ≤ 5/4*a := by
    have hc' : Continuous (fun x => (F x).re) := Complex.continuous_re.comp hF.cont
    have h := integral_mono (int_cont hc') (int_cont ((hc.norm.div_const τ).add
      (continuous_const (y := 2*(a/8))))) (fun x => (hf x).2)
    have h1 : (∫ _x : T, 2*(a/8)) = 2*(a/8) := by
      rw [volume_haar,integral_const,measureReal_univ_eq_one,one_smul]
    have hi : (∫ x, (F x).re) = I.re := by
      unfold I; rw [moment_zero]; exact Complex.reCLM.integral_comp_comm (int_cont hF.cont)
    rw [integral_add (int_cont (hc.norm.div_const _)) (int_cont continuous_const),integral_div,h1,hi] at h
    change I.re ≤ a+2*(a/8) at h
    linarith
  let H := fun t => (I-F t)*((2:ℂ)⁻¹)
  have hH : Lower H := ((Lower.const I).sub hF).mul (Lower.const _)
  have h0 : moment H 0 = 0 := by
    have h1 : (∫ _ : T, I) = I := by rw [volume_haar,integral_const,measureReal_univ_eq_one,one_smul]
    rw [moment_zero]; unfold H
    rw [integral_mul_const,integral_sub (int_cont continuous_const) (int_cont hF.cont),h1,
      ← moment_zero,show moment F 0 = I by rfl,sub_self,zero_mul]
  have hnorm (x : T) : ‖Complex.exp (H x)‖^2 = Real.exp (I.re-(F x).re) := by
    rw [Complex.norm_exp,sq,← Real.exp_add]
    congr 1
    unfold H
    rw [← div_eq_mul_inv,Complex.div_ofNat_re,Complex.sub_re]; ring
  refine ⟨H,hH,h0,?_,?_⟩
  · intro x
    rw [hnorm]
    apply exp_bound ha0.le hs
    linarith [(hf x).1,div_nonneg (norm_nonneg (U x)) ht.le]
  · intro x
    rw [norm_mul,mul_pow,hnorm,sq ‖U x‖,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have h : ‖U x‖/τ ≤ Real.exp ((F x).re-I.re) := by
      refine le_trans ?_ (Real.add_one_le_exp _)
      change a ≤ 1/4 at hs
      linarith [(hf x).1]
    rw [div_le_iff₀ ht] at h
    rw [← neg_sub,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)]
    exact h

theorem factor {U : T → ℂ} (hc : Continuous U) {τ : ℝ} (ht : 0 < τ)
    (ha : 0 < l1 U) (hs : l1 U/τ ≤ 1/4) :
    ∃ D : T → ℂ, Continuous D ∧ moment D 0 = 1 ∧ (∀ j < 0, moment D j = 0) ∧
      (∀ S : Finset ℤ, (∀ k ∈ S, 0 < k) → ∑ k ∈ S, (moment D k).re^2 ≤ 2*(l1 U/τ)) ∧
      l2 (fun t => D t*U t)^2 ≤ τ*l1 U := by
  obtain ⟨H,hH,h0,hb,hu⟩ := outer_aux hc ht ha hs
  let D := fun t => Complex.exp (H t)
  have hd : Continuous D := hH.cont.cexp
  have hm : moment D 0 = 1 := by rw [mean_exp hH,h0,Complex.exp_zero]
  refine ⟨D,hd,hm,hH.exp_vanish,positive_coeff hd hm ?_,?_⟩
  · rw [l2_sq]
    have h := integral_mono (int_cont (hd.norm.pow 2)) (int_cont continuous_const) hb
    rwa [volume_haar,integral_const,measureReal_univ_eq_one,one_smul,← volume_haar] at h
  · rw [l2_sq,l1,← integral_const_mul]
    exact integral_mono (int_cont ((hd.mul hc).norm.pow 2)) (int_cont (continuous_const.mul hc.norm)) hu

theorem mean_bound {D : T → ℂ} (j : ℤ) : |(moment D j).re| ≤ l1 D := by
  refine (Complex.abs_re_le_norm _).trans ((norm_integral_le_integral_norm _).trans_eq ?_)
  simp only [norm_mul,char_norm,mul_one,l1]

theorem product_coeff {D : T → ℂ} (hd : Continuous D) (S : Finset ℤ) (v : ℤ → ℝ) (a : ℤ) :
    (moment (fun t => D t*poly S (fun k => (v k:ℂ)) t) (-a)).re =
      ∑ k ∈ S, v k * (moment D (k-a)).re := by
  have he (t : T) : D t*poly S (fun k => (v k:ℂ)) t*fourier (-a) t =
      ∑ k ∈ S, (v k:ℂ)*(D t*fourier (k-a) t) := by
    simp only [poly,mul_sum,sum_mul,sub_eq_add_neg,fourier_add]
    exact sum_congr rfl fun k _ => by ring
  unfold moment
  simp_rw [he]
  rw [integral_finset_sum _ (fun k _ => int_cont (continuous_const.mul (hd.mul (fourier (k-a)).continuous)))]
  simp only [integral_const_mul,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero]

theorem moment_conj (D : T → ℂ) (k : ℤ) :
    (moment (fun t => conj (D t)) k).re = (moment D (-k)).re := by
  rw [← Complex.conj_re (moment D (-k)),moment,moment,← integral_conj]
  simp only [map_mul,fourier_neg,starRingEnd_apply,star_star]

end PhaseRecovery.Outer
#print axioms PhaseRecovery.Outer.mean_exp
#print axioms PhaseRecovery.Outer.real_bessel
#print axioms PhaseRecovery.Outer.outer_aux
#print axioms PhaseRecovery.Outer.factor
