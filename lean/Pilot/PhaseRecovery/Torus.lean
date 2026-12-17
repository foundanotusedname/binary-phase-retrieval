import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring

open MeasureTheory AddCircle Finset
open scoped ComplexConjugate
noncomputable section
namespace PhaseRecovery.Torus

abbrev T := AddCircle (1 : ℝ)

def poly (S : Finset ℤ) (a : ℤ → ℂ) (t : T) : ℂ := ∑ j ∈ S, a j * fourier j t

theorem volume_haar : (volume : Measure T) = haarAddCircle := by
  simpa using (volume_eq_smul_haarAddCircle (T := (1 : ℝ)))

theorem char_norm (j : ℤ) (t : T) : ‖fourier j t‖ = 1 := by
  rw [fourier_apply]; exact Circle.norm_coe _

theorem char_sub (j : ℤ) (x y : T) :
    fourier j (x-y) = fourier j x * fourier (-j) y := by
  simp only [fourier_apply,smul_add,smul_neg,neg_smul,sub_eq_add_neg,AddCircle.toCircle_add,Circle.coe_mul]

theorem char_integral (j : ℤ) : (∫ t : T, fourier j t) = if j=0 then 1 else 0 := by
  rw [volume_haar]
  by_cases hj : j=0
  · subst j
    simp only [fourier_zero,if_true,integral_const,measureReal_univ_eq_one,one_smul]
  rw [if_neg hj]
  exact integral_eq_zero_of_add_right_eq_neg (fourier_add_half_inv_index hj (by norm_num : (0:ℝ)<1))

theorem continuous_poly (S : Finset ℤ) (a : ℤ → ℂ) : Continuous (poly S a) := by
  unfold poly
  exact continuous_finset_sum _ fun j _ => continuous_const.mul (fourier j).continuous

theorem coeff (S : Finset ℤ) (a : ℤ → ℂ) (k : ℤ) :
    (∫ t : T, poly S a t * fourier (-k) t) = if k ∈ S then a k else 0 := by
  simp only [poly,sum_mul,mul_assoc,← fourier_add]
  rw [integral_finset_sum _ (fun j _ => (continuous_const.mul (fourier (j + -k)).continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  simp only [integral_const_mul,char_integral,← sub_eq_add_neg,sub_eq_zero,mul_ite,mul_one,mul_zero,sum_ite_eq']

theorem integral_pair (S : Finset ℤ) (a b : ℤ → ℂ) :
    (∫ t : T, poly S a t * conj (poly S b t)) = ∑ k ∈ S, a k * conj (b k) := by
  have he (t : T) : poly S a t * conj (poly S b t) =
      ∑ k ∈ S, poly S a t * fourier (-k) t * conj (b k) := by
    unfold poly
    rw [map_sum,mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [map_mul, fourier_neg]; ring
  simp_rw [he]
  rw [integral_finset_sum _ (fun k _ => (((continuous_poly S a).mul (fourier (-k)).continuous).mul continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  exact sum_congr rfl fun k hk => by rw [integral_mul_const,coeff,if_pos hk]

theorem parseval (S : Finset ℤ) (a : ℤ → ℂ) :
    (∫ t : T, ‖poly S a t‖ ^ 2) = ∑ k ∈ S, ‖a k‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal,Complex.ofReal_sum]
  simpa only [Complex.mul_conj,Complex.normSq_eq_norm_sq] using integral_pair S a a

theorem convolution (S : Finset ℤ) (a b : ℤ → ℂ) (x : T) :
    (∫ y : T, poly S a y * poly S b (x-y)) = poly S (fun k => a k * b k) x := by
  have he (y : T) : poly S a y * poly S b (x-y) =
      ∑ k ∈ S, poly S a y * fourier (-k) y * (b k * fourier k x) := by
    unfold poly
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [char_sub]; ring
  simp_rw [he]
  rw [integral_finset_sum _ (fun k _ => (((continuous_poly S a).mul (fourier (-k)).continuous).mul continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  unfold poly at *
  refine sum_congr rfl fun k hk => ?_
  rw [integral_mul_const]
  have hh := coeff S a k
  rw [if_pos hk] at hh
  unfold poly at hh
  rw [hh,mul_assoc]

def l1 (f : T → ℂ) : ℝ := ∫ x, ‖f x‖

def l2 (f : T → ℂ) : ℝ := Real.sqrt (∫ x, ‖f x‖ ^ 2)

theorem convolution_l1 (S : Finset ℤ) (a b : ℤ → ℂ) :
    l1 (poly S (fun j => a j*b j)) ≤ l1 (poly S a) * l1 (poly S b) := by
  let F : T → T → ℝ := fun x y => ‖poly S a y‖ * ‖poly S b (x-y)‖
  have hc : Continuous (Function.uncurry F) :=
    ((continuous_poly S a).comp continuous_snd).norm.mul
      ((continuous_poly S b).comp (continuous_fst.sub continuous_snd)).norm
  have hi : Integrable (Function.uncurry F) (volume.prod volume) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc
    _ ≤ ∫ x, ∫ y, F x y := by
      apply integral_mono ((continuous_poly _ _).norm.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) hi.integral_prod_left
      intro x
      change ‖poly S (fun j => a j * b j) x‖ ≤ ∫ y, F x y
      rw [← convolution S a b x]
      simpa only [norm_mul] using norm_integral_le_integral_norm
        (μ := volume) (fun y => poly S a y * poly S b (x-y))
    _ = ∫ y, ∫ x, F x y := integral_integral_swap hi
    _ = _ := by
      have he (y : T) : (∫ x, F x y) = ‖poly S a y‖ * l1 (poly S b) := by
        unfold F l1
        rw [integral_const_mul,integral_sub_right_eq_self (fun t => ‖poly S b t‖) y]
      simp_rw [he]
      rw [integral_mul_const]; rfl

theorem square_l1 (S : Finset ℤ) (a : ℤ → ℂ) :
    l1 (poly S (fun j => a j ^ 2)) ≤ l1 (poly S a) ^ 2 := by
  simpa only [sq] using convolution_l1 S a a

theorem cauchy {f g : T → ℂ} (hf : Continuous f) (hg : Continuous g) :
    (∫ t, ‖f t‖ * ‖g t‖) ≤ l2 f * l2 g := by
  have ht := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := (volume : Measure T))
    (f := fun t => ‖f t‖) (g := fun t => ‖g t‖) Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall fun _ => norm_nonneg _) (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    (hf.norm.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hg.norm.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  simpa only [l2,Real.sqrt_eq_rpow,Real.rpow_two] using ht

theorem l1_le_l2 {f : T → ℂ} (hf : Continuous f) : l1 f ≤ l2 f := by
  have he : l2 (fun _ => (1:ℂ)) = 1 := by
    unfold l2
    rw [volume_haar]
    simp [integral_const, measureReal_univ_eq_one]
  have hc := cauchy hf (continuous_const (y := (1:ℂ)))
  simpa only [l1,he,norm_one,mul_one] using hc

theorem l2_sq (f : T → ℂ) : (l2 f)^2 = ∫ x, ‖f x‖^2 :=
  Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

theorem l2_poly (S : Finset ℤ) (a : ℤ → ℂ) :
    l2 (poly S a) = Real.sqrt (∑ k ∈ S, ‖a k‖ ^ 2) := by rw [l2,parseval]

theorem l1_triangle {f g : T → ℂ} (hf : Continuous f) (hg : Continuous g) :
    l1 (fun x => f x + g x) ≤ l1 f + l1 g := by
  have fi : Integrable (fun x => ‖f x‖) := hf.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have gi : Integrable (fun x => ‖g x‖) := hg.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold l1
  rw [← integral_add fi gi]
  exact integral_mono ((hf.add hg).norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) (fi.add gi) (fun x => norm_add_le _ _)

theorem l2_triangle {f g : T → ℂ} (hf : Continuous f) (hg : Continuous g) :
    l2 (fun x => f x + g x) ≤ l2 f + l2 g := by
  have hi {q : T → ℝ} (hq : Continuous q) : Integrable q :=
    hq.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  apply (sq_le_sq₀ (show 0 ≤ l2 (fun x => f x + g x) from Real.sqrt_nonneg _) (show 0 ≤ l2 f + l2 g from add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
  rw [
    l2_sq,add_sq,l2_sq,l2_sq]
  calc
    _ ≤ ∫ x, (‖f x‖^2 + 2*(‖f x‖*‖g x‖) + ‖g x‖^2) := by
      apply integral_mono (hi ((hf.add hg).norm.pow 2)) (hi (((hf.norm.pow 2).add
        (continuous_const.mul (hf.norm.mul hg.norm))).add (hg.norm.pow 2)))
      intro x
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (f x) (g x)) 2).trans_eq (by ring)
    _ ≤ _ := by
      have h1 := hi (hf.norm.pow 2)
      have h2 := hi (hg.norm.pow 2)
      have h3 := hi ((continuous_const (y := (2:ℝ))).mul (hf.norm.mul hg.norm))
      have h13 : Integrable (fun x => ‖f x‖^2 + 2*(‖f x‖*‖g x‖)) := h1.add h3
      rw [integral_add h13 h2,integral_add h1 h3,integral_const_mul]
      linarith only [cauchy hf hg]

theorem poly_add (S : Finset ℤ) (a b : ℤ → ℂ) :
    poly S (fun j => a j + b j) = fun x => poly S a x + poly S b x := by
  funext x
  simp only [poly,add_mul,sum_add_distrib]

theorem diag_bound (S : Finset ℤ) (a b : ℤ → ℂ) {η : ℝ} (hη : 0 ≤ η)
    (he : ∀ j ∈ S, ‖a j‖ ≤ η) :
    l2 (poly S (fun j => a j * b j)) ≤ η * l2 (poly S b) := by
  apply (sq_le_sq₀ (show 0 ≤ l2 (poly S (fun j => a j * b j)) from Real.sqrt_nonneg _)
    (show 0 ≤ η * l2 (poly S b) from mul_nonneg hη (Real.sqrt_nonneg _))).mp
  rw [mul_pow,l2_sq,l2_sq,parseval,parseval,mul_sum]
  refine sum_le_sum fun j hj => ?_
  rw [norm_mul,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (he j hj) 2) (sq_nonneg _)

/-- Coefficientwise squaring, with one bound for all frequencies. -/
theorem square_approx (S : Finset ℤ) (u v : ℤ → ℂ) {η : ℝ} (hη : 0 ≤ η)
    (he : ∀ j ∈ S, ‖u j - v j‖ ≤ η) :
    l1 (poly S (fun j => u j ^ 2)) ≤ l1 (poly S v) ^ 2 + η * (l2 (poly S u) + l2 (poly S v)) := by
  let a := fun j => u j - v j
  let b := fun j => u j + v j
  have hab : (fun j => u j ^ 2) = (fun j => v j ^ 2 + a j * b j) := by
    funext j; unfold a b; ring
  have hb : l2 (poly S b) ≤ l2 (poly S u) + l2 (poly S v) := by
    unfold b
    rw [poly_add]
    exact l2_triangle (continuous_poly _ _) (continuous_poly _ _)
  rw [hab,poly_add]
  refine (l1_triangle (continuous_poly _ _) (continuous_poly _ _)).trans ?_
  exact add_le_add (square_l1 S v) ((l1_le_l2 (continuous_poly _ _)).trans
    ((diag_bound S a b hη he).trans (mul_le_mul_of_nonneg_left hb hη)))

end PhaseRecovery.Torus
#print axioms PhaseRecovery.Torus.parseval
#print axioms PhaseRecovery.Torus.square_l1
#print axioms PhaseRecovery.Torus.cauchy
#print axioms PhaseRecovery.Torus.l2_triangle
#print axioms PhaseRecovery.Torus.square_approx