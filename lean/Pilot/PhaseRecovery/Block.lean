import Pilot.PhaseRecovery.Majorant
import Pilot.PhaseRecovery.ClipNorm

open MeasureTheory AddCircle Finset
open scoped ComplexConjugate
noncomputable section
namespace PhaseRecovery.Littlewood
open Torus Clip

def avg (B : Finset ℤ) (t : T) : ℂ := chars B t / B.card

def pair (f : T → ℂ) (W : Finset ℤ) : ℂ := ∫ t, f t * conj (chars W t)

theorem chars_poly (A : Finset ℤ) : chars A = poly A (fun _ => 1) := by
  funext t; simp only [chars,poly,one_mul]

theorem chars_cont (A : Finset ℤ) : Continuous (chars A) := by
  rw [chars_poly]; exact continuous_poly _ _

theorem avg_cont (A : Finset ℤ) : Continuous (avg A) := (chars_cont A).div_const _

theorem chars_l2 (A : Finset ℤ) : l2 (chars A) = Real.sqrt A.card := by
  rw [chars_poly,l2_poly]; simp

theorem avg_l2 (A : Finset ℤ) : l2 (avg A) = Real.sqrt A.card / A.card := by
  rw [← chars_l2 A,← l2_div]
  simp only [l2,avg,norm_div,norm_neg]

theorem avg_le (A : Finset ℤ) (x : T) : ‖avg A x‖ ≤ 1 := by
  rw [avg,norm_div,Complex.norm_natCast]
  apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
  unfold chars
  refine (norm_sum_le _ _).trans_eq ?_
  simp [char_norm]

theorem pair_moments {f : T → ℂ} (hf : Continuous f) (W : Finset ℤ) :
    pair f W = ∑ k ∈ W, moment f (-k) := by
  simp only [pair,chars,map_sum,mul_sum,← fourier_neg,moment]
  exact integral_finset_sum _ fun k _ => int_cont (hf.mul (fourier (-k)).continuous)

theorem pair_add {f g : T → ℂ} (hf : Continuous f) (hg : Continuous g) (W : Finset ℤ) :
    pair (fun t => f t + g t) W = pair f W + pair g W := by
  rw [pair_moments (hf.add hg),pair_moments hf,pair_moments hg,← sum_add_distrib]
  exact sum_congr rfl fun k _ => moment_add hf hg _

theorem pair_avg {B W : Finset ℤ} (hb : B.Nonempty) (hs : B ⊆ W) : pair (avg B) W = 1 := by
  have hp : (B.card:ℂ) ≠ 0 := by exact_mod_cast (card_pos.mpr hb).ne'
  have he (k : ℤ) : moment (avg B) (-k) = if k ∈ B then (1 : ℂ) / B.card else 0 := by
    simp only [moment,avg,chars_poly,div_mul_eq_mul_div,integral_div,coeff]
    split <;> simp
  rw [pair_moments (avg_cont _)]
  simp only [he,← sum_filter]
  rw [filter_mem_eq_inter,inter_eq_right.mpr hs,sum_const,nsmul_eq_mul,mul_one_div,div_self hp]

theorem pair_cs {f : T → ℂ} (hf : Continuous f) (W : Finset ℤ) :
    ‖pair f W‖ ≤ l2 f * Real.sqrt W.card := by
  unfold pair
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [norm_mul,Complex.norm_conj]
  rw [← chars_l2]
  exact cauchy hf (chars_cont _)

theorem pair_test {f : T → ℂ} (hf : Continuous f) (hb : ∀ t, ‖f t‖ ≤ 2) (W : Finset ℤ) :
    (pair f W).re ≤ 2*l1 (chars W) := by
  refine (Complex.re_le_norm _).trans ((norm_integral_le_integral_norm _).trans ?_)
  simp only [norm_mul,Complex.norm_conj,l1]
  rw [← integral_const_mul]
  apply integral_mono (int_cont (hf.norm.mul (chars_cont _).norm)) (int_cont (continuous_const.mul (chars_cont _).norm))
  exact fun t => mul_le_mul_of_nonneg_right (hb t) (norm_nonneg _)

def err (B : Finset ℤ) (D : T → ℂ) (t : T) := avg B t * (Complex.exp (-D t) - 1)

theorem err_cont (B : Finset ℤ) {D : T → ℂ} (hd : Lower D) : Continuous (err B D) :=
  (avg_cont B).mul (hd.cont.neg.cexp.sub continuous_const)

theorem err_moment {D : T → ℂ} (hd : Lower D) {B : Finset ℤ} {k : ℤ}
    (hk : ∀ j ∈ B, j < k) : moment (err B D) (-k) = 0 := by
  let q := fun x => Complex.exp (-D x)-1
  have hq : Continuous q := hd.cont.neg.cexp.sub continuous_const
  have he (t : T) : err B D t * fourier (-k) t =
      (∑ j ∈ B, q t * fourier (j + -k) t) / B.card := by
    simp only [err,avg,chars,q,div_mul_eq_mul_div,sum_mul,fourier_add]
    congr 1
    exact sum_congr rfl fun j _ => by ring
  unfold moment
  simp_rw [he]
  rw [integral_div,integral_finset_sum _ (fun j _ => int_cont (hq.mul (fourier (j + -k)).continuous))]
  have hz : (∑ j ∈ B, ∫ t, q t * fourier (j + -k) t) = 0 :=
    sum_eq_zero fun j hj => hd.exp_error _ (by have := hk j hj; omega)
  rw [hz,zero_div]

theorem err_l2 (B : Finset ℤ) {D : T → ℂ} (hd : Lower D) (hr : ∀ t, 0 ≤ (D t).re) :
    l2 (err B D) ≤ l2 D := by
  apply Real.sqrt_le_sqrt
  apply integral_mono (int_cont ((err_cont B hd).norm.pow 2)) (int_cont (hd.cont.norm.pow 2))
  intro t
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [err,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (avg_le B t)).trans (exp_diff_bound _ (hr t))

theorem block_gain {B P W : Finset ℤ} (hb : B.Nonempty) (hB : B ⊆ W) (hp : P ⊆ W)
    (hord : ∀ k ∈ W, k ∉ P → ∀ b ∈ B, b < k) {D : T → ℂ} (hd : Lower D)
    (hr : ∀ t, 0 ≤ (D t).re) (hsmall : l2 D * Real.sqrt P.card ≤ 1/2) :
    1/2 ≤ (pair (fun t => avg B t * Complex.exp (-D t)) W).re := by
  have hc := err_cont B hd
  have hpw : pair (err B D) W = pair (err B D) P := by
    rw [pair_moments hc,pair_moments hc]
    exact (sum_subset hp fun k hk hn => err_moment hd (hord k hk hn)).symm
  have hu : ‖pair (err B D) P‖ ≤ 1/2 := (pair_cs hc P).trans
    ((mul_le_mul_of_nonneg_right (err_l2 B hd hr) (Real.sqrt_nonneg _)).trans hsmall)
  have he : (fun t => avg B t * Complex.exp (-D t)) = (fun t => avg B t + err B D t) := by
    funext t; unfold err; ring
  rw [he,pair_add (avg_cont _) hc,pair_avg hb hB,hpw,Complex.add_re,Complex.one_re]
  linarith [neg_le_abs (pair (err B D) P).re,Complex.abs_re_le_norm (pair (err B D) P)]

end PhaseRecovery.Littlewood
#print axioms PhaseRecovery.Littlewood.block_gain
