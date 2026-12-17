import Pilot.PhaseRecovery.Outer
import Mathlib.Analysis.Normed.Ring.InfiniteSum

open MeasureTheory AddCircle Finset
open scoped ComplexConjugate
noncomputable section
namespace PhaseRecovery.Outer

/-- Real coefficients evaluated at a complex point of the closed unit disk. -/
def valSeries (a : ℕ → ℝ) (z : ℂ) := ∑' n, (a n : ℂ)*z^n

theorem disk_sum {a : ℕ → ℝ} (ha : Summable a) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Summable (fun n => (a n:ℂ)*z^n) := by
  refine Summable.of_norm_bounded _ ha.norm (fun n => ?_)
  rw [norm_mul,Complex.norm_real,norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)

def cauchy (a b : ℕ → ℝ) (n : ℕ) := ∑ p ∈ antidiagonal n, a p.1 * b p.2

set_option maxHeartbeats 800000 in
theorem product_mass {a b : ℕ → ℝ} (ha : Summable a) (hb : Summable b) :
    Summable (cauchy a b) ∧ (∑' n, ‖cauchy a b n‖) ≤ (∑' n, ‖a n‖) * (∑' n, ‖b n‖) := by
  have hm : Summable (cauchy (fun i => ‖a i‖) (fun i => ‖b i‖)) := by
    unfold cauchy
    apply summable_sum_mul_antidiagonal_of_summable_mul
      (f := fun i => ‖a i‖) (g := fun i => ‖b i‖)
    exact Summable.mul_of_nonneg ha.norm hb.norm (fun i => norm_nonneg _) (fun i => norm_nonneg _)
  have hle (n : ℕ) : ‖cauchy a b n‖ ≤ cauchy (fun i => ‖a i‖) (fun i => ‖b i‖) n := by
    unfold cauchy
    simpa only [norm_mul] using norm_sum_le (antidiagonal n) (fun p : ℕ × ℕ => a p.1 * b p.2)
  have hs := Summable.of_norm_bounded _ hm hle
  refine ⟨hs, (hs.norm.tsum_le_tsum hle hm).trans_eq ?_⟩
  exact (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (f := fun i => ‖a i‖) (g := fun i => ‖b i‖) ha.norm.norm hb.norm.norm).symm

theorem product_val {a b : ℕ → ℝ} (ha : Summable a) (hb : Summable b) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    valSeries (cauchy a b) z = valSeries a z * valSeries b z := by
  unfold valSeries
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (disk_sum ha hz).norm (disk_sum hb hz).norm]
  refine tsum_congr fun n => ?_
  rw [cauchy,Complex.ofReal_sum,sum_mul]
  refine sum_congr rfl fun p hp => ?_
  rw [Complex.ofReal_mul,← mem_antidiagonal.mp hp,pow_add]
  ring

theorem power_series {a : ℕ → ℝ} (ha : Summable a) (k : ℕ) :
    ∃ b : ℕ → ℝ, Summable b ∧ (∑' n, ‖b n‖) ≤ (∑' n, ‖a n‖)^k ∧
      ∀ z : ℂ, ‖z‖ ≤ 1 → valSeries b z = valSeries a z ^ k := by
  induction k with
  | zero =>
    refine ⟨fun n => if n = 0 then 1 else 0, summable_of_ne_finset_zero (s := {0}) ?_,?_,?_⟩
    · intro n hn
      simp only [mem_singleton] at hn
      simp [hn]
    · rw [tsum_eq_single 0 (by intro n hn; simp [hn])]
      simp
    · intro z _
      rw [valSeries,tsum_eq_single 0 (by intro n hn; simp [hn])]
      simp
  | succ k ih =>
    obtain ⟨b,hb,hc,hv⟩ := ih
    obtain ⟨hs,hm⟩ := product_mass hb ha
    refine ⟨cauchy b a,hs,hm.trans ?_,?_⟩
    · rw [pow_succ]
      exact mul_le_mul_of_nonneg_right hc (tsum_nonneg fun _ => norm_nonneg _)
    · intro z hz
      rw [product_val hb ha hz,hv z hz,pow_succ]

set_option maxHeartbeats 1200000 in
theorem exponential_series {a : ℕ → ℝ} (ha : Summable a) :
    ∃ d : ℕ → ℝ, Summable d ∧ ∀ z : ℂ, ‖z‖ ≤ 1 → valSeries d z = Complex.exp (valSeries a z) := by
  choose b hb hc hv using power_series ha
  let c := fun (p : ℕ × ℕ) => b p.1 p.2 / (p.1.factorial:ℝ)
  have hcs : Summable (fun p => ‖c p‖) := by
    refine (summable_prod_of_nonneg (f := fun p => ‖c p‖) (fun p => norm_nonneg (c p))).mpr ⟨fun k => ?_,?_⟩
    · change Summable (fun n => ‖b k n / (k.factorial:ℝ)‖)
      exact ((hb k).div_const (k.factorial:ℝ)).norm
    · refine Summable.of_nonneg_of_le (fun k => tsum_nonneg fun n => norm_nonneg _) ?_
        (Real.summable_pow_div_factorial (∑' n, ‖a n‖))
      intro k
      simp only [c,norm_div,Real.norm_of_nonneg (Nat.cast_nonneg _),tsum_div_const]
      exact div_le_div_of_nonneg_right (hc k) (Nat.cast_nonneg _)
  have hs : Summable c := hcs.of_norm
  let d := fun n => ∑' k, c (k,n)
  refine ⟨d,hs.prod_symm.prod,?_⟩
  intro z hz
  let v := fun p : ℕ × ℕ => (c p : ℂ)*z^p.2
  have hvs : Summable v := by
    refine Summable.of_norm_bounded _ hcs fun p => ?_
    unfold v
    rw [norm_mul,Complex.norm_real,norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)
  have hrow (k : ℕ) : (∑' n, v (k,n)) = valSeries a z ^ k / (k.factorial : ℂ) := by
    rw [← hv k z hz,valSeries,← tsum_div_const]
    refine tsum_congr fun n => ?_
    simp only [v,c,Complex.ofReal_div,Complex.ofReal_natCast,div_mul_eq_mul_div]
  have hcol (n : ℕ) : (d n:ℂ) * z^n = ∑' k, v (k,n) := by
    simp only [d,Complex.ofReal_tsum,v,tsum_mul_right]
  unfold valSeries
  simp_rw [hcol]
  rw [Summable.tsum_comm (f := fun k n => v (k,n)) hvs]
  simp_rw [hrow]
  rw [Complex.exp_eq_exp_ℂ]
  exact (NormedSpace.expSeries_div_hasSum_exp ℂ (valSeries a z)).tsum_eq

end PhaseRecovery.Outer
#print axioms PhaseRecovery.Outer.exponential_series
