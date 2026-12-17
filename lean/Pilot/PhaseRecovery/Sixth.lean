import Pilot.PhaseRecovery.Block

open MeasureTheory AddCircle Finset
open scoped ComplexConjugate
noncomputable section
namespace PhaseRecovery.Moments
open Torus Clip Littlewood

variable {ι : Type*}

def waves (S : Finset ι) (a : ι → ℤ) (t : T) : ℂ := ∑ i ∈ S, fourier (a i) t

theorem waves_cont (S : Finset ι) (a : ι → ℤ) : Continuous (waves S a) :=
  continuous_finset_sum _ fun i _ => (fourier (a i)).continuous

theorem wave_pair (S : Finset ι) (a : ι → ℤ) (k : ℤ) :
    moment (waves S a) (-k) = ((S.filter (fun i => a i = k)).card : ℂ) := by
  simp only [moment,waves,sum_mul,← fourier_add]
  rw [integral_finset_sum _ (fun i _ => int_cont (fourier (a i + -k)).continuous)]
  simp only [char_integral,← sub_eq_add_neg,sub_eq_zero,← sum_filter,sum_const,nsmul_eq_mul,mul_one]

theorem wave_energy (S : Finset ι) (a : ι → ℤ) :
    (∫ t, ‖waves S a t‖^2) = ((∑ i ∈ S, (S.filter fun j => a j = a i).card : ℕ) : ℝ) := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal,Complex.ofReal_natCast,Nat.cast_sum]
  have he (t : T) : (↑(‖waves S a t‖^2) : ℂ) = ∑ i ∈ S, waves S a t * fourier (-(a i)) t := by
    rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,← mul_sum]
    congr 1
    simp only [waves,map_sum,fourier_neg]
  simp_rw [he]
  rw [integral_finset_sum _ (fun i _ => int_cont ((waves_cont S a).mul (fourier (-(a i))).continuous))]
  exact sum_congr rfl fun i _ => wave_pair S a (a i)

theorem cube (X : Finset ℤ) (t : T) : chars X t ^ 3 = waves (triples X) ts t := by
  rw [pow_succ,sq]
  simp only [chars,waves,triples,ts,sum_product, fourier_add,sum_mul,mul_sum,mul_assoc]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring

theorem sixth_count (X : Finset ℤ) :
    (∫ t, ‖chars X t‖^6) =
      ((∑ p ∈ triples X, ((triples X).filter fun q => ts q = ts p).card : ℕ) : ℝ) := by
  rw [← wave_energy (triples X) ts]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun t => ?_
  change ‖chars X t‖^6 = ‖waves (triples X) ts t‖^2
  rw [← cube,norm_pow,← pow_mul]

theorem sixth_energy (X : Finset ℤ) : (∫ t, ‖chars X t‖ ^ 6) = (tripleEnergy X:ℝ) := by
  have he : (∑ p ∈ triples X, ((triples X).filter fun q => ts q = ts p).card) = tripleEnergy X := by
    unfold tripleEnergy
    rw [card_filter,sum_product]
    refine sum_congr rfl fun p _ => ?_
    rw [card_filter]
    refine sum_congr rfl fun q _ => ?_
    by_cases h : ts q = ts p
    · simp [h]
    · simp [h,Ne.symm h]
  rw [sixth_count,he]

theorem sixth_exact (X : Finset ℤ) :
    (∫ t, ‖chars X t‖ ^ 6) + 9 * (X.card:ℝ)^2 = (M X:ℝ) + 6 * (X.card:ℝ)^3 + 4 * (X.card:ℝ) := by
  rw [sixth_energy]
  have he : tripleEnergy X + 9*X.card^2 = M X + 6*X.card^3 + 4*X.card := by
    rw [← tripleEnergy_partition,add_assoc,permutation_count]
    ring
  exact_mod_cast he

theorem sixth_bound (X : Finset ℤ) (hm : M X ≤ X.card^3) :
    (∫ t, ‖chars X t‖^6) ≤ 7 * (X.card:ℝ)^3 := by
  have hc : X.card ≤ X.card^2 := by nlinarith
  have h1 : (X.card:ℝ) ≤ (X.card:ℝ)^2 := by exact_mod_cast hc
  have h2 : (M X : ℝ) ≤ (X.card:ℝ)^3 := by exact_mod_cast hm
  linarith [sixth_exact X,sq_nonneg (X.card:ℝ)]

end PhaseRecovery.Moments
#print axioms PhaseRecovery.Moments.sixth_exact
#print axioms PhaseRecovery.Moments.sixth_bound