import Pilot.PhaseRecovery.Lower
import Pilot.PhaseRecovery.ClipFourier

open MeasureTheory AddCircle Finset
open scoped ComplexConjugate
noncomputable section
namespace PhaseRecovery.Fejer
open Torus Clip Littlewood

def band (n : ℕ) := (range n).image (fun k : ℕ => (k:ℤ))

def kernel (n : ℕ) (x : T) : ℝ := ‖chars (band n) x‖^2 / n

theorem band_card (n : ℕ) : (band n).card = n := by
  rw [band,card_image_of_injective _ Nat.cast_injective,card_range]

theorem nonneg (n : ℕ) (x : T) : 0 ≤ kernel n x := by unfold kernel; positivity

theorem cont (n : ℕ) : Continuous (kernel n) := by
  have hc : Continuous (chars (band n)) := continuous_finset_sum _ (fun j _ => (fourier j).continuous)
  exact (hc.norm.pow 2).div_const _

theorem mass {n : ℕ} (hn : 0 < n) : (∫ x, kernel n x) = 1 := by
  unfold kernel
  have he : chars (band n) = poly (band n) (fun _ => 1) := by funext x; simp [chars,poly]
  rw [he,integral_div,parseval]
  simp [band_card,hn.ne']

theorem one_pow (n : ℕ) (t : T) : fourier (n:ℤ) t = (fourier 1 t)^n := by
  induction n with
  | zero => rw [Nat.cast_zero,fourier_zero,pow_zero]
  | succ n ih => rw [Nat.cast_succ,fourier_add,ih,pow_succ]

theorem geometric (n : ℕ) (t : T) :
    chars (band n) t * (fourier 1 t - 1) = fourier (n:ℤ) t - 1 := by
  unfold chars band
  rw [sum_image (Nat.cast_injective (R := ℤ)).injOn]
  simp_rw [one_pow]
  exact geom_sum_mul _ _

theorem away (n : ℕ) (t : T) : kernel n t * ‖fourier 1 t - 1‖^2 ≤ 4/n := by
  rw [kernel,div_mul_eq_mul_div,← mul_pow,← norm_mul,geometric]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have h := norm_sub_le (fourier (n:ℤ) t) 1
  rw [char_norm,norm_one] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (by norm_num)

set_option maxHeartbeats 800000 in
theorem weight {f : T → ℂ} (hf : Continuous f) {δ : ℝ} (hd : 0 < δ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ x y : T, ‖f (x-y)-f x‖ ≤ δ + c*‖fourier 1 y-1‖^2 := by
  let A := {p : T × T | δ ≤ ‖f (p.1-p.2)-f p.1‖}
  let q := fun p : T × T => ‖fourier 1 p.2 - 1‖^2
  have hc : Continuous q := ((((fourier 1).continuous.comp continuous_snd).sub continuous_const).norm.pow 2)
  have hk : IsCompact A := (isClosed_le continuous_const (((hf.comp (continuous_fst.sub continuous_snd)).sub
    (hf.comp continuous_fst)).norm)).isCompact
  by_cases hA : A.Nonempty
  · obtain ⟨p,hp,hmin⟩ := hk.exists_isMinOn hA hc.continuousOn
    have hq : 0 < q p := by
      have hn : fourier 1 p.2 - 1 ≠ 0 := by
        intro he
        have he' := sub_eq_zero.mp he
        have hz : p.2 = 0 := by
          apply AddCircle.injective_toCircle one_ne_zero
          apply Subtype.ext
          have h0 : (↑(@AddCircle.toCircle (1:ℝ) 0) : ℂ) = 1 := fourier_zero' (x := (0 : T))
          have h1 : (↑(AddCircle.toCircle p.2) : ℂ) = 1 := by
            simpa only [fourier_apply,one_smul] using he'
          exact h1.trans h0.symm
        change δ ≤ ‖f (p.1-p.2)-f p.1‖ at hp
        rw [hz,sub_zero,sub_self,norm_zero] at hp
        exact (not_le_of_gt hd) hp
      exact sq_pos_of_pos (norm_pos_iff.mpr hn)
    let M := ‖(⟨f,hf⟩ : C(T,ℂ))‖
    have hM (t : T) : ‖f t‖ ≤ M := ContinuousMap.norm_coe_le_norm (⟨f,hf⟩ : C(T,ℂ)) t
    have hM0 : 0 ≤ M := norm_nonneg _
    refine ⟨2*M/q p,by positivity,fun x y => ?_⟩
    by_cases hh : (x,y) ∈ A
    · have hb := (norm_sub_le (f (x-y)) (f x)).trans (add_le_add (hM _) (hM _))
      have hh' : q p ≤ ‖fourier 1 y - 1‖^2 := @hmin (x,y) hh
      have hm := mul_le_mul_of_nonneg_left hh' (show 0 ≤ 2*M/q p by positivity)
      rw [div_mul_cancel₀ _ hq.ne'] at hm
      linarith
    · change ¬ δ ≤ ‖f (x-y)-f x‖ at hh
      exact (lt_of_not_ge hh).le.trans (le_add_of_nonneg_right (by positivity))
  · refine ⟨0,le_rfl,fun x y => ?_⟩
    rw [zero_mul,add_zero]
    exact (lt_of_not_ge (fun h => hA ⟨(x,y),h⟩)).le

def smooth (n : ℕ) (f : T → ℂ) (x : T) : ℂ := ∫ y, (kernel n y : ℂ)*f (x-y)

theorem uniform {f : T → ℂ} (hf : Continuous f) {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ x, ‖smooth n f x - f x‖ < ε := by
  obtain ⟨c,hc,hb⟩ := weight hf (show 0 < ε/2 by positivity)
  obtain ⟨N,hN⟩ := exists_nat_gt (4*c/(ε/2))
  refine ⟨N,fun n hn x => ?_⟩
  have hN' : 4*c/(ε/2) < n := hN.trans_le (by exact_mod_cast hn)
  have hn' : (0:ℝ) < n := lt_of_le_of_lt (by positivity) hN'
  have hbound : c*(4/n) < ε/2 := by
    rw [← mul_div_assoc,div_lt_iff₀ hn']
    linarith only [(div_lt_iff₀ (by positivity : 0 < ε/2)).mp hN']
  have hf1 : Continuous (fun y => (kernel n y : ℂ)) := Complex.continuous_ofReal.comp (cont n)
  have hf2 : Continuous (fun y => f (x-y)) := hf.comp (continuous_const.sub continuous_id)
  have hconst : (∫ y, (kernel n y : ℂ)*f x) = f x := by
    rw [integral_mul_const,integral_complex_ofReal,mass (by exact_mod_cast hn' : 0 < n),Complex.ofReal_one,one_mul]
  have hdiff : smooth n f x - f x = ∫ y, (kernel n y : ℂ)*(f (x-y)-f x) := by
    simp only [mul_sub]
    rw [integral_sub (int_cont (hf1.mul hf2)) (int_cont (hf1.mul continuous_const)),hconst]
    rfl
  rw [hdiff]
  refine lt_of_le_of_lt (norm_integral_le_integral_norm _) ?_
  calc
    _ ≤ ∫ y, (kernel n y * (ε/2) + c*(4/n)) := by
      apply integral_mono (int_cont ((hf1.mul (hf2.sub continuous_const)).norm))
        (int_cont (((cont n).mul continuous_const).add continuous_const))
      intro y
      simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (nonneg n y)]
      linarith only [mul_le_mul_of_nonneg_left (hb x y) (nonneg n y),mul_le_mul_of_nonneg_left (away n y) hc]
    _ < ε := by
      rw [integral_add (int_cont ((cont n).mul continuous_const)) (int_cont continuous_const),integral_mul_const,
        mass (by exact_mod_cast hn' : 0 < n),volume_haar,integral_const,measureReal_univ_eq_one,one_smul]
      linarith

end PhaseRecovery.Fejer
#print axioms PhaseRecovery.Fejer.uniform