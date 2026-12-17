import Pilot.PhaseRecovery.FactorBound
import Pilot.PhaseRecovery.Zeros

open Finset MeasureTheory AddCircle
noncomputable section
namespace PhaseRecovery.Laurent
open Torus

def wave (P : Poly) := poly P.support (fun j => (P j:ℂ))

def mahler (P : Poly) : ℝ := Real.exp (∫ t : T, Real.log ‖wave P t‖)

def Nonreciprocal (P : Poly) : Prop := ¬ ∃ i : ℤ, rev P = mono i 1 * P ∨ rev P = -(mono i 1 * P)

theorem wave_mul (P Q : Poly) (t : T) : wave (P*Q) t = wave P t * wave Q t := by
  let S := (P*Q).support ∪ (P.support ×ˢ Q.support).image (fun a => a.1+a.2)
  have he : wave (P*Q) t = ∑ k ∈ S, ((P*Q) k : ℂ) * fourier k t := by
    refine sum_subset (show (P*Q).support ⊆ S from subset_union_left) fun k _ hk => ?_
    dsimp only
    rw [not_ne_iff.mp (mt Finsupp.mem_support_iff.mpr hk),Int.cast_zero,zero_mul]
  rw [he]
  simp only [AddMonoidAlgebra.mul_apply,Finsupp.sum,Int.cast_sum,sum_mul]
  rw [sum_comm]
  unfold wave poly
  rw [sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hk : i+j ∈ S := mem_union_right _ (mem_image.mpr ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,rfl⟩)
  simp only [apply_ite (Int.cast : ℤ → ℂ),Int.cast_zero,ite_mul,zero_mul,sum_ite_eq,if_pos hk,
    Int.cast_mul,fourier_add]
  ring

theorem wave_one (t : T) : wave 1 t = 1 := by
  have he : (1:Poly).support = {0} := by
    ext i; rw [Finsupp.mem_support_iff]; change mono 0 1 i ≠ 0 ↔ _; by_cases hi : i = 0 <;> simp [mono_apply,hi,eq_comm]
  rw [wave,poly,he,sum_singleton,show (1:Poly) 0 = 1 by change mono 0 1 0 = 1; simp [mono_apply]]
  simp

theorem wave_product {ι : Type*} (I : Finset ι) (P : ι → Poly) (t : T) :
    wave (∏ i ∈ I, P i) t = ∏ i ∈ I, wave (P i) t := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [wave_one]
  | @insert i I hi ih => rw [prod_insert hi,prod_insert hi,wave_mul,ih]

theorem wave_binary (X : Finset ℤ) : (∫ t : T, ‖wave (binary X) t‖^2) = X.card := by
  rw [wave,parseval,binary_support]
  calc
    _ = ∑ _i ∈ X, (1:ℝ) := sum_congr rfl fun i hi => by simp [binary_apply,hi]
    _ = _ := by simp

theorem wave_ae (X : Finset ℤ) (hx : X.Nonempty) : ∀ᵐ t : T, wave (binary X) t ≠ 0 := by
  obtain ⟨x,hx⟩ := hx
  unfold wave
  rw [binary_support]
  simpa only [add_zero] using Orbit.ae_shift_ne X (fun j => (binary X j:ℂ))
    ⟨x,hx,by simp [binary_apply,hx]⟩ 0

theorem log_integrable (P : Poly) (h : 1 < mahler P) : Integrable (fun t : T => Real.log ‖wave P t‖) := by
  by_contra hn
  rw [mahler,integral_undef hn,Real.exp_zero] at h
  exact (lt_irrefl _) h

theorem log_binary_bound (X : Finset ℤ) (hx : X.Nonempty)
    (h : Integrable (fun t : T => Real.log ‖wave (binary X) t‖)) :
    2*(∫ t : T, Real.log ‖wave (binary X) t‖) ≤ Real.log X.card := by
  let n : ℝ := X.card
  have hn : 0 < n := Nat.cast_pos.mpr (card_pos.mpr hx)
  have hc : Continuous (wave (binary X)) := continuous_poly _ _
  have hi : Integrable (fun t : T => ‖wave (binary X) t‖^2) :=
    (hc.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ht (c : ℝ) : (∫ _t : T, c) = c := by
    rw [volume_haar,integral_const,measureReal_univ_eq_one,one_smul]
  have hpt : ∀ᵐ t : T, 2*Real.log ‖wave (binary X) t‖ ≤
      ‖wave (binary X) t‖^2/n - 1 + Real.log n := by
    filter_upwards [wave_ae X hx] with t ht'
    have ht0 := norm_pos_iff.mpr ht'
    have hl := Real.log_le_sub_one_of_pos (div_pos (pow_pos ht0 2) hn)
    rw [Real.log_div (pow_ne_zero _ ht0.ne') hn.ne',Real.log_pow,Nat.cast_ofNat] at hl
    linarith only [hl]
  have h1 := hi.div_const n
  have h2 : Integrable (fun t : T => ‖wave (binary X) t‖^2/n - 1) := h1.sub (integrable_const (1:ℝ))
  have hr := integral_mono_ae (h.const_mul 2) (h2.add (integrable_const (Real.log n))) hpt
  change (∫ t : T, 2*Real.log ‖wave (binary X) t‖) ≤ (∫ t : T, ‖wave (binary X) t‖^2/n - 1 + Real.log n) at hr
  rw [integral_const_mul,integral_add h2 (integrable_const _),integral_sub h1 (integrable_const _),
    integral_div,wave_binary,ht,ht] at hr
  change _ ≤ n / n - 1 + Real.log n at hr
  rw [div_self hn.ne',sub_self,zero_add] at hr
  exact hr

theorem factor_log_sum {ι : Type*} (X : Finset ℤ) (hx : X.Nonempty) (I : Finset ι) (P : ι → Poly)
    (hz : binary X = ∏ i ∈ I, P i) (hm : ∀ i ∈ I, 1 < mahler (P i)) :
    2*(∑ i ∈ I, Real.log (mahler (P i))) ≤ Real.log X.card := by
  have hi (i) (h : i ∈ I) := log_integrable (P i) (hm i h)
  have he : (fun t : T => Real.log ‖wave (binary X) t‖) =ᵐ[volume]
      fun t => ∑ i ∈ I, Real.log ‖wave (P i) t‖ := by
    filter_upwards [wave_ae X hx] with t ht
    rw [hz,wave_product] at ht ⊢
    rw [norm_prod,Real.log_prod]
    exact fun i h => norm_ne_zero_iff.mpr (prod_ne_zero_iff.mp ht i h)
  have hint := (integrable_finset_sum I hi).congr he.symm
  have h := log_binary_bound X hx hint
  rw [integral_congr_ae he,integral_finset_sum _ hi] at h
  simpa only [mahler,Real.log_exp] using h

theorem smyth_count {ι : Type*} (θ : ℝ) (hθ : 1 < θ)
    (smyth : ∀ P : Poly, Nonreciprocal P → θ ≤ mahler P)
    (X : Finset ℤ) (hx : X.Nonempty) (I : Finset ι) (P : ι → Poly)
    (hz : binary X = ∏ i ∈ I, P i) (hp : ∀ i ∈ I, Nonreciprocal (P i)) :
    (I.card:ℝ) ≤ Real.log X.card / (2*Real.log θ) := by
  have hh (i) (hi : i ∈ I) := smyth _ (hp i hi)
  have h := factor_log_sum X hx I P hz fun i hi => hθ.trans_le (hh i hi)
  have hs := sum_le_sum (s := I) fun i hi => Real.log_le_log (by linarith : 0 < θ) (hh i hi)
  rw [sum_const,nsmul_eq_mul] at hs
  rw [le_div_iff₀ (mul_pos (by norm_num) (Real.log_pos hθ))]
  linarith only [hs,h]

end PhaseRecovery.Laurent
#print axioms PhaseRecovery.Laurent.factor_log_sum
#print axioms PhaseRecovery.Laurent.smyth_count
