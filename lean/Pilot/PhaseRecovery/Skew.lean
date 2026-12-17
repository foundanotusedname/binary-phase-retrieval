import Pilot.PhaseRecovery.Holder
import Mathlib.Tactic.LinearCombination

open Finset MeasureTheory Real Filter
open scoped ComplexConjugate
noncomputable section
namespace PhaseRecovery.Coherence
open Torus Clip Littlewood Orbit

theorem power_spectrum (X : Finset ℤ) (t : T) :
    chars X t * conj (chars X t) = ∑ d ∈ supp X, (C X d : ℂ)*fourier d t := by
  let f := fun p : ℤ × ℤ => p.2-p.1
  have he : chars X t * conj (chars X t) = ∑ p ∈ X ×ˢ X, fourier (f p) t := by
    rw [chars,map_sum,mul_sum,sum_product]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_mul]
    exact sum_congr rfl fun j _ => by simp only [f,sub_eq_add_neg,fourier_add,fourier_neg]
  have hm : ∀ p ∈ X ×ˢ X, f p ∈ supp X := fun p hp => mem_image.mpr ⟨p,hp,rfl⟩
  rw [he,← sum_fiberwise_of_maps_to hm]
  refine sum_congr rfl fun d _ => ?_
  have h := sum_congr (s₁ := (X ×ˢ X).filter fun p => f p = d) rfl
    (fun p hp => congrArg (fun k => fourier k t) (mem_filter.mp hp).2)
  rw [h,sum_const,nsmul_eq_mul]
  unfold f
  rw [mixed_edges]; rfl

theorem power_eq (X Y : Finset ℤ) (hc : C X = C Y) (t : T) :
    chars X t * conj (chars X t) = chars Y t * conj (chars Y t) := by
  have hs : supp X = supp Y := by ext d; rw [diff_mem_iff,diff_mem_iff,hc]
  rw [power_spectrum,power_spectrum,hs,hc]

theorem modulus_eq (X Y : Finset ℤ) (hc : C X = C Y) (t : T) : ‖chars Y t‖ = ‖chars X t‖ := by
  have h := congrArg norm (power_eq X Y hc t)
  simp only [norm_mul,Complex.norm_conj] at h
  nlinarith [norm_nonneg (chars X t),norm_nonneg (chars Y t)]

def signCoeff (X Y : Finset ℤ) (w : ℤ) : ℂ := (u X Y w : ℂ)

theorem sign_poly (X Y : Finset ℤ) (t : T) :
    poly (W X Y) (signCoeff X Y) t = chars X t - chars Y t := by
  rw [← U_chars]
  unfold poly U
  refine sum_subset (W_sub X Y) fun j _ hj => ?_
  have hz := u_norm X Y j
  rw [if_neg hj,norm_eq_zero] at hz
  simp only [signCoeff,hz,zero_mul]

theorem sign_witness (X Y : Finset ℤ) (hw : (W X Y).Nonempty) :
    ∃ w ∈ W X Y, signCoeff X Y w ≠ 0 := by
  obtain ⟨w,hw⟩ := hw
  exact ⟨w,hw,norm_ne_zero_iff.mp (by rw [signCoeff,u_norm,if_pos hw]; norm_num)⟩

theorem phase_identity (X Y : Finset ℤ) (hc : C X = C Y) (x : T)
    (hne : poly (W X Y) (signCoeff X Y) x ≠ 0) :
    chars Y x = phi (W X Y) (signCoeff X Y) x * conj (chars X x) := by
  have hz : conj (poly (W X Y) (signCoeff X Y) x) ≠ 0 := by simpa using hne
  rw [phi,phase,← neg_div,div_mul_eq_mul_div,eq_div_iff hz,sign_poly,map_sub]
  linear_combination power_eq X Y hc x

def skew (X Y : Finset ℤ) (h t : T) : ℂ :=
  chars Y (t+h) * conj (chars X t) - chars Y t * conj (chars X (t+h))

theorem skew_cont (X Y : Finset ℤ) (h : T) : Continuous (skew X Y h) := by
  have hx := chars_cont X
  have hy := chars_cont Y
  have hd : Continuous (fun t : T => t+h) := continuous_id.add continuous_const
  exact ((hy.comp hd).mul (continuous_star.comp hx)).sub (hy.mul (continuous_star.comp (hx.comp hd)))

theorem skew_upper (X Y : Finset ℤ) (hc : C X = C Y) (hx : X.Nonempty) (hw : (W X Y).Nonempty)
    (h : T) (hb : ∀ w ∈ W X Y, ‖w • h‖ ≤ 1/262144) (hm : M X ≤ X.card^3) :
    (∫ t, ‖skew X Y h t‖^2) ≤ 11*(X.card:ℝ)^2/24 := by
  have hu := sign_witness X Y hw
  refine le_trans (le_of_eq (integral_congr_ae ?_)) (cost_bound X _ hx hw _ hu h hb hm)
  filter_upwards [ae_shift_ne _ _ hu h,ae_shift_ne _ _ hu 0] with t h1 h0
  rw [add_zero] at h0
  let F := phi (W X Y) (signCoeff X Y)
  have he : skew X Y h t = (F (t+h)-F t)*conj (chars X (t+h))*conj (chars X t) := by
    rw [skew,phase_identity X Y hc _ h1,phase_identity X Y hc _ h0]
    unfold F; ring
  change ‖skew X Y h t‖^2 = cost _ _ _ _ t
  rw [he,norm_mul,norm_mul,Complex.norm_conj,Complex.norm_conj,mul_pow,mul_pow]; rfl

end PhaseRecovery.Coherence
#print axioms PhaseRecovery.Coherence.skew_upper
