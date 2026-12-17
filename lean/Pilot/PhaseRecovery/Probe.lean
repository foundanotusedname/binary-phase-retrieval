import Pilot.PhaseRecovery.UnitEnds

open Filter MeasureTheory Finset AddCircle
open scoped Topology ComplexConjugate
noncomputable section
namespace PhaseRecovery.Laurent
open Torus Littlewood Outer

def directional (P : Poly) (δ : ℝ) (Q : Poly) (k : ℤ) : ℝ :=
  (moment (fun t => traceFactor (wave P) δ t * wave Q t) (-k)).re

theorem directional_sum (P : Poly) (δ : ℝ) (Q : Poly) (k : ℤ) (S : Finset ℤ) (hs : Q.support ⊆ S) :
    directional P δ Q k = ∑ i ∈ S, (Q i:ℝ) * (moment (traceFactor (wave P) δ) (i-k)).re := by
  have hw : wave Q = poly S (fun i => (↑(Q i:ℝ):ℂ)) := by
    funext t
    rw [wave_on Q S hs]
    simp only [Complex.ofReal_intCast,poly]
  rw [directional,hw,product_coeff (trace_wave_cont P δ)]

theorem directional_top (P : Poly) (δ : ℝ) (Q : Poly) {b : ℤ}
    (hb : b ∈ Q.support) (ht : ∀ j ∈ Q.support, j ≤ b) : directional P δ Q b = Q b := by
  obtain ⟨h0,hv⟩ := trace_wave_mean P δ
  rw [directional_sum P δ Q b Q.support Subset.rfl,sum_eq_single_of_mem b hb]
  · rw [sub_self,h0,Complex.one_re,mul_one]
  · intro j hj hne
    rw [hv _ (sub_neg.mpr (lt_of_le_of_ne (ht j hj) hne)),Complex.zero_re,mul_zero]

theorem integer_gap (P Q : Poly) (hne : P ≠ Q) {b : ℤ} (he : Q b = P b)
    (hp : ∀ j ∈ P.support, j ≤ b) (hq : ∀ j ∈ Q.support, j ≤ b) :
    ∃ j : ℤ, j < b ∧ ∀ δ : ℝ, directional P δ P j - directional P δ Q j = (P j:ℝ)-Q j ∧ P j ≠ Q j := by
  let S := P.support ∪ Q.support
  let A := S.filter fun i => P i ≠ Q i
  have ha : A.Nonempty := by
    by_contra h
    apply hne
    ext j
    by_contra hne'
    have hj : j ∈ S := by
      by_contra hjs
      simp only [S,mem_union,Finsupp.mem_support_iff,not_or,not_not] at hjs
      exact hne' (hjs.1.trans hjs.2.symm)
    exact h ⟨j,mem_filter.mpr ⟨hj,hne'⟩⟩
  let j := A.max' ha
  have hj : j ∈ A := max'_mem A ha
  obtain ⟨hS,hn⟩ := mem_filter.mp hj
  have hu : j ≤ b := (mem_union.mp hS).elim (hp j) (hq j)
  refine ⟨j,lt_of_le_of_ne hu (fun h => hn (by rw [h,he])),fun δ => ⟨?_,hn⟩⟩
  obtain ⟨h0,hv⟩ := trace_wave_mean P δ
  rw [directional_sum P δ P j S subset_union_left,directional_sum P δ Q j S subset_union_right,
    ← sum_sub_distrib,sum_eq_single_of_mem j hS]
  · rw [sub_self,h0,Complex.one_re,mul_one,mul_one]
  · intro i hi hij
    by_cases h : P i = Q i
    · rw [h,sub_self]
    · have hi' : i ≤ j := le_max' A i (mem_filter.mpr ⟨hi,h⟩)
      rw [hv _ (sub_neg.mpr (lt_of_le_of_ne hi' hij)),Complex.zero_re,mul_zero,mul_zero,sub_self]

def probe (n : ℤ) (r : ℝ) (t : T) := (1:ℂ)+(r:ℂ)*fourier n t

theorem probe_cont (n : ℤ) (r : ℝ) : Continuous (probe n r) :=
  continuous_const.add (continuous_const.mul (fourier n).continuous)

theorem probe_energy {n : ℤ} (hn : n ≠ 0) (r : ℝ) : l2 (probe n r)^2 = 1 + r^2 := by
  let c := fun i : ℤ => if i = 0 then (1:ℂ) else (r:ℂ)
  have he : probe n r = poly {0,n} c := by
    funext t
    simp [probe,poly,c,hn,Ne.symm hn]
  rw [he,l2_sq,parseval]
  simp [c,hn,Ne.symm hn,Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem probe_coeff {F : T → ℂ} (hc : Continuous F) (n k : ℤ) (r : ℝ) :
    (moment (fun t => probe n r t * F t) k).re = (moment F k).re + r * (moment F (n+k)).re := by
  have he : (fun t => probe n r t * F t) = fun t => F t + (r:ℂ)*(fourier n t*F t) := by
    funext t; unfold probe; ring
  rw [he,moment_add hc (continuous_const.mul ((fourier n).continuous.mul hc)),← moment_shift F n k]
  simp only [moment,mul_assoc,integral_const_mul,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]

theorem directional_vanish (P : Poly) (δ : ℝ) (Q : Poly) {b k : ℤ}
    (ht : ∀ j ∈ Q.support, j ≤ b) (hk : b < k) : directional P δ Q k = 0 := by
  rw [directional_sum P δ Q k Q.support Subset.rfl]
  refine sum_eq_zero fun j hj => ?_
  rw [(trace_wave_mean P δ).2 _ (sub_neg.mpr ((ht j hj).trans_lt hk)),Complex.zero_re,mul_zero]

theorem probe_upper (P Q : Poly) (he : ∀ t, ‖wave Q t‖ = ‖wave P t‖)
    {δ : ℝ} (hδ : 0 < δ) {n : ℤ} (hn : n ≠ 0) (r : ℝ) :
    l2 (fun t => probe n r t * (traceFactor (wave P) δ t * wave Q t))^2 ≤
      (1+r^2)*smoothMass P δ := by
  let F := fun t => traceFactor (wave P) δ t * wave Q t
  have hc : Continuous F := (trace_wave_cont P δ).mul (wave_cont Q)
  have hp := probe_cont n r
  rw [← probe_energy hn r,l2_sq,l2_sq,← integral_mul_const]
  refine integral_mono (int_cont ((hp.mul hc).norm.pow 2)) (int_cont ((hp.norm.pow 2).mul continuous_const)) ?_
  intro t
  change ‖probe n r t * F t‖^2 ≤ ‖probe n r t‖^2 * smoothMass P δ
  rw [norm_mul,mul_pow]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  unfold F
  rw [norm_mul,mul_pow,he,← trace_wave_bound P hδ t]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (sq_nonneg _)

theorem probe_two (P Q : Poly) (he : ∀ t, ‖wave Q t‖ = ‖wave P t‖)
    {δ : ℝ} (hδ : 0 < δ) {j b : ℤ} (hj : j < b) (hb : b ∈ Q.support)
    (ht : ∀ i ∈ Q.support, i ≤ b) (r : ℝ) :
    (Q b:ℝ)^2 + (directional P δ Q j + r*(Q b:ℝ))^2 ≤ (1+r^2)*smoothMass P δ := by
  let F := fun t => traceFactor (wave P) δ t * wave Q t
  have hc : Continuous F := (trace_wave_cont P δ).mul (wave_cont Q)
  have h := (real_bessel ((probe_cont (j-b) r).mul hc) {-b,-j}).trans
    (probe_upper P Q he hδ (sub_ne_zero.mpr hj.ne) r)
  rw [sum_pair (by omega : -b ≠ -j),probe_coeff hc,probe_coeff hc,
    show j-b + -b = -(2*b-j) by omega,show j-b + -j = -b by omega] at h
  change (directional P δ Q b + r*directional P δ Q (2*b-j))^2 +
    (directional P δ Q j + r*directional P δ Q b)^2 ≤ _ at h
  rwa [directional_vanish P δ Q ht (by omega : b < 2*b-j),mul_zero,add_zero,
    directional_top P δ Q hb ht] at h

end PhaseRecovery.Laurent
#print axioms PhaseRecovery.Laurent.integer_gap
#print axioms PhaseRecovery.Laurent.probe_two
