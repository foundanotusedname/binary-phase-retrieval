import Pilot.PhaseRecovery.ClipFourier

open MeasureTheory AddCircle Finset
open scoped ComplexConjugate
noncomputable section
namespace PhaseRecovery.Torus

theorem l2_nonneg (f : T → ℂ) : 0 ≤ l2 f := Real.sqrt_nonneg _

theorem l1_nonneg (f : T → ℂ) : 0 ≤ l1 f := integral_nonneg fun _ => norm_nonneg _

theorem l1_mul {f g : T → ℂ} (hf : Continuous f) (hg : Continuous g) :
    l1 (fun x => f x*g x) ≤ l2 f*l2 g := by
  simpa only [l1,norm_mul] using cauchy hf hg

theorem l2_mul {f g : T → ℂ} {b : ℝ} (hf : Continuous f) (hg : Continuous g)
    (hb : 0 ≤ b) (he : ∀ x, ‖g x‖ ≤ b) : l2 (fun x => f x*g x) ≤ l2 f*b := by
  apply (sq_le_sq₀ (l2_nonneg _) (mul_nonneg (l2_nonneg _) hb)).mp
  rw [mul_pow,l2_sq,l2_sq,← integral_mul_const]
  apply integral_mono (((hf.mul hg).norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (((hf.norm.pow 2).mul continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  intro x
  simp only [norm_mul,mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (he x) 2) (sq_nonneg _)

theorem l1_div (f : T → ℂ) (n : ℕ) : l1 (fun x => -f x / (n:ℂ)) = l1 f / n := by
  simp only [l1,norm_div,norm_neg,Complex.norm_natCast,integral_div]

theorem l2_div (f : T → ℂ) (n : ℕ) : l2 (fun x => -f x / (n:ℂ)) = l2 f / n := by
  simp only [l2,norm_div,norm_neg,Complex.norm_natCast,div_pow,integral_div]
  rw [Real.sqrt_div (integral_nonneg fun _ => sq_nonneg _),Real.sqrt_sq (by positivity)]

theorem l2_conj (f : T → ℂ) : l2 (fun x => conj (f x)) = l2 f := by
  simp only [l2,Complex.norm_conj]

theorem l2_nat_le (A : Finset ℤ) (a : ℤ → ℕ) {L : ℕ} (he : (∑ j ∈ A, a j^2) ≤ L) :
    l2 (poly A (fun j => (a j : ℂ))) ≤ Real.sqrt L := by
  rw [l2_poly]
  apply Real.sqrt_le_sqrt
  simp only [Complex.norm_natCast]
  exact_mod_cast he

end PhaseRecovery.Torus
namespace PhaseRecovery.Clip
open Torus

def sigma (X Z : Finset ℤ) : ℝ :=
  (Real.sqrt (E X) + Real.sqrt (E X + (X.card : ℝ)*(W X Z).card)) / X.card

def eta (X Z : Finset ℤ) : ℝ := 3*(W X Z).card / (X.card : ℝ)

theorem tails (X Z : Finset ℤ) (hc : C X = C Z) (s : ℕ) (hs : 1 ≤ s) :
    (l2 (H X Z s) + l2 (D X Z s)) / X.card ≤ sigma X Z := by
  obtain ⟨hh,hg⟩ := clip_square_bounds X Z (K X Z) hc
  have h1 : l2 (H X Z s) ≤ Real.sqrt (E X) := by
    apply l2_nat_le (K X Z) (h X s)
    refine le_trans (sum_le_sum fun j _ => Nat.pow_le_pow_left ?_ 2) hh
    unfold h; split <;> omega
  have h2 : l2 (D X Z s) ≤ Real.sqrt (↑(E X + X.card*(2*(X \ Z).card) : ℕ)) := by
    apply l2_nat_le (K X Z) (g X Z s)
    refine le_trans (sum_le_sum fun j _ => Nat.pow_le_pow_left ?_ 2) hg
    unfold g; omega
  unfold sigma
  rw [W_card X Z hc]
  push_cast at h2 ⊢
  exact div_le_div_of_nonneg_right (add_le_add h1 h2) (by positivity)

theorem V_bounds (X Z : Finset ℤ) (hc : C X = C Z) (s : ℕ) (hs : 1 ≤ s) :
    l1 (V X Z s) ≤ Real.sqrt (W X Z).card * sigma X Z ∧
    l2 (V X Z s) ≤ (W X Z).card * sigma X Z := by
  have hu : Continuous (U X Z) := continuous_poly _ _
  have hu' : Continuous (fun x => conj (U X Z x)) := continuous_star.comp hu
  have hh : Continuous (H X Z s) := continuous_poly _ _
  have hg : Continuous (D X Z s) := continuous_poly _ _
  have hb (x : T) : ‖conj (U X Z x)‖ ≤ (W X Z).card := by rw [Complex.norm_conj]; exact U_bound X Z x
  have hv : V X Z s = fun x => -(H X Z s x * U X Z x + D X Z s x * conj (U X Z x)) / (X.card:ℂ) :=
    funext (V_formula X Z s)
  rw [hv,l1_div,l2_div]
  constructor
  · refine le_trans (div_le_div_of_nonneg_right ((l1_triangle (hh.mul hu) (hg.mul hu')).trans
      (add_le_add (l1_mul hh hu) (l1_mul hg hu'))) (Nat.cast_nonneg X.card)) ?_
    rw [l2_conj,U_l2,← add_mul,mul_comm, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (tails X Z hc s hs) (Real.sqrt_nonneg _)
  · refine le_trans (div_le_div_of_nonneg_right ((l2_triangle (hh.mul hu) (hg.mul hu')).trans
      (add_le_add (l2_mul hh hu (by positivity) (U_bound X Z)) (l2_mul hg hu' (by positivity) hb)))
      (Nat.cast_nonneg X.card)) ?_
    rw [← add_mul,mul_comm,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (tails X Z hc s hs) (by positivity)

theorem clip_16A (X Z : Finset ℤ) (hc : C X = C Z) (hn : X.Nonempty) :
    l1 (chars (W X Z)) ≤ (W X Z).card * sigma X Z ^ 2 +
      eta X Z * (Real.sqrt (W X Z).card + (W X Z).card * sigma X Z) := by
  have hp : 0 ≤ eta X Z := by unfold eta; positivity
  have he (j : ℤ) (_hj : j ∈ J X Z) : ‖(u X Z j : ℂ) - (v X Z 1 j : ℂ)‖ ≤ eta X Z := by
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]
    simpa only [eta,W_card X Z hc,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,mul_one] using pointwise X Z hc hn 1 j
  have hq := square_approx (J X Z) (fun j => (u X Z j : ℂ)) (fun j => (v X Z 1 j : ℂ)) hp he
  rw [u_poly_sq] at hq
  obtain ⟨h1,h2⟩ := V_bounds X Z hc 1 le_rfl
  refine hq.trans (add_le_add ?_ (mul_le_mul_of_nonneg_left (add_le_add (U_l2 X Z).le h2) hp))
  exact (pow_le_pow_left₀ (l1_nonneg _) h1 2).trans_eq (by rw [mul_pow,Real.sq_sqrt (by positivity)])

end PhaseRecovery.Clip
#print axioms PhaseRecovery.Clip.V_bounds
#print axioms PhaseRecovery.Clip.clip_16A
