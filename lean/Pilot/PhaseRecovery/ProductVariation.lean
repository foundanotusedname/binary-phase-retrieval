import Pilot.PhaseRecovery.Variation

open Finset Real Polynomial
open scoped ComplexConjugate
noncomputable section
namespace PhaseRecovery.Orbit

variable {n : ℕ} {p : ℕ → ℝ}

def factors (S : Multiset ℂ) (z : ℂ) : ℂ := (S.map (fun a => blaschke a z)).prod

theorem factors_unit (S : Multiset ℂ) {z : ℂ} (hz : ‖z‖ = 1) (hn : z ∉ S) :
    ‖factors S z‖ = 1 := by
  induction S using Multiset.induction_on with
  | empty => simp [factors]
  | @cons a S ih =>
    simp only [Multiset.mem_cons,not_or] at hn
    rw [show factors (a ::ₘ S) z = blaschke a z * factors S z by simp [factors],
      norm_mul,blaschke_norm hz hn.1,ih hn.2,one_mul]

theorem factors_variation (S : Multiset ℂ) (h0 : p 0 = 0) (h1 : p n = 1)
    (hp : ∀ k < n, p k ≤ p (k+1)) (hn : ∀ k ≤ n, circlePt (p k) ∉ S) :
    variation n p (factors S) ≤ 2*π*S.card := by
  induction S using Multiset.induction_on with
  | empty => simp [variation,factors]
  | @cons a S ih =>
    have ha (k : ℕ) (hk : k ≤ n) : circlePt (p k) ≠ a := fun e => hn k hk (Multiset.mem_cons.mpr (.inl e))
    have hs (k : ℕ) (hk : k ≤ n) : circlePt (p k) ∉ S := fun h => hn k hk (Multiset.mem_cons.mpr (.inr h))
    have he : factors (a ::ₘ S) = fun z => blaschke a z * factors S z := by funext z; simp [factors]
    rw [he,Multiset.card_cons,Nat.cast_add,Nat.cast_one]
    refine (variation_mul n p _ _ (fun k hk => blaschke_norm (pt_unit _) (ha k hk))
      (fun k hk => factors_unit S (pt_unit _) (hs k hk))).trans ?_
    exact (add_le_add (blaschke_variation a n p h0 h1 hp ha) (ih hs)).trans_eq (by ring)

theorem inverse_variation (h0 : p 0 = 0) (h1 : p n = 1) (hp : ∀ k < n, p k ≤ p (k+1)) :
    variation n p (fun z => z⁻¹) ≤ 2*π := by
  have h := interior_variation (a := 0) (by simp) n p h0 h1 hp
  refine le_trans (le_of_eq ?_) h
  unfold variation
  refine sum_congr rfl fun k _ => ?_
  simp only [blaschke,sub_zero,map_zero,zero_mul,sub_zero,div_one,
    inv_eq_of_mul_eq_one_right (unit_mul (pt_unit _)),← map_sub,Complex.norm_conj]

theorem power_variation (d : ℕ) (h0 : p 0 = 0) (h1 : p n = 1) (hp : ∀ k < n, p k ≤ p (k+1)) :
    variation n p (fun z => (z^d)⁻¹) ≤ 2*π*d := by
  induction d with
  | zero => simp [variation]
  | succ d ih =>
    have he : (fun z : ℂ => (z^(d+1))⁻¹) = fun z => (z^d)⁻¹*z⁻¹ := by
      funext z; rw [pow_succ,mul_inv]
    rw [he,Nat.cast_succ]
    refine (variation_mul n p (fun z => (z^d)⁻¹) (fun z => z⁻¹)
      (by intros; simp only [norm_inv,norm_pow,pt_unit,one_pow,inv_one])
      (by intros; simp only [norm_inv,pt_unit,inv_one])).trans ?_
    exact (add_le_add ih (inverse_variation h0 h1 hp)).trans_eq (by ring)

def ratio (P : Polynomial ℂ) (N : ℕ) (z : ℂ) := P.eval z / (z^N * conj (P.eval z))

theorem ratio_variation (P : Polynomial ℂ) (N : ℕ) (hd : P.natDegree ≤ N)
    (h0 : p 0 = 0) (h1 : p n = 1) (hp : ∀ k < n, p k ≤ p (k+1))
    (hn : ∀ k ≤ n, P.eval (circlePt (p k)) ≠ 0) : variation n p (ratio P N) ≤ 2*π*N := by
  have hP : P ≠ 0 := by intro h; exact hn 0 (Nat.zero_le _) (by rw [h,eval_zero])
  have hroot (k : ℕ) (hk : k ≤ n) : circlePt (p k) ∉ P.roots := by
    intro h; exact hn k hk ((Polynomial.mem_roots hP).mp h)
  let c := phase P.leadingCoeff
  have hc : ‖c‖ = 1 := phase_norm (leadingCoeff_ne_zero.mpr hP)
  let F := fun z : ℂ => factors P.roots z * (z^(N-P.natDegree))⁻¹
  have he (x : ℝ) : ratio P N (circlePt x) = c * F (circlePt x) := by
    unfold ratio F c factors
    rw [fixed_factor P N hd (pt_unit _),div_eq_mul_inv,mul_assoc]
  have hvar : variation n p (ratio P N) = variation n p F := by
    unfold variation
    refine sum_congr rfl fun k _ => ?_
    rw [he,he,← mul_sub,norm_mul,hc,one_mul]
  rw [hvar]
  refine (variation_mul n p (factors P.roots) (fun z => (z^(N-P.natDegree))⁻¹)
    (fun k hk => factors_unit _ (pt_unit _) (hroot k hk))
    (by intros; simp only [norm_inv,norm_pow,pt_unit,one_pow,inv_one])).trans ?_
  refine (add_le_add (factors_variation _ h0 h1 hp hroot) (power_variation _ h0 h1 hp)).trans_eq ?_
  rw [Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits P),Nat.cast_sub hd]; ring

end PhaseRecovery.Orbit
#print axioms PhaseRecovery.Orbit.ratio_variation
