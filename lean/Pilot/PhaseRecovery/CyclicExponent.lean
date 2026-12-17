import Pilot.PhaseRecovery.CyclicGrowth
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace PhaseRecovery

theorem five_halves_sq (n : ℕ) : ((n : ℝ) ^ (5/2 : ℝ))^2 = (n : ℝ)^5 := by
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n),show (5/2 : ℝ)*(↑(2:ℕ)) = ↑(5:ℕ) by norm_num,
    Real.rpow_natCast]

theorem real_threshold (m n : ℕ) : (m : ℝ) ≤ (1/256:ℝ)*(n : ℝ)^(5/2:ℝ) ↔
    256^2*m^2 ≤ n^5 := by
  have ha : (0:ℝ) ≤ 256*(m : ℝ) := by positivity
  have hb : (0:ℝ) ≤ (n : ℝ)^(5/2:ℝ) := by positivity
  have he : (m : ℝ) ≤ (1/256:ℝ)*(n : ℝ)^(5/2:ℝ) ↔ 256*(m : ℝ) ≤ (n : ℝ)^(5/2:ℝ) := by
    constructor <;> intro h <;> linarith
  rw [he,← sq_le_sq₀ ha hb,mul_pow,five_halves_sq]
  norm_cast

theorem uniqueness_real {G : Type*} [AddCommGroup G] [DecidableEq G] (X Z : Finset G)
    (hc : C X = C Z) (hm : (M X : ℝ) ≤ (X.card : ℝ)^(5/2:ℝ)/256) : Congruent X Z := by
  apply uniqueness_15A X Z hc
  apply (real_threshold _ _).mp
  linarith

def CyclicThreshold (α : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ p : ℕ, 0 < p → ∀ X Z : Finset (ZMod p), X.Nonempty →
    C X = C Z → (M X : ℝ) ≤ c * (X.card : ℝ)^α → Congruent X Z

/-- For every coefficient and every larger real exponent there are arbitrarily large
counterexamples of either parity with the prescribed polynomial period. -/
theorem cyclic_obstruction {α c : ℝ} (hα : 5/2 < α) (hc : 0 < c) (N r : ℕ) :
    ∃ p : ℕ, ∃ A B : Finset (ZMod p), N < A.card ∧ N < p ∧ p % 2 = r % 2 ∧
      p ≤ 3201*A.card^13 ∧ C A = C B ∧ ¬ Congruent A B ∧ (M A : ℝ) ≤ c * (A.card : ℝ)^α := by
  let δ := α-5/2
  have hδ : 0 < δ := sub_pos.mpr hα
  obtain ⟨k,hk⟩ := exists_nat_gt ((127/c : ℝ) ^ δ⁻¹)
  obtain ⟨p,A,B,hn,hp,hpar,hpoly,he,hd,_,hu⟩ := Switch.cyclic_family (max N k) r
  have hN := lt_of_le_of_lt (le_max_left N k) hn
  have hpos : 0 < (A.card : ℝ) := by exact_mod_cast (show 0 < A.card by omega)
  have hbase : (127/c : ℝ) ^ δ⁻¹ ≤ (A.card : ℝ) := hk.le.trans (by exact_mod_cast (le_max_right N k).trans hn.le)
  have hl := Real.rpow_le_rpow (by positivity) hbase hδ.le
  rw [← Real.rpow_mul (by positivity),inv_mul_cancel₀ hδ.ne',Real.rpow_one] at hl
  have hscale : (127:ℝ) ≤ c * (A.card : ℝ)^δ := by
    rw [mul_comm]; exact (div_le_iff₀ hc).mp hl
  have hupper : (M A : ℝ) ≤ 127*(A.card : ℝ)^(5/2:ℝ) := by
    rw [← sq_le_sq₀ (by positivity) (by positivity),mul_pow,five_halves_sq]
    exact_mod_cast hu
  refine ⟨p,B,A,?_,(le_max_left N k).trans_lt hp,hpar,?_,he.symm,hd,?_⟩
  · rwa [← same_size he]
  · rwa [← same_size he]
  · rw [← same_size he,← M_congr he]
    calc
      _ ≤ _ := hupper
      _ ≤ c * (A.card : ℝ)^δ * (A.card : ℝ)^(5/2:ℝ) := mul_le_mul_of_nonneg_right hscale (by positivity)
      _ = _ := by rw [mul_assoc,← Real.rpow_add hpos,show δ+5/2=α by unfold δ; ring]

theorem cyclic_exponent_iff (α : ℝ) : CyclicThreshold α ↔ α ≤ 5/2 := by
  constructor
  · rintro ⟨c,hc,h⟩
    by_contra! hα
    obtain ⟨p,A,B,hn,hp,_,_,he,hd,hu⟩ := cyclic_obstruction hα hc 0 0
    exact hd (h p hp A B (Finset.card_pos.mp hn) he hu)
  · intro ha
    refine ⟨1/256,by norm_num,fun p _ X Z hx he hm => uniqueness_15A X Z he ?_⟩
    apply (real_threshold _ _).mp
    have h1 : (1:ℝ) ≤ X.card := by exact_mod_cast (show 1 ≤ X.card from Finset.card_pos.mpr hx)
    exact hm.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1 ha) (by norm_num))

end PhaseRecovery
#print axioms PhaseRecovery.cyclic_exponent_iff
