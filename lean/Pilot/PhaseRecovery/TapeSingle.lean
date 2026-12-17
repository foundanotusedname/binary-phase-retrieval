import Pilot.PhaseRecovery.TapeWriter
import Pilot.PhaseRecovery.ThresholdMax

open Finset Real
namespace PhaseRecovery.Tape
open Uniform LinearPool

/-- At cardinality one the integer bound forces zero even though log 1 vanishes. -/
theorem single_bound (n m : ℕ) (hn : 0 < n) (hm : (m : ℝ) ≤ (n:ℝ)^(5/2:ℝ)/256) :
    (m:ℝ) ≤ (1 / √(log 2)) * (n:ℝ)^(5/2:ℝ) * √(log n) := by
  have ht : 0 < √(log 2) := Real.sqrt_pos.mpr (Real.log_pos (by norm_num))
  by_cases he : n = 1
  · subst n
    norm_num at hm
    have hz : m = 0 := by
      by_contra hg
      have : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
      linarith
    rw [hz,Nat.cast_zero]
    positivity
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  have hs := Real.sqrt_le_sqrt (Real.log_le_log (by norm_num) hn')
  calc
    _ ≤ (n:ℝ)^(5/2:ℝ)/256 := hm
    _ ≤ (n:ℝ)^(5/2:ℝ) := by linarith [show 0 ≤ (n:ℝ)^(5/2:ℝ) by positivity]
    _ = 1 / √(log 2) * (n:ℝ)^(5/2:ℝ) * √(log 2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)

theorem single_family {G : Type} [AddCommGroup G] [DecidableEq G]
    (X : Finset G) (hm : (M X:ℝ) ≤ (X.card:ℝ)^(5/2:ℝ)/256) (D : Finset (Finset G))
    (hs : ∀ Y ∈ D, C X = C Y)
    (hc : ∀ Z : Finset G, C X = C Z → ∃! Y, Y ∈ D ∧ related true Z Y) : D.card = 1 := by
  obtain ⟨Y,⟨hy,_⟩,hu⟩ := hc X rfl
  apply Finset.card_eq_one.mpr
  refine ⟨Y,?_⟩
  ext Z
  rw [Finset.mem_singleton]
  constructor
  · intro hz
    apply hu
    refine ⟨hz,related_symm ?_⟩
    obtain ⟨a,ha|ha⟩ := uniqueness_real X Z (hs Z hz) hm
    · exact ⟨a,Or.inl ha⟩
    · exact ⟨a,Or.inr ⟨rfl,ha⟩⟩
  · rintro rfl
    exact hy

/-- The same bit-string function works for all moduli, dimensions and positive sizes. -/
theorem binary_15A :
    ∃ P : Polynomial ℕ, ∀ (qs : List ℕ) (X : Finset (Space qs)), X.Nonempty →
    (M X:ℝ) ≤ (X.card:ℝ)^(5/2:ℝ)/256 → ∀ s, Input qs X s →
    ∃ (r : Stream) (k : ℕ), writer true s = some ([r],k) ∧ r.length = (supp X).card ∧
      C X = C (restore (supp X) r) ∧ Congruent X (restore (supp X) r) ∧
      (∀ Z : Finset (Space qs), C X = C Z → Congruent X Z) ∧ k ≤ P.eval s.length := by
  have hl : 0 < log 2 := Real.log_pos (by norm_num)
  obtain ⟨P,hP⟩ := writer_spec (1 / √(log 2)) (by positivity)
  refine ⟨P,?_⟩
  intro qs X hx hm s hi
  obtain ⟨rs,k,he,_,hw,hn,hs,hc,hk⟩ := hP qs X hx (single_bound _ _ (card_pos.mpr hx) hm) true s hi
  rw [single_family X hm _ hs hc] at hn
  obtain ⟨r,rfl⟩ := List.length_eq_one_iff.mp hn
  have ht := hs (restore (supp X) r) (by simp [restoreRows])
  exact ⟨r,k,he,hw r (by simp),ht,uniqueness_real X _ ht hm,fun Z hz => uniqueness_real X Z hz hm,hk⟩

end PhaseRecovery.Tape
#print axioms PhaseRecovery.Tape.single_bound
#print axioms PhaseRecovery.Tape.single_family
#print axioms PhaseRecovery.Tape.binary_15A
