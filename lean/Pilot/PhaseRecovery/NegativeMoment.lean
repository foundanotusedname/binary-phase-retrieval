import Pilot.PhaseRecovery.Energy
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic

/-!
B4. The positive coefficients of the cube of the indicator of X are
counted by ordered triples. Three applications of Cauchy–Schwarz give
the negative sixth moment bound, without any factorisation assumption.
-/

open Finset

namespace PhaseRecovery.NegativeMoment

def keys (X : Finset ℤ) : Finset ℤ := (triples X).image ts

def coeff (X : Finset ℤ) (z : ℤ) : ℕ := ((triples X).filter fun p => ts p = z).card

noncomputable def S (X : Finset ℤ) : ℝ :=
  ∑ z ∈ keys X, ((coeff X z : ℝ)⁻¹)^6

theorem mem_keys (X : Finset ℤ) (z : ℤ) : z ∈ keys X ↔ 0 < coeff X z := by
  rw [coeff, card_pos, keys, mem_image]
  exact ⟨fun ⟨p, hp, e⟩ => ⟨p, mem_filter.mpr ⟨hp, e⟩⟩,
    fun ⟨p, hp⟩ => ⟨p, mem_filter.mp hp⟩⟩

theorem sum_coeff (X : Finset ℤ) : ∑ z ∈ keys X, coeff X z = X.card^3 := by
  have h : ∀ p ∈ triples X, ts p ∈ keys X := fun p hp => mem_image.mpr ⟨p, hp, rfl⟩
  unfold coeff
  rw [← card_eq_sum_card_fiberwise h]
  simp only [triples, card_product]
  ring

theorem sum_coeff_sq (X : Finset ℤ) :
    ∑ z ∈ keys X, (coeff X z)^2 = tripleEnergy X := by
  have h : ∀ p ∈ triples X, ts p ∈ keys X := fun p hp => mem_image.mpr ⟨p, hp, rfl⟩
  symm
  calc
    _ = ∑ p ∈ triples X, coeff X (ts p) := by
      rw [tripleEnergy, card_filter, sum_product]
      refine sum_congr rfl fun p _ => ?_
      rw [coeff, card_filter]
      exact sum_congr rfl fun q _ => by simp [eq_comm]
    _ = _ := by
      rw [← sum_fiberwise_of_maps_to (g := ts) h]
      refine sum_congr rfl fun z _ => ?_
      calc
        _ = ∑ _p ∈ (triples X).filter (fun p => ts p = z), coeff X z :=
          sum_congr rfl fun p hp => congrArg (coeff X) (mem_filter.mp hp).2
        _ = _ := by rw [sum_const, nsmul_eq_mul, Nat.cast_id, sq]; rfl

/-- Three consecutive interpolation steps through exponents 1, 0, -2. -/
theorem moment_bound {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hn : ∀ i ∈ s, f i ≠ 0) :
    (∑ i ∈ s, f i)^8 ≤ (∑ i ∈ s, f i^2)^7 * ∑ i ∈ s, (f i)⁻¹^6 := by
  let T := ∑ i ∈ s, f i^2
  let K := ∑ _i ∈ s, (1 : ℝ)
  let D := ∑ i ∈ s, (f i)⁻¹^2
  let V := ∑ i ∈ s, (f i)⁻¹^6
  have h₁ : (∑ i ∈ s, f i)^2 ≤ T * K := by
    simpa only [T, K, mul_one, one_pow] using
      sum_mul_sq_le_sq_mul_sq s f (fun _ => (1 : ℝ))
  have h₂ : K^2 ≤ T * D := by
    have he : K = ∑ i ∈ s, f i * (f i)⁻¹ :=
      sum_congr rfl fun i hi => (mul_inv_cancel₀ (hn i hi)).symm
    rw [he]
    exact sum_mul_sq_le_sq_mul_sq s f (fun i => (f i)⁻¹)
  have h₃ : D^2 ≤ T * V := by
    have he : D = ∑ i ∈ s, f i * (f i)⁻¹^3 := by
      refine sum_congr rfl fun i hi => ?_
      rw [pow_succ' _ 2, ← mul_assoc, mul_inv_cancel₀ (hn i hi), one_mul]
    have hs : (∑ i ∈ s, ((f i)⁻¹^3)^2) = V :=
      sum_congr rfl fun i _ => (pow_mul _ 3 2).symm
    rw [he, ← hs]
    exact sum_mul_sq_le_sq_mul_sq s f (fun i => (f i)⁻¹^3)
  calc
    _ = ((∑ i ∈ s, f i)^2)^4 := pow_mul _ 2 4
    _ ≤ (T*K)^4 := pow_le_pow_left₀ (sq_nonneg _) h₁ _
    _ = T^4 * (K^2)^2 := by ring
    _ ≤ T^4 * (T*D)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) h₂ _) (by positivity)
    _ = T^6 * D^2 := by ring
    _ ≤ T^6 * (T*V) := mul_le_mul_of_nonneg_left h₃ (by positivity)
    _ = T^7 * V := by ring

/-- B4, the lower constraint on S. This includes the empty set. -/
theorem negative_sixth (X : Finset ℤ) :
    (X.card : ℝ)^24 ≤ (tripleEnergy X : ℝ)^7 * S X := by
  have h := moment_bound (keys X) (fun z => (coeff X z : ℝ)) (fun z hz =>
    Nat.cast_ne_zero.mpr (ne_of_gt ((mem_keys X z).mp hz)))
  have e₁ : (∑ z ∈ keys X, (coeff X z : ℝ)) = (X.card : ℝ)^3 := by
    rw [← Nat.cast_sum, sum_coeff, Nat.cast_pow]
  have e₂ : (∑ z ∈ keys X, (coeff X z : ℝ)^2) = (tripleEnergy X : ℝ) := by
    simp only [← Nat.cast_pow, ← Nat.cast_sum, sum_coeff_sq]
  rw [e₁, e₂, ← pow_mul] at h
  exact h

end PhaseRecovery.NegativeMoment
#print axioms PhaseRecovery.NegativeMoment.mem_keys
#print axioms PhaseRecovery.NegativeMoment.sum_coeff
#print axioms PhaseRecovery.NegativeMoment.sum_coeff_sq
#print axioms PhaseRecovery.NegativeMoment.moment_bound
#print axioms PhaseRecovery.NegativeMoment.negative_sixth
