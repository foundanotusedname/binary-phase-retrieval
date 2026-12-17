import Pilot.PhaseRecovery.TailMass

open Finset
noncomputable section
namespace PhaseRecovery.Level
open Clip

theorem geometric_sum (L : ℕ) : ∑ i ∈ range L, (2:ℝ)^i ≤ 2^L := by
  induction L with
  | zero => simp
  | succ l ih => rw [sum_range_succ,pow_succ]; linarith

theorem total_cross {X Z : Finset ℤ} (hc : C X = C Z) (hn : X.Nonempty)
    {f : ℤ → ℤ} (ho : ∀ j ∈ W X Z, f j ≤ 0) (L : ℕ) :
    ∑ j ∈ side X Z f, (∑ i ∈ range L, valR X Z (2^i) j)^2 ≤
      3*weight X Z * ∑ i ∈ range L, (2:ℝ)^i*mass X Z (2^i) := by
  have h (i k : ℕ) := tail_cross hc hn (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := i))
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := k)) ho
  induction L with
  | zero => simp
  | succ l ih =>
    have he : (∑ j ∈ side X Z f, (∑ i ∈ range l, valR X Z (2^i) j) * valR X Z (2^l) j) ≤
        weight X Z * 2^l * mass X Z (2^l) := by
      simp only [sum_mul]
      rw [sum_comm]
      refine (sum_le_sum (fun i _ => h i l)).trans ?_
      rw [← sum_mul,← mul_sum]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (geometric_sum l)
        (weight_nonneg X Z)) (mass_nonneg _ _ _)
    have hsq : (∑ j ∈ side X Z f, valR X Z (2^l) j ^ 2) ≤ weight X Z * 2^l * mass X Z (2^l) := by
      simpa only [sq] using h l l
    simp only [sum_range_succ,add_sq,sum_add_distrib,mul_assoc,← mul_sum]
    linarith only [ih,he,hsq]

theorem dyadic_lower {X Z : Finset ℤ} (hc : C X = C Z) (hn : X.Nonempty) (hw : (W X Z).Nonempty)
    (hl : 256*(normU X Z)^2*(scale X Z)^2 ≤ (W X Z).card) (L : ℕ)
    (hs : ∀ i < L, admissible X Z (2^i)) :
    let a := (W X Z).min' hw
    (L:ℝ)^2 * needEnergy X Z ≤
      ∑ j ∈ side X Z (fun k => a-k), (∑ i ∈ range L, valR X Z (2^i) j)^2 := by
  intro a
  let f := fun j => a-j
  let y := fun j => ∑ i ∈ range L, valR X Z (2^i) j
  have ha : a ∈ W X Z := min'_mem _ _
  obtain ⟨d,hd,hp⟩ := common_pair hc hn hw hl
  have he : (L:ℝ)*(1/2) ≤ -u X Z a * ∑ k ∈ side X Z f, y k * d (f k) := by
    have h := sum_le_sum (s := range L) (fun i hi => (hp _ (hs i (mem_range.mp hi)) a ha).1)
    rw [sum_const,card_range,nsmul_eq_mul] at h
    unfold y
    simp only [sum_mul]
    rw [sum_comm,mul_sum]
    exact h
  have hcost := side_cost hd f (fun _ _ h => sub_right_injective h)
  have h := (pow_le_pow_left₀ (by positivity) he 2).trans (pairing_sq ha f d y hcost)
  apply le_of_mul_le_mul_right _ (cost_pos hw)
  rw [mul_assoc,cost_need hw]
  exact le_trans (le_of_eq (show (L:ℝ)^2*(1/4) = (L*(1/2:ℝ))^2 by ring)) h

theorem theorem_A4_dyadic {X Z : Finset ℤ} (hc : C X = C Z) (hn : X.Nonempty) (hw : (W X Z).Nonempty)
    (hl : 256*(normU X Z)^2*(scale X Z)^2 ≤ (W X Z).card) (L : ℕ)
    (hs : ∀ i < L, admissible X Z (2^i)) :
    2*(L:ℝ)^2*target X Z ≤ 3*budget X Z := by
  have hh := total_cross hc hn (f := fun k => (W X Z).min' hw-k)
    (fun j hj => sub_nonpos.mpr (min'_le _ _ hj)) L
  have hu := hh.trans (mul_le_mul_of_nonneg_left (dyadic_mass hc L)
    (mul_nonneg (by norm_num) (weight_nonneg _ _)))
  have h := (dyadic_lower hc hn hw hl L hs).trans hu
  rw [← target_eq hn hw] at h
  apply le_of_mul_le_mul_left _ (weight_pos hn hw)
  linarith only [h]

theorem theorem_A4 {X Z : Finset ℤ} (hc : C X = C Z) (hn : X.Nonempty) (hw : (W X Z).Nonempty)
    (hl : 256*(normU X Z)^2*(scale X Z)^2 ≤ (W X Z).card) :
    (∀ s : ℝ, admissible X Z s → target X Z ≤ s*mass X Z s ∧
      ∀ q : ℝ, max 2 (2*budget X Z/target X Z) ≤ q → target X Z/(4*q*s^2) ≤
        ((diffWindow X Z s q).card:ℝ)+(sumWindow X Z s q).card) ∧
    ∀ L : ℕ, (∀ i < L, admissible X Z (2^i)) → (L:ℝ)^2*target X Z ≤ 3*budget X Z := by
  constructor
  · intro s hs
    exact ⟨by linarith only [mass_lower hc hn hw hl hs,target_pos hn hw],
      fun q hq => (theorem_A4_window hc hn hw hl hs hq).2⟩
  · intro L hs
    linarith only [theorem_A4_dyadic hc hn hw hl L hs,
      mul_nonneg (sq_nonneg (L:ℝ)) (target_pos hn hw).le]

end PhaseRecovery.Level
#print axioms PhaseRecovery.Level.total_cross
#print axioms PhaseRecovery.Level.dyadic_lower
#print axioms PhaseRecovery.Level.theorem_A4_dyadic
#print axioms PhaseRecovery.Level.theorem_A4
