import Pilot.PhaseRecovery.MeterSweep

open Matrix Finset
namespace PhaseRecovery.Elim
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

/-- The bound holds even for an arbitrary subset of the columns. It therefore
also covers all intermediate sums in decoding an assignment. -/
theorem assignment_size {A : Matrix κ ι ℤ} {b : κ → ℤ} {t : State ι κ} (h : Valid A b t)
    {B : ℕ} (hb : 1 ≤ B) (ha : ∀ p i, |A p i| ≤ (B:ℤ)) (hc : ∀ p, |b p| ≤ (B:ℤ))
    (J : Finset ι) (i : ι) :
    Fits (Fintype.card ι) B (∑ j ∈ J, t.tab (some j) i) ∧
    Fits (Fintype.card ι) B (reconstruct t J i) := by
  let n := Fintype.card ι
  let Q := radix n B
  have hq : 1 ≤ Q := by unfold Q radix; exact one_le_pow₀ (by norm_num)
  have ht (k) : |t.tab k i| ≤ Q := width_of_size ((state_size h hb ha hc).2 k i)
  have hs : |∑ j ∈ J, t.tab (some j) i| ≤ (n:ℤ)*Q := by
    calc
      _ ≤ ∑ j ∈ J, |t.tab (some j) i| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ J, Q := sum_le_sum fun j _ => ht _
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_univ J) (by omega)
  have he : ((n:ℤ)+1)*Q ≤ rowLimit n B := by
    unfold rowLimit
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) (by omega)) (by omega)
  have hr : rowLimit n B ≤ rowLimit n B * Q :=
    le_mul_of_one_le_right (by unfold rowLimit radix; positivity) hq
  have hu : ((n:ℤ)+1)*Q < (2:ℤ)^precision n B := by
    apply lt_of_le_of_lt _ (cap_bits n B)
    change ((n:ℤ)+1)*Q ≤ 2*(rowLimit n B * Q)
    have hn : 0 ≤ ((n:ℤ)+1)*Q := by positivity
    omega
  rw [add_mul,one_mul] at hu
  constructor
  · exact lt_of_le_of_lt (hs.trans (le_add_of_nonneg_right (show 0 ≤ Q by omega))) hu
  · rw [reconstruct,Pi.add_apply,Finset.sum_apply]
    exact lt_of_le_of_lt ((abs_add_le _ _).trans (add_le_add (ht none) hs)) ((add_comm Q ((n:ℤ)*Q)).trans_lt hu)

end PhaseRecovery.Elim
#print axioms PhaseRecovery.Elim.assignment_size
