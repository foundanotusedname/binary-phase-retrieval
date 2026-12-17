import Pilot.PhaseRecovery.EliminationSize

open Finset Matrix
namespace PhaseRecovery.Elim
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

def radix (n B : ℕ) : ℤ := 2 ^ bits n B

def rowLimit (n B : ℕ) : ℤ := (n+1:ℤ) * B * radix n B

def precision (n B : ℕ) := 2 * bits n B + n.size + B.size + 3

theorem width_of_size {a : ℤ} {w : ℕ} (h : a.natAbs.size ≤ w) : |a| ≤ (2:ℤ)^w := by
  rw [← Int.natCast_natAbs]
  exact_mod_cast (Nat.size_le.mp h).le

theorem partial_dot {A : Matrix κ ι ℤ} {b : κ → ℤ} {t : State ι κ} (h : Valid A b t)
    {B : ℕ} (hb : 1 ≤ B) (ha : ∀ p i, |A p i| ≤ (B:ℤ)) (hc : ∀ p, |b p| ≤ (B:ℤ))
    (p : κ) (k : Option ι) (S : Finset ι) :
    |∑ i ∈ S, A p i * t.tab k i| ≤ (Fintype.card ι:ℤ) * B * radix (Fintype.card ι) B := by
  let Q := radix (Fintype.card ι) B
  have hq : 0 ≤ Q := by unfold Q radix; positivity
  have hu (i : ι) : |t.tab k i| ≤ Q := width_of_size ((state_size h hb ha hc).2 k i)
  calc
    _ ≤ ∑ i ∈ S, |A p i * t.tab k i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ S, (B:ℤ)*Q := by
      refine sum_le_sum fun i _ => ?_
      rw [abs_mul]
      exact mul_le_mul (ha _ _) (hu i) (abs_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_univ S)
        (by positivity)) hq

theorem res_limit {A : Matrix κ ι ℤ} {b : κ → ℤ} {t : State ι κ} (h : Valid A b t)
    {B : ℕ} (hb : 1 ≤ B) (ha : ∀ p i, |A p i| ≤ (B:ℤ)) (hc : ∀ p, |b p| ≤ (B:ℤ))
    (p : κ) (k : Option ι) : |res A b t p k| ≤ rowLimit (Fintype.card ι) B := by
  have hd := width_of_size (state_size h hb ha hc).1
  have hg : |if k = none then b p else 0| ≤ (B:ℤ) := by split <;> simp [hc]
  unfold res rowLimit
  rw [add_mul,add_mul,one_mul]
  refine (abs_sub _ _).trans (add_le_add (partial_dot h hb ha hc p k univ) ?_)
  rw [abs_mul,mul_comm]
  exact mul_le_mul hg hd (abs_nonneg _) (by positivity)

theorem update_product {A : Matrix κ ι ℤ} {b : κ → ℤ} {t : State ι κ} (h : Valid A b t)
    {B : ℕ} (hb : 1 ≤ B) (ha : ∀ p i, |A p i| ≤ (B:ℤ)) (hc : ∀ p, |b p| ≤ (B:ℤ))
    (p : κ) (k l : Option ι) (i : ι) :
    |res A b t p k * t.tab l i| ≤ rowLimit (Fintype.card ι) B * radix (Fintype.card ι) B := by
  rw [abs_mul]
  exact mul_le_mul (res_limit h hb ha hc p k) (width_of_size ((state_size h hb ha hc).2 l i))
    (abs_nonneg _) (by unfold rowLimit radix; positivity)

theorem cap_bits (n B : ℕ) :
    2 * (rowLimit n B * radix n B) < (2:ℤ)^precision n B := by
  have hn : (n:ℤ)+1 ≤ (2:ℤ)^n.size := by exact_mod_cast (Nat.lt_size_self n)
  have hb : (B:ℤ) ≤ (2:ℤ)^B.size := by exact_mod_cast (Nat.lt_size_self B).le
  unfold rowLimit radix precision
  calc
    _ ≤ 2 * ((2^n.size * 2^B.size * 2^bits n B) * 2^bits n B : ℤ) := by gcongr
    _ = (2:ℤ)^(2*bits n B+n.size+B.size+1) := by
      simp only [two_mul,pow_add,pow_one]
      ring
    _ < _ := by apply pow_lt_pow_right₀ (by norm_num : (1:ℤ) < 2); omega

theorem precision_bound (n B : ℕ) : precision n B ≤ 4*(n+B+2)^2 := by
  unfold precision bits
  have aux (a : ℕ) : a.size ≤ a := by
    apply Nat.size_le.mpr
    induction a with
    | zero => decide
    | succ i ih => rw [pow_succ]; omega
  have hn := aux n
  have hb := aux B
  calc
    _ ≤ 2*((n+B)*n+1)+n+B+3 := by gcongr
    _ ≤ _ := by nlinarith [Nat.zero_le (n*B),Nat.zero_le (B*B)]

end PhaseRecovery.Elim
#print axioms PhaseRecovery.Elim.partial_dot
#print axioms PhaseRecovery.Elim.update_product
#print axioms PhaseRecovery.Elim.precision_bound
