import Mathlib.Algebra.Order.Ring.Abs
import Pilot.PhaseRecovery.Encoding
import Mathlib.Data.Nat.Size

namespace PhaseRecovery.Encoding

theorem code_magnitude {d : ℕ} {B : ℤ} (hB : 1 ≤ B) (x : Fin d → ℤ)
    (h : ∀ i, |x i| ≤ B) : |code B x| + 1 ≤ (6*B+1)^d := by
  induction d with
  | zero => simp [code]
  | succ d ih =>
    have hl := ih (fun i => x i.succ) (fun i => h i.succ)
    have hq : 0 ≤ 6*B+1 := by omega
    rw [code_succ,pow_succ]
    refine le_trans (add_le_add (abs_add_le _ _) le_rfl) ?_
    rw [abs_mul,abs_of_nonneg hq]
    linarith only [h 0,hB,mul_le_mul_of_nonneg_left hl hq]

theorem code_bit_budget {d b : ℕ} {B : ℤ} (hB : 1 ≤ B) (hb : B < 2^b)
    (x : Fin d → ℤ) (h : ∀ i, |x i| ≤ B) : (code B x).natAbs < 2^(d*(b+3)) := by
  have hq : 6*B+1 ≤ (2:ℤ)^(b+3) := by rw [pow_add]; linarith
  have hm := (code_magnitude hB x h).trans (pow_le_pow_left₀ (by omega) hq d)
  rw [← pow_mul,Nat.mul_comm] at hm
  have ht : |code B x| < (2:ℤ)^(d*(b+3)) := by omega
  rw [← Int.natCast_natAbs] at ht
  exact_mod_cast ht

theorem code_size {d : ℕ} {B : ℤ} (hB : 1 ≤ B) (x : Fin d → ℤ) (h : ∀ i, |x i| ≤ B) :
    (code B x).natAbs.size ≤ d*(B.natAbs.size+3) := by
  apply Nat.size_le.mpr
  apply code_bit_budget hB _ x h
  have ht : B.natAbs < 2^B.natAbs.size := Nat.size_le.mp le_rfl
  have he : (B.natAbs:ℤ) < (2:ℤ)^B.natAbs.size := by exact_mod_cast ht
  omega

end PhaseRecovery.Encoding
#print axioms PhaseRecovery.Encoding.code_size
