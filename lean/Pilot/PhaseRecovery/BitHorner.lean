import Pilot.PhaseRecovery.BitOps
import Pilot.PhaseRecovery.ReductionSize

open Finset
namespace PhaseRecovery.Bits
open Encoding

theorem word_of_size {w : ℕ} {z : ℤ} (hs : z.natAbs.size ≤ w) : |z| < (2:ℤ)^w := by
  rw [← Int.natCast_natAbs]
  exact_mod_cast Nat.size_le.mp hs

/-- Evaluate a radix encoding from the input digits using only signed bit strings. -/
def hornerBits (w : ℕ) (q : Signed) : {d : ℕ} → (Fin d → Signed) → Word
  | 0,_ => literal w 0
  | d+1,x =>
    let z := hornerBits w q (d := d) (fun j => x j.succ)
    wordAdd w (x 0,0) (wordMul w (q,0) z)

set_option maxHeartbeats 700000 in
theorem hornerBits_spec {B : ℤ} (hB : 1 ≤ B) {w d : ℕ} (hw : d*(B.natAbs.size+3) ≤ w)
    (x : Fin d → ℤ) (hx : ∀ i, |x i| ≤ B) :
    Represents w (hornerBits w (pack w (6*B+1)) (fun i => pack w (x i))) (code B x) (2*d) := by
  induction d with
  | zero =>
    have h : code B x = 0 := by simp [code]
    rw [hornerBits,h,mul_zero]
    exact represents_literal (by rw [abs_zero]; positivity)
  | succ d ih =>
    have hm := product_width hB (fun i : Fin d => x i.succ) (fun i => hx i.succ)
    have hz := code_size hB x hx
    have hs : d*(B.natAbs.size+3) ≤ w := (Nat.mul_le_mul_right _ (Nat.le_succ d)).trans hw
    have hq : B.natAbs.size+3 ≤ w := by rw [Nat.succ_mul] at hw; omega
    have ha : (x 0).natAbs.size ≤ w := by
      apply Nat.size_le.mpr
      have ht := hx 0
      rw [← Int.natCast_natAbs] at ht
      have hlt := Nat.lt_size_self B.natAbs
      exact lt_of_lt_of_le (show (x 0).natAbs < 2^B.natAbs.size by omega)
        (Nat.pow_le_pow_right (by decide) (by omega))
    have hprev := ih hs (fun i => x i.succ) (fun i => hx i.succ)
    have hprod := represents_mul (represents_literal (word_of_size ((radix_width hB).trans hq)))
      hprev (word_of_size (hm.trans hw))
    rw [code_succ] at hz ⊢
    rw [show 2*(d+1) = 0+(0+2*d+1)+1 by omega]
    have ht := represents_add (represents_literal (word_of_size ha)) hprod (word_of_size (hz.trans hw))
    exact ht

def gridWidth {d : ℕ} (S : Finset (Fin d → ℤ)) := d*(latticeLength S+3)

def codeBits {d : ℕ} (S : Finset (Fin d → ℤ)) (x : Fin d → ℤ) :=
  let w := gridWidth S
  hornerBits w (pack w (6*radius S+1)) (fun i => pack w (x i))

theorem bit_table {d : ℕ} (S : Finset (Fin d → ℤ)) :
    S.image (fun x => readInt (codeBits S x).1) = S.image (code (radius S)) ∧
    (∑ x ∈ S, (codeBits S x).2) ≤ latticeLength S * (2*d*unitCost (gridWidth S)) := by
  have hw : d*((radius S).natAbs.size+3) ≤ gridWidth S :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right (radius_width S) _)
  have h (x) (hx : x ∈ S) := hornerBits_spec (radius_pos S) hw x (box_radius S x hx)
  refine ⟨image_congr (fun x hx => (h x hx).1),?_⟩
  have hv := sum_le_sum (s := S) (fun x hx => (h x hx).2.2)
  rw [sum_const,smul_eq_mul] at hv
  exact hv.trans (Nat.mul_le_mul_right _ (grid_count S))

end PhaseRecovery.Bits
#print axioms PhaseRecovery.Bits.hornerBits_spec
#print axioms PhaseRecovery.Bits.bit_table
