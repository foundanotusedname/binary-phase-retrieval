import Pilot.PhaseRecovery.EncodingSize

/-! Horner evaluation in a bit-cost model. One multiplication and addition
are charged the square of the combined unsigned widths plus sign bits.
The bound accounts for the exact product before the signed digit is added. -/
namespace PhaseRecovery.Encoding
open Finset

def stepBits (q y a : ℤ) : ℕ :=
  q.natAbs.size + y.natAbs.size + a.natAbs.size + (q*y).natAbs.size +
    (a+q*y).natAbs.size + 5

def horner (B : ℤ) : {d : ℕ} → (Fin d → ℤ) → ℤ × ℕ
  | 0, _ => (0,0)
  | d+1, x =>
    let t := horner B (d := d) (fun j => x j.succ)
    let q := 6*B+1
    (x 0+q*t.1,t.2 + stepBits q t.1 (x 0) ^ 2)

theorem horner_eq {d : ℕ} (B : ℤ) (x : Fin d → ℤ) : (horner B x).1 = code B x := by
  induction d with
  | zero => simp [horner,code]
  | succ d ih => rw [horner,code_succ]; simp only [ih]

theorem radix_width {B : ℤ} (hB : 1 ≤ B) : (6*B+1).natAbs.size ≤ B.natAbs.size+3 := by
  have ht := Nat.lt_size_self B.natAbs
  apply Nat.size_le.mpr
  rw [pow_add]
  norm_num
  omega

theorem product_width {d : ℕ} {B : ℤ} (hB : 1 ≤ B) (x : Fin d → ℤ)
    (hx : ∀ i, |x i| ≤ B) :
    ((6*B+1)*code B x).natAbs.size ≤ (d+1)*(B.natAbs.size+3) := by
  rw [Int.natAbs_mul,Nat.size_le,add_mul,one_mul,pow_add]
  rw [Nat.mul_comm ((6*B+1).natAbs)]
  exact Nat.mul_lt_mul_of_lt_of_lt (Nat.size_le.mp (code_size hB x hx))
    (Nat.size_le.mp (radix_width hB))

theorem step_width {d : ℕ} {B : ℤ} (hB : 1 ≤ B) (x : Fin (d+1) → ℤ)
    (hx : ∀ i, |x i| ≤ B) :
    stepBits (6*B+1) (code B (fun i : Fin d => x i.succ)) (x 0) ≤
      5*((d+1)*(B.natAbs.size+3)+1) := by
  have ha : (x 0).natAbs.size ≤ B.natAbs.size := by
    apply Nat.size_le.mpr
    have h := hx 0
    rw [← Int.natCast_natAbs] at h
    exact lt_of_le_of_lt (show (x 0).natAbs ≤ B.natAbs by omega) (Nat.lt_size_self _)
  have hq := radix_width hB
  have ht := code_size hB (fun i : Fin d => x i.succ) (fun i => hx i.succ)
  have hp := product_width hB (fun i : Fin d => x i.succ) (fun i => hx i.succ)
  have hr := code_size hB x hx
  rw [code_succ] at hr
  unfold stepBits
  rw [Nat.succ_mul d] at hp hr ⊢
  omega

theorem horner_cost {d : ℕ} {B : ℤ} (hB : 1 ≤ B) (x : Fin d → ℤ)
    (hx : ∀ i, |x i| ≤ B) :
    (horner B x).2 ≤ d*(5*(d*(B.natAbs.size+3)+1))^2 := by
  induction d with
  | zero => simp [horner]
  | succ d ih =>
    rw [horner]
    simp only [horner_eq]
    rw [Nat.succ_mul d ((5*(_+1))^2)]
    apply Nat.add_le_add
    · refine (ih (fun i => x i.succ) (fun i => hx i.succ)).trans ?_
      gcongr
      omega
    · exact Nat.pow_le_pow_left (step_width hB x hx) 2

theorem encode_table_cost {d : ℕ} (S : Finset (Fin d → ℤ)) {B : ℤ}
    (hB : 1 ≤ B) (h : Box B S) :
    (S.image fun x => (horner B x).1) = S.image (code B) ∧
    (∑ x ∈ S, (horner B x).2) ≤ S.card * (d*(5*(d*(B.natAbs.size+3)+1))^2) := by
  refine ⟨by simp [horner_eq],?_⟩
  simpa using sum_le_sum (s := S) (fun x hx => horner_cost hB x (h x hx))

end PhaseRecovery.Encoding
#print axioms PhaseRecovery.Encoding.horner_eq
#print axioms PhaseRecovery.Encoding.product_width
#print axioms PhaseRecovery.Encoding.encode_table_cost

