import Pilot.PhaseRecovery.BitDivision
import Pilot.PhaseRecovery.MeterSweep

namespace PhaseRecovery.Bits

abbrev Signed := Bool × List Bool

def sign (b : Bool) : ℤ := if b then -1 else 1

def readInt (s : Signed) : ℤ := sign s.1 * value s.2

def pack (w : ℕ) (z : ℤ) : Signed := (decide (z < 0),encode w z.natAbs)

theorem sign_mul (b c : Bool) : sign (b ^^ c) = sign b * sign c := by
  cases b <;> cases c <;> decide

theorem sign_abs (b : Bool) : (sign b).natAbs = 1 := by cases b <;> decide

theorem read_abs (s : Signed) : (readInt s).natAbs = value s.2 := by
  rw [readInt,Int.natAbs_mul,sign_abs,one_mul,Int.natAbs_natCast]

theorem pack_spec (w : ℕ) (z : ℤ) (h : z.natAbs.size ≤ w) :
    readInt (pack w z) = z ∧ (pack w z).2.length = w := by
  obtain ⟨hl,hv⟩ := encode_spec w z.natAbs (Nat.size_le.mp h)
  simp only [pack,readInt,hv,hl,and_true,sign,decide_eq_true_eq]
  split
  · next hz => rw [neg_one_mul,Int.natCast_natAbs,abs_of_neg hz,neg_neg]
  · next hz => rw [one_mul,Int.natCast_natAbs,abs_of_nonneg (not_lt.mp hz)]

def signedProduct (x y : Signed) : Signed × ℕ :=
  let t := product x.2 y.2
  ((x.1 ^^ y.1,t.1),t.2+1)

theorem signedProduct_spec (x y : Signed) :
    readInt (signedProduct x y).1 = readInt x * readInt y ∧
      (signedProduct x y).2 ≤ (x.2.length+y.2.length+1)^2 := by
  obtain ⟨hv,_,hc⟩ := product_spec x.2 y.2
  simp only [signedProduct,readInt,hv,sign_mul,Nat.cast_mul]
  exact ⟨by ring,by nlinarith [Nat.zero_le x.2.length,Nat.zero_le y.2.length]⟩

def signedDivide (d x : Signed) : Signed × ℕ :=
  let t := divide d.2 x.2
  ((x.1 ^^ d.1,t.1),t.2.2+1)

theorem signedDivide_spec (d x : Signed) (hd : readInt d ≠ 0) (hx : readInt d ∣ readInt x) :
    readInt (signedDivide d x).1 = readInt x / readInt d ∧
      (signedDivide d x).2 ≤ 4*(d.2.length+x.2.length+1)^2 := by
  have hp : 0 < value d.2 := by rw [← read_abs]; omega
  have hh : value d.2 ∣ value x.2 := by
    rw [← read_abs,← read_abs]
    obtain ⟨k,hk⟩ := hx
    rw [hk,Int.natAbs_mul]
    exact dvd_mul_right _ _
  obtain ⟨_,hrem⟩ := divide_exact d.2 x.2 hp hh
  obtain ⟨he,_,_,_,hc⟩ := divide_spec d.2 x.2 hp
  rw [hrem,add_zero] at he
  have he' : readInt (signedDivide d x).1 * readInt d = readInt x := by
    simp only [signedDivide,readInt,sign_mul]
    have ht : sign d.1 * sign d.1 = 1 := by cases h : d.1 <;> decide
    conv_rhs => rw [he,Nat.cast_mul]
    calc
      _ = (sign d.1 * sign d.1) * (sign x.1 * (↑(value d.2) * ↑(value (divide d.2 x.2).1))) := by ring
      _ = _ := by rw [ht,one_mul]
  refine ⟨?_,?_⟩
  · apply mul_right_cancel₀ hd
    rw [he',Int.ediv_mul_cancel hx]
  · simp only [signedDivide,hc]
    nlinarith [Nat.zero_le d.2.length,Nat.zero_le x.2.length]

end PhaseRecovery.Bits
#print axioms PhaseRecovery.Bits.signedProduct_spec
#print axioms PhaseRecovery.Bits.signedDivide_spec
