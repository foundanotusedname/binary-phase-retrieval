import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

namespace PhaseRecovery.Switch

def radix (s : ℕ) := 7*(s^2+1)^3
def weight (s j : ℕ) := 1+radix s*j+(radix s)^2*j^2+(radix s)^3*j^3
def top (s : ℕ) := weight s (s^2+1)
def modulus (s : ℕ) := 8*s*top s+1
def label (s i : ℕ) : ZMod (modulus s) := (weight s (i+1) : ℕ)

theorem weight_strict (s : ℕ) : StrictMono (weight s) := by
  intro i j hij
  have h : 0 < radix s := by unfold radix; positivity
  exact Nat.add_lt_add_of_lt_of_le (Nat.add_lt_add_of_lt_of_le
    (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hij h) 1)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hij.le 2)))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hij.le 3))

theorem weight_pos (s i : ℕ) : 0 < weight s i := by unfold weight; omega

theorem six_lt (s : ℕ) (hs : 2 ≤ s) : 6 * top s < modulus s := by
  unfold modulus
  have h := Nat.mul_le_mul_right (top s) (show 6 ≤ 8*s by omega)
  omega

theorem modulus_coprime (s : ℕ) : (modulus s).Coprime s := by
  unfold modulus
  rw [show 8*s*top s = 8*top s*s by ring, Nat.coprime_comm]
  simp [Nat.coprime_add_mul_right_right,add_comm]

theorem lift_mod {s x y : ℕ} (hs : 2 ≤ s) (hx : x ≤ 6*top s) (hy : y ≤ 6*top s)
    (he : (x : ZMod (modulus s)) = (y : ZMod (modulus s))) : x = y := by
  rwa [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt (hx.trans_lt (six_lt s hs)),
    Nat.mod_eq_of_lt (hy.trans_lt (six_lt s hs))] at he

theorem weight_le {s i : ℕ} (hi : i ≤ s^2) : weight s (i+1) ≤ top s :=
  (weight_strict s).monotone (Nat.add_le_add_right hi 1)

theorem label_inj {s i j : ℕ} (hs : 2 ≤ s) (hi : i ≤ s^2) (hj : j ≤ s^2)
    (he : label s i = label s j) : i = j := by
  have h := lift_mod (x := weight s (i+1)) (y := weight s (j+1)) hs
    (by have := weight_le hi; omega) (by have := weight_le hj; omega) he
  exact Nat.add_right_cancel ((weight_strict s).injective h)

theorem opposite_ne {s i j : ℕ} (hs : 2 ≤ s) (hi : i ≤ s^2) (hj : j ≤ s^2) :
    label s i ≠ -label s j := by
  intro he
  have e : ((weight s (i+1)+weight s (j+1) : ℕ) : ZMod (modulus s)) = ((0 : ℕ) : ZMod (modulus s)) := by
    rw [Nat.cast_add,Nat.cast_zero]
    exact eq_neg_iff_add_eq_zero.mp he
  have h := lift_mod hs (by have := weight_le hi; have := weight_le hj; omega) (Nat.zero_le _) e
  have := weight_pos s (i+1)
  omega

theorem miss_pos {s i : ℕ} (hs : 2 ≤ s) (hi : i < s^2) :
    label s i ≠ label s 0 - label s (s^2) - label s (s^2) := by
  intro he
  have hh : label s i + label s (s^2) + label s (s^2) = label s 0 := by
    rw [he,sub_add_cancel,sub_add_cancel]
  have h₁ : weight s (i+1) ≤ top s := weight_le hi.le
  have h₂ : weight s (0+1) < top s := weight_strict s (by nlinarith : 0+1 < s^2+1)
  have e : ((weight s (i+1)+top s+top s : ℕ) : ZMod (modulus s)) = (weight s (0+1) : ℕ) := by
    rw [Nat.cast_add,Nat.cast_add]; exact hh
  have := lift_mod hs (by omega) (by omega) e
  omega

theorem miss_neg {s i : ℕ} (hs : 2 ≤ s) (hi : i < s^2) :
    -label s i ≠ label s 0 - label s (s^2) - label s (s^2) := by
  intro he
  have hh : label s 0 + label s i = label s (s^2) + label s (s^2) := by
    rw [← neg_neg (label s i),he]; abel
  have h₁ : weight s (i+1) < top s := weight_strict s (Nat.add_lt_add_right hi 1)
  have h₂ : weight s (0+1) ≤ top s := weight_le (Nat.zero_le _)
  have e : ((weight s (0+1)+weight s (i+1) : ℕ) : ZMod (modulus s)) = ((top s+top s : ℕ) : ZMod (modulus s)) := by
    rw [Nat.cast_add,Nat.cast_add]; exact hh
  have := lift_mod hs (by omega) (by omega) e
  omega

end PhaseRecovery.Switch

