import Pilot.PhaseRecovery.BitSum

namespace PhaseRecovery.Bits

abbrev Word := Signed × ℕ

def unitCost (w : ℕ) := 20*(w+1)^2

def Represents (w : ℕ) (x : Word) (z : ℤ) (m : ℕ) : Prop :=
  readInt x.1 = z ∧ x.1.2.length = w ∧ x.2 ≤ m*unitCost w

def literal (w : ℕ) (z : ℤ) : Word := (pack w z,0)

theorem represents_literal {w : ℕ} {z : ℤ} (hz : |z| < (2:ℤ)^w) :
    Represents w (literal w z) z 0 := by
  rw [← Int.natCast_natAbs] at hz
  obtain ⟨he,hl⟩ := pack_spec w z (Nat.size_le.mpr (by exact_mod_cast hz))
  exact ⟨he,hl,Nat.zero_le _⟩

def wordAdd (w : ℕ) (x y : Word) : Word :=
  let r := combine x.1 y.1
  (narrow w r.1,x.2+y.2+(r.2+w+1))

def wordSub (w : ℕ) (x y : Word) : Word := wordAdd w x (flipSign y.1,y.2)

def wordMul (w : ℕ) (x y : Word) : Word :=
  let r := signedProduct x.1 y.1
  (narrow w r.1,x.2+y.2+(r.2+w+1))

def wordDiv (d x : Word) : Word :=
  let r := signedDivide d.1 x.1
  (r.1,d.2+x.2+r.2)

variable {w m n : ℕ} {x y : Word} {a b : ℤ}

theorem sum_cost (hx : x.2 ≤ m*unitCost w) (hy : y.2 ≤ n*unitCost w)
    {t : ℕ} (ht : t ≤ unitCost w) : x.2+y.2+t ≤ (m+n+1)*unitCost w := by
  rw [Nat.add_mul,Nat.add_mul,Nat.one_mul]
  exact Nat.add_le_add (Nat.add_le_add hx hy) ht

theorem represents_add (hx : Represents w x a m) (hy : Represents w y b n)
    (hb : |a+b| < (2:ℤ)^w) : Represents w (wordAdd w x y) (a+b) (m+n+1) := by
  obtain ⟨he,hl,hc⟩ := combine_spec x.1 y.1 (hy.2.1.trans hx.2.1.symm)
  rw [hx.1,hy.1] at he
  rw [hx.2.1] at hl hc
  obtain ⟨he',hl'⟩ := narrow_spec w (combine x.1 y.1).1 (by omega) (by rwa [he])
  refine ⟨he'.trans he,hl',sum_cost hx.2.2 hy.2.2 (t := (combine x.1 y.1).2+w+1) ?_⟩
  unfold unitCost
  nlinarith

theorem represents_sub (hx : Represents w x a m) (hy : Represents w y b n)
    (hb : |a-b| < (2:ℤ)^w) : Represents w (wordSub w x y) (a-b) (m+n+1) := by
  rw [sub_eq_add_neg] at hb ⊢
  have h : Represents w (flipSign y.1,y.2) (-b) n :=
    ⟨(flipSign_spec _).trans (congrArg Neg.neg hy.1),hy.2.1,hy.2.2⟩
  exact represents_add hx h hb

theorem represents_mul (hx : Represents w x a m) (hy : Represents w y b n)
    (hb : |a*b| < (2:ℤ)^w) : Represents w (wordMul w x y) (a*b) (m+n+1) := by
  obtain ⟨he,hc⟩ := signedProduct_spec x.1 y.1
  have hl : (signedProduct x.1 y.1).1.2.length = w+w :=
    (product_spec x.1.2 y.1.2).2.1.trans (congrArg₂ (· + ·) hx.2.1 hy.2.1)
  rw [hx.1,hy.1] at he
  rw [hx.2.1,hy.2.1] at hc
  obtain ⟨he',hl'⟩ := narrow_spec w (signedProduct x.1 y.1).1 (by omega) (by rwa [he])
  refine ⟨he'.trans he,hl',sum_cost hx.2.2 hy.2.2 (t := (signedProduct x.1 y.1).2+w+1) ?_⟩
  unfold unitCost
  nlinarith

theorem represents_div (hx : Represents w x a m) (hy : Represents w y b n)
    (hne : a ≠ 0) (hd : a ∣ b) : Represents w (wordDiv x y) (b/a) (m+n+1) := by
  obtain ⟨he,hc⟩ := signedDivide_spec x.1 y.1 (by rwa [hx.1]) (by rwa [hx.1,hy.1])
  have hn : 0 < value x.1.2 := by
    rw [← read_abs,hx.1]
    exact Int.natAbs_pos.mpr hne
  have hl : (signedDivide x.1 y.1).1.2.length = w :=
    (divide_spec x.1.2 y.1.2 hn).2.2.1.trans hy.2.1
  rw [hx.1,hy.1] at he
  rw [hx.2.1,hy.2.1] at hc
  refine ⟨he,hl,sum_cost hx.2.2 hy.2.2 (t := (signedDivide x.1 y.1).2) ?_⟩
  unfold unitCost
  nlinarith

end PhaseRecovery.Bits
#print axioms PhaseRecovery.Bits.represents_add
#print axioms PhaseRecovery.Bits.represents_mul
#print axioms PhaseRecovery.Bits.represents_div
