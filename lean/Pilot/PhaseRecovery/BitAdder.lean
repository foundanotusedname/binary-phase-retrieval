import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace PhaseRecovery.Bits

/-- Least significant bit first. Leading zeroes are allowed. -/
def value : List Bool → ℕ
  | [] => 0
  | x::xs => x.toNat + 2*value xs

theorem digit_bound (x : Bool) : x.toNat < 2 := by cases x <;> decide

theorem value_bound (x : List Bool) : value x < 2^x.length := by
  induction x with
  | nil => simp [value]
  | cons a x ih =>
    rw [value,List.length_cons,pow_succ]
    have := digit_bound a
    omega

def out (a b c : Bool) := (a ^^ b) ^^ c

def carry (a b c : Bool) := (a && b) || ((a ^^ b) && c)

theorem cell (a b c : Bool) :
    (out a b c).toNat + 2*(carry a b c).toNat = a.toNat+b.toNat+c.toNat := by
  cases a <;> cases b <;> cases c <;> decide

/-- A width-w ripple adder. It returns the w low bits and the overflow bit.
    The third component counts invocations of the fixed Boolean cell. -/
def ripple : List Bool → List Bool → Bool → List Bool × Bool × ℕ
  | [],_,c => ([],c,0)
  | a::as,bs,c =>
    let b := bs.headD false
    let t := ripple as bs.tail (carry a b c)
    (out a b c :: t.1,t.2.1,t.2.2+1)

theorem ripple_spec (x y : List Bool) (c : Bool) (h : y.length ≤ x.length) :
    let r := ripple x y c
    value r.1 + 2^x.length*r.2.1.toNat = value x + value y + c.toNat ∧
      r.1.length = x.length ∧ r.2.2 = x.length := by
  induction x generalizing y c with
  | nil =>
    have hy : y = [] := List.length_eq_zero_iff.mp (by simpa using h)
    subst y
    simp [ripple,value]
  | cons a xs ih =>
    have hy : y.tail.length ≤ xs.length := by rw [List.length_tail]; simp only [List.length_cons] at h; omega
    have hx : value y = (y.headD false).toNat + 2 * value y.tail := by
      cases y <;> simp [value]
    obtain ⟨hs,hl,hw⟩ := ih y.tail (carry a (y.headD false) c) hy
    dsimp only [ripple]
    simp only [List.length_cons,hl,hw,and_true,value,pow_succ]
    rw [hx]
    linarith only [hs,cell a (y.headD false) c]

def inverse (x : List Bool) := x.map (!·)

theorem inverse_spec (x : List Bool) : (inverse x).length = x.length ∧
    value (inverse x) + value x + 1 = 2^x.length := by
  induction x with
  | nil => simp [inverse,value]
  | cons a xs ih =>
    have h : (!a).toNat + a.toNat = 1 := by cases a <;> decide
    rw [show inverse (a::xs) = (!a)::inverse xs from rfl,List.length_cons,List.length_cons,
      ih.1,pow_succ,value,value]
    exact ⟨rfl,by linarith only [ih.2,h]⟩

def minus (x y : List Bool) := ripple x (inverse y) true

theorem minus_spec (x y : List Bool) (h : y.length = x.length) :
    let r := minus x y
    (r.2.1 = true ↔ value y ≤ value x) ∧
    (r.2.1 = true → value r.1 = value x - value y) ∧ r.1.length = x.length ∧ r.2.2 = x.length := by
  obtain ⟨hl,he⟩ := inverse_spec y
  rw [h] at hl he
  obtain ⟨ha,hb,hc⟩ := ripple_spec x (inverse y) true hl.le
  let r := minus x y
  change value r.1 + 2^x.length*r.2.1.toNat = value x + value (inverse y) + 1 at ha
  have hr : r.1.length = x.length := hb
  have ht := value_bound r.1
  rw [hr] at ht
  change (r.2.1 = true ↔ _) ∧ (r.2.1 = true → value r.1 = _) ∧ _
  refine ⟨?_,?_,hb,hc⟩
  · cases h' : r.2.1 <;> simp only [h',Bool.toNat_false,Bool.toNat_true,mul_one,mul_zero] at ha <;> simp <;> omega
  · intro h'
    simp only [h',Bool.toNat_true,mul_one] at ha
    omega

def zeros (w : ℕ) := List.replicate w false

theorem zeros_spec (w : ℕ) : (zeros w).length = w ∧ value (zeros w) = 0 := by
  induction w with
  | zero => simp [zeros,value]
  | succ w ih =>
    rw [show zeros (w+1) = false::zeros w from List.replicate_succ,List.length_cons,value,ih.1,ih.2]
    simp

def low (n : ℕ) : Bool := decide (n % 2 = 1)

theorem low_eq (n : ℕ) : (low n).toNat = n % 2 := by
  unfold low
  by_cases h : n % 2 = 1
  · simp [h]
  · simp [show n%2 = 0 by omega]

def encode : ℕ → ℕ → List Bool
  | 0,_ => []
  | w+1,n => low n :: encode w (n/2)

theorem encode_spec (w n : ℕ) (h : n < 2^w) : (encode w n).length = w ∧ value (encode w n) = n := by
  induction w generalizing n with
  | zero => simp only [pow_zero] at h; simp [encode,value,show n=0 by omega]
  | succ w ih =>
    rw [pow_succ] at h
    obtain ⟨hl,hv⟩ := ih (n/2) (by omega)
    rw [encode,List.length_cons,value,hl,hv,low_eq]
    omega

theorem encode_size (n : ℕ) : (encode n.size n).length = n.size ∧ value (encode n.size n) = n :=
  encode_spec _ _ (Nat.lt_size_self n)

end PhaseRecovery.Bits
#print axioms PhaseRecovery.Bits.ripple_spec
#print axioms PhaseRecovery.Bits.minus_spec
#print axioms PhaseRecovery.Bits.encode_size
