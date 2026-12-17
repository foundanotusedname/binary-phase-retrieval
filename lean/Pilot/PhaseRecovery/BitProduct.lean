import Pilot.PhaseRecovery.BitAdder

namespace PhaseRecovery.Bits

def plus (x y : List Bool) :=
  let t := ripple x y false
  (t.1 ++ [t.2.1],t.2.2)

theorem append_value (x y : List Bool) : value (x++y) = value x + 2^x.length*value y := by
  induction x with
  | nil => simp [value]
  | cons a xs ih => rw [List.cons_append,value,value,List.length_cons,ih,pow_succ]; ring

theorem plus_spec (x y : List Bool) (h : y.length ≤ x.length) :
    value (plus x y).1 = value x + value y ∧ (plus x y).1.length = x.length+1 ∧
      (plus x y).2 = x.length := by
  obtain ⟨hs,hl,hw⟩ := ripple_spec x y false h
  simp only [plus,append_value,List.length_append,List.length_singleton,value,hl,hw,
    mul_zero,add_zero,hs,Bool.toNat_false,and_self]

/-- Shift and add. Product width is exactly the sum of the two input widths.
    At each step the remaining shifted accumulator fits the requested width. -/
def product (x : List Bool) : List Bool → List Bool × ℕ
  | [] => (zeros x.length,0)
  | b::bs =>
    let r := product x bs
    let a := if b then x else zeros x.length
    let u := ripple (false :: r.1) a false
    (u.1,r.2+u.2.2+x.length)

theorem product_spec (x y : List Bool) :
    value (product x y).1 = value x * value y ∧
    (product x y).1.length = x.length + y.length ∧
    (product x y).2 ≤ y.length*(2*x.length + y.length) := by
  induction y with
  | nil => simp [product,(zeros_spec _).1,(zeros_spec _).2,value]
  | cons b bs ih =>
    let a := if b then x else zeros x.length
    let s := false :: (product x bs).1
    let r := ripple s a false
    have hl : a.length = x.length := by cases b <;> simp [a,(zeros_spec _).1]
    have hv : value a = value x * b.toNat := by cases b <;> simp [a,(zeros_spec _).2]
    have hs : s.length = x.length + bs.length + 1 := by simp only [s,List.length_cons,ih.2.1]
    obtain ⟨ht,hr,hw⟩ := ripple_spec s a false (by omega)
    have he : value r.1 + 2^s.length*r.2.1.toNat = value x * value (b::bs) := by
      rw [ht,hv,show value s = 0+2*value (product x bs).1 from rfl,ih.1,value,Bool.toNat_false]
      ring
    have hb : value x * value (b::bs) < 2^s.length := by
      rw [hs,Nat.add_assoc,pow_add]
      exact Nat.mul_lt_mul_of_lt_of_lt (value_bound x) (value_bound (b::bs))
    have hz : r.2.1 = false := by
      cases hh : r.2.1
      · rfl
      · rw [hh,Bool.toNat_true,mul_one] at he; omega
    rw [hz,Bool.toNat_false,mul_zero,add_zero] at he
    change value r.1 = _ ∧ r.1.length = _ ∧ (product x bs).2+r.2.2+x.length ≤ _
    refine ⟨he,hr.trans (by rw [hs,List.length_cons,Nat.add_assoc]),?_⟩
    rw [show r.2.2 = s.length from hw,hs,List.length_cons]
    nlinarith only [ih.2.2,Nat.zero_le bs.length]

end PhaseRecovery.Bits
#print axioms PhaseRecovery.Bits.product_spec
