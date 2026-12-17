import Pilot.PhaseRecovery.BitProduct

namespace PhaseRecovery.Bits

/-- Discard the extra leading bit after a division step. -/
def trim : ℕ → List Bool → List Bool
  | 0,_ => []
  | _+1,[] => []
  | n+1,x::xs => x::trim n xs

theorem trim_spec (w : ℕ) (x : List Bool) (hw : w ≤ x.length) (hv : value x < 2^w) :
    (trim w x).length = w ∧ value (trim w x) = value x := by
  induction w generalizing x with
  | zero => rw [pow_zero] at hv; simp [trim,value,show value x = 0 by omega]
  | succ w ih =>
    cases x with
    | nil => simp at hw
    | cons a as =>
      rw [value,pow_succ] at hv
      rw [List.length_cons] at hw
      obtain ⟨hl,he⟩ := ih as (by omega) (by omega)
      simp only [trim,List.length_cons,hl,value,he,and_self]

/-- The remainder stays strictly below the divisor, even if either input
    has additional leading zeroes. -/
def divide (d : List Bool) : List Bool → List Bool × List Bool × ℕ
  | [] => ([],zeros d.length,0)
  | b::bs =>
    let t := divide d bs
    let x := b::t.2.1
    let a := minus x (d++[false])
    let r := if a.2.1 then a.1 else x
    (a.2.1::t.1,trim d.length r,t.2.2+a.2.2+3*d.length+2)

set_option maxHeartbeats 600000 in
theorem divide_spec (d x : List Bool) (hd : 0 < value d) :
    let r := divide d x
    value x = value d * value r.1 + value r.2.1 ∧ value r.2.1 < value d ∧
      r.1.length = x.length ∧ r.2.1.length = d.length ∧ r.2.2 = x.length*(4*d.length+3) := by
  induction x with
  | nil => simp [divide,value,(zeros_spec _).1,(zeros_spec _).2,hd]
  | cons b bs ih =>
    let t := divide d bs
    let y := b::t.2.1
    let a := minus y (d++[false])
    let r := if a.2.1 then a.1 else y
    obtain ⟨he,hl,hq,hr,hc⟩ := ih
    have hw : y.length = d.length+1 := by rw [show y = b::t.2.1 from rfl,List.length_cons,show t.2.1.length = d.length from hr]
    have hv : value y = b.toNat + 2 * value t.2.1 := rfl
    have h2 : value y < 2*value d := by have := digit_bound b; change value t.2.1 < _ at hl; omega
    have hpad : value (d++[false]) = value d := by simp [append_value,value]
    obtain ⟨hc',hs,ha,hcost⟩ := minus_spec y (d++[false]) (by simp [hw])
    rw [hpad] at hc' hs
    have hstep : value y = value d * a.2.1.toNat + value r ∧ value r < value d ∧ r.length = d.length+1 := by
      change a.2.1 = true ↔ value d ≤ value y at hc'
      cases hh : a.2.1
      · have hy : value y < value d := lt_of_not_ge fun z => Bool.false_ne_true (hh.symm.trans (hc'.mpr z))
        simp [r,hh,hy,hw]
      · have hy := hc'.mp hh
        have hex : value a.1 = value y - value d := hs hh
        have hax : a.1.length = d.length+1 := ha.trans hw
        simp only [r,hh,if_true,hax,Bool.toNat_true,mul_one,hex]
        have hlt : value y - value d < value d := by omega
        have had : value d + (value y - value d) = value y := Nat.add_sub_of_le hy
        exact ⟨had.symm,hlt,trivial⟩
    obtain ⟨hlen,hval⟩ := trim_spec d.length r (by omega) (hstep.2.1.trans (value_bound d))
    change value (b::bs) = value d * value (a.2.1::t.1) + value (trim d.length r) ∧
      value (trim d.length r) < _ ∧ (a.2.1::t.1).length = _ ∧ (trim d.length r).length = _ ∧
      t.2.2+a.2.2+3*d.length+2 = _
    rw [hval,value,value,List.length_cons,List.length_cons,show t.1.length = bs.length from hq,
      show a.2.2 = y.length from hcost,hw,show t.2.2 = _ from hc]
    refine ⟨?_,hstep.2.1,rfl,hlen,by ring⟩
    change value bs = value d * value t.1 + value t.2.1 at he
    linarith only [hv,hstep.1,he]

theorem divide_exact (d x : List Bool) (hd : 0 < value d) (h : value d ∣ value x) :
    value (divide d x).1 = value x / value d ∧ value (divide d x).2.1 = 0 := by
  obtain ⟨he,hl,_⟩ := divide_spec d x hd
  have hq : value x / value d = value (divide d x).1 := by
    conv_lhs => rw [he,add_comm,Nat.add_mul_div_left _ _ hd,Nat.div_eq_of_lt hl,zero_add]
  have hz := Nat.mul_div_cancel' h
  rw [hq] at hz
  exact ⟨hq.symm,by omega⟩

end PhaseRecovery.Bits
#print axioms PhaseRecovery.Bits.divide_spec
#print axioms PhaseRecovery.Bits.divide_exact
