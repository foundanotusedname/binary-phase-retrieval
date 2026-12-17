import Pilot.PhaseRecovery.BitHorner
import Pilot.PhaseRecovery.Coordinates

namespace PhaseRecovery.Bits

/-- The remainder returned by the Boolean long division circuit. -/
theorem remainder_spec (d x : List Bool) (hd : 0 < value d) :
    value (divide d x).2.1 = value x % value d ∧
    (divide d x).2.1.length = d.length ∧ (divide d x).2.2 = x.length*(4*d.length+3) := by
  obtain ⟨he,hr,_,hl,hc⟩ := divide_spec d x hd
  refine ⟨?_,hl,hc⟩
  conv_rhs => rw [he,Nat.mul_add_mod,Nat.mod_eq_of_lt hr]

/-- For a subtraction, form x+q-y first. In both branches the dividend
    is less than 2q. The same long division circuit reduces both. -/
def cyclicOp (sub : Bool) (d x y : List Bool) : List Bool × ℕ :=
  let a := plus x (if sub then d else y)
  let b := minus a.1 (y++[false])
  let z := if sub then b.1 else a.1
  let r := divide d z
  (r.2.1,r.2.2+a.2+b.2.2+3*d.length+4)

theorem cyclicOp_spec (sub : Bool) (d x y : List Bool) (_hx : value x < value d)
    (hy : value y < value d) (hl : x.length = d.length) (hk : y.length = d.length) :
    value (cyclicOp sub d x y).1 = (if sub then value x + value d - value y else value x + value y) % value d ∧
      (cyclicOp sub d x y).1.length = d.length ∧ (cyclicOp sub d x y).2 ≤ 12*(d.length+1)^2 := by
  let a := plus x (if sub then d else y)
  let b := minus a.1 (y++[false])
  let z := if sub then b.1 else a.1
  have hh : (if sub then d else y).length ≤ x.length := by split <;> omega
  obtain ⟨ha,hs,hc⟩ := plus_spec x _ hh
  change value a.1 = _ at ha
  change a.1.length = _ at hs
  change a.2 = _ at hc
  have he : value (y++[false]) = value y := by simp [append_value,value]
  obtain ⟨hb,hv,hm,hn⟩ := minus_spec a.1 (y++[false]) (by simp [hs,hl,hk])
  rw [he] at hb hv
  have hz : z.length = d.length+1 := by unfold z b; split <;> simp only [hm,hs,hl]
  have ht : value z = (if sub then value x + value d - value y else value x + value y) := by
    by_cases hu : sub = true
    · rw [if_pos hu] at ha
      have hh' := hv (hb.mpr (by omega))
      simp only [z,b,hu,if_true,hh',ha]
    · rw [if_neg hu] at ha
      simp only [z,if_neg hu,ha]
  obtain ⟨hr,hrl,hrc⟩ := remainder_spec d z (by omega)
  rw [ht] at hr
  refine ⟨hr,hrl,?_⟩
  change (divide d z).2.2+a.2+b.2.2+3*d.length+4 ≤ _
  rw [hrc,hz,hc,show b.2.2 = a.1.length from hn,hs,hl]
  nlinarith

theorem cyclic_bits {q : ℕ} [NeZero q] (sub : Bool) (x y : ZMod q) :
    let r := cyclicOp sub (encode q.size q) (encode q.size x.val) (encode q.size y.val)
    value r.1 = (if sub then x-y else x+y).val ∧ r.1.length = q.size ∧ r.2 ≤ 12*(q.size+1)^2 := by
  obtain ⟨hd,hq⟩ := encode_size q
  obtain ⟨hl,hx⟩ := encode_spec q.size x.val (x.val_lt.trans (Nat.lt_size_self q))
  obtain ⟨hk,hy⟩ := encode_spec q.size y.val (y.val_lt.trans (Nat.lt_size_self q))
  have h := cyclicOp_spec sub (encode q.size q) (encode q.size x.val) (encode q.size y.val)
    (by rw [hx,hq];exact x.val_lt) (by rw [hy,hq];exact y.val_lt) (hl.trans hd.symm) (hk.trans hd.symm)
  rw [hx,hy,hq,hd] at h
  refine ⟨h.1.trans ?_,h.2⟩
  cases sub
  · exact (ZMod.val_add x y).symm
  · have hm : y.val ≤ x.val + q := y.val_lt.le.trans (Nat.le_add_left _ _)
    change (x.val + q - y.val) % q = (x-y).val
    rw [← ZMod.val_natCast,Nat.cast_sub hm,Nat.cast_add,ZMod.natCast_self,add_zero,
      ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]

set_option maxHeartbeats 1000000 in
theorem integer_bits (sub : Bool) (x y : ℤ) {w : ℕ}
    (hx : x.natAbs.size ≤ w) (hy : y.natAbs.size ≤ w) :
    let a := literal (w+1) x
    let b := literal (w+1) y
    let r := if sub then wordSub (w+1) a b else wordAdd (w+1) a b
    readInt r.1 = (if sub then x-y else x+y) ∧ r.1.2.length = w+1 ∧ r.2 ≤ unitCost (w+1) := by
  have ha := represents_literal (word_of_size (hx.trans (Nat.le_succ w)))
  have hb := represents_literal (word_of_size (hy.trans (Nat.le_succ w)))
  have ht := add_lt_add (word_of_size hx) (word_of_size hy)
  rw [← two_mul,← pow_succ'] at ht
  have hminus := represents_sub ha hb ((abs_sub x y).trans_lt ht)
  have hplus := represents_add ha hb ((abs_add_le x y).trans_lt ht)
  cases sub
  · exact ⟨hplus.1,hplus.2.1,by simpa only [zero_add,one_mul] using hplus.2.2⟩
  · exact ⟨hminus.1,hminus.2.1,by simpa only [zero_add,one_mul] using hminus.2.2⟩

end PhaseRecovery.Bits
#print axioms PhaseRecovery.Bits.integer_bits
#print axioms PhaseRecovery.Bits.cyclic_bits
