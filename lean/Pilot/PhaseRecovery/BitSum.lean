import Pilot.PhaseRecovery.PivotBits

namespace PhaseRecovery.Bits

/-- Addition at a common input width. The possible carry is retained.
    The opposite-sign case uses the no-borrow flag to select the magnitude. -/
def combine (x y : Signed) : Signed × ℕ :=
  if x.1 = y.1 then
    let u := plus x.2 y.2
    ((x.1,u.1),u.2+1)
  else
    let u := minus x.2 y.2
    let v := minus y.2 x.2
    let z := if u.2.1 then (x.1,u.1) else (y.1,v.1)
    ((z.1,z.2++[false]),u.2.2+v.2.2+3*x.2.length+2)

theorem combine_spec (x y : Signed) (h : y.2.length = x.2.length) :
    readInt (combine x y).1 = readInt x + readInt y ∧
    (combine x y).1.2.length = x.2.length+1 ∧ (combine x y).2 ≤ 5*x.2.length+2 := by
  by_cases hs : x.1 = y.1
  · obtain ⟨hv,hl,hc⟩ := plus_spec x.2 y.2 h.le
    unfold combine
    rw [if_pos hs]
    simp only [readInt,hv,hl,hc,hs,Nat.cast_add,mul_add]
    exact ⟨trivial,trivial,by omega⟩
  have hn : sign y.1 = -sign x.1 := by
    cases hx : x.1 <;> cases hy : y.1 <;> simp [hx,hy,sign] at hs ⊢
  obtain ⟨he,hu,hl,hc⟩ := minus_spec x.2 y.2 h
  obtain ⟨hf,hv,hk,hd⟩ := minus_spec y.2 x.2 h.symm
  by_cases hh : (minus x.2 y.2).2.1 = true
  · have hm := he.mp hh
    simp only [combine,if_neg hs,if_pos hh,readInt,append_value,value,Bool.toNat_false,mul_zero,
      add_zero,hu hh,Nat.cast_sub hm,hn,List.length_append,List.length_singleton,hl,hc,hd,h]
    exact ⟨by ring,trivial,by omega⟩
  · have hm : value x.2 ≤ value y.2 := (lt_of_not_ge (mt he.mpr hh)).le
    simp only [combine,if_neg hs,if_neg hh,readInt,append_value,value,Bool.toNat_false,mul_zero,
      add_zero,hv (hf.mpr hm),Nat.cast_sub hm,hn,List.length_append,List.length_singleton,hk,hc,hd,h]
    exact ⟨by ring,trivial,by omega⟩

def flipSign (x : Signed) : Signed := (!x.1,x.2)

theorem flipSign_spec (x : Signed) : readInt (flipSign x) = -readInt x := by
  have h : sign (!x.1) = -sign x.1 := by cases h : x.1 <;> decide
  simp only [readInt,flipSign,h,neg_mul]

def narrow (w : ℕ) (x : Signed) : Signed := (x.1,trim w x.2)

theorem narrow_spec (w : ℕ) (x : Signed) (hl : w ≤ x.2.length)
    (hb : |readInt x| < (2:ℤ)^w) :
    readInt (narrow w x) = readInt x ∧ (narrow w x).2.length = w := by
  rw [← Int.natCast_natAbs,read_abs] at hb
  have hh : value x.2 < 2^w := by exact_mod_cast hb
  obtain ⟨he,hv⟩ := trim_spec w x.2 hl hh
  simp only [narrow,readInt,he,hv,and_self]

/-- Testing for zero scans the magnitude and ignores the sign of zero. -/
def blank : List Bool → Bool
  | [] => true
  | x::xs => !x && blank xs

theorem blank_spec (x : List Bool) : blank x = true ↔ value x = 0 := by
  induction x with
  | nil => simp [blank,value]
  | cons a xs ih => cases a <;> simp [blank,value,ih]

theorem zero_test (x : Signed) : blank x.2 = true ↔ readInt x = 0 := by
  rw [blank_spec,← read_abs,Int.natAbs_eq_zero]

end PhaseRecovery.Bits
#print axioms PhaseRecovery.Bits.combine_spec
#print axioms PhaseRecovery.Bits.narrow_spec
#print axioms PhaseRecovery.Bits.zero_test
