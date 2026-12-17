import Pilot.PhaseRecovery.TapeSingle
import Pilot.PhaseRecovery.CoordinateBits

open Finset
namespace PhaseRecovery.Tape
open Uniform Bits

/-- Size of the largest signed magnitude or modulus in one mixed vector. -/
def spanBits : (qs : List ℕ) → Space qs → ℕ
  | [],_ => 0
  | 0::qs,x => max x.1.natAbs.size (spanBits qs x.2)
  | (q+1)::qs,x => max (q+1).size (spanBits qs x.2)

theorem span_input (qs : List ℕ) (x : Space qs) :
    spanBits qs x ≤ (header qs).length + (coordKey qs x).length := by
  induction qs with
  | nil => exact Nat.zero_le _
  | cons q qs ih =>
    cases q with
    | zero =>
      have hi := ih x.2
      simp only [spanBits,header,List.length_cons,List.length_append,coordKey,pairKey,integer_length]
      omega
    | succ q =>
      have hi := ih x.2
      simp only [spanBits,header,List.length_cons,List.length_append,coordKey,pairKey,natural_length]
      omega

theorem span_key (qs : List ℕ) (X : Finset (Space qs)) (s : Stream) (hi : Input qs X s)
    {x : Space qs} (hx : x ∈ supp X) : spanBits qs x ≤ s.length := by
  letI : Inhabited (Space qs) := ⟨0⟩
  obtain ⟨xs,hp,rfl⟩ := hi
  rw [List.length_append,hp.flatten.length_eq]
  have hsum := size_input (coord_read qs) (supp X) (C X) (fun y => (coordKey qs y).length)
    (fun _ => Nat.le_succ _)
  exact (span_input qs x).trans (Nat.add_le_add_left ((Finset.single_le_sum
    (f := fun y => (coordKey qs y).length) (fun _ _ => Nat.zero_le _) hx).trans hsum) _)

def mixedOp (sub : Bool) (w : ℕ) : (qs : List ℕ) → Space qs → Space qs → Space qs × ℕ
  | [],_,_ => ((),0)
  | 0::qs,x,y =>
    let a := literal (w+1) x.1
    let b := literal (w+1) y.1
    let u := if sub then wordSub (w+1) a b else wordAdd (w+1) a b
    let v := mixedOp sub w qs x.2 y.2
    ((readInt u.1,v.1),u.2+v.2)
  | (q+1)::qs,x,y =>
    let k := (q+1).size
    let u := cyclicOp sub (encode k (q+1)) (encode k x.1.val) (encode k y.1.val)
    let v := mixedOp sub w qs x.2 y.2
    (((value u.1 : ZMod (q+1)),v.1),u.2+v.2)

theorem mixedOp_spec (sub : Bool) (w : ℕ) (qs : List ℕ) (x y : Space qs)
    (hx : spanBits qs x ≤ w) (hy : spanBits qs y ≤ w) :
    (mixedOp sub w qs x y).1 = (if sub then x-y else x+y) ∧
    (mixedOp sub w qs x y).2 ≤ qs.length * unitCost (w+1) := by
  induction qs with
  | nil => exact ⟨@Subsingleton.elim Unit _ _ _,Nat.zero_le _⟩
  | cons q qs ih =>
    cases q with
    | zero =>
      rw [spanBits,max_le_iff] at hx hy
      obtain ⟨he,_,hc⟩ := integer_bits sub x.1 y.1 hx.1 hy.1
      obtain ⟨hf,hd⟩ := ih x.2 y.2 hx.2 hy.2
      rw [mixedOp,List.length_cons,Nat.succ_mul,Nat.add_comm (qs.length*_)]
      refine ⟨?_,Nat.add_le_add hc hd⟩
      dsimp only
      rw [he,hf]
      cases sub <;> rfl
    | succ q =>
      rw [spanBits,max_le_iff] at hx hy
      obtain ⟨he,_,hc⟩ := cyclic_bits sub x.1 y.1
      obtain ⟨hf,hd⟩ := ih x.2 y.2 hx.2 hy.2
      rw [mixedOp,List.length_cons,Nat.succ_mul,Nat.add_comm (qs.length*_)]
      have hg : 12*((q+1).size+1)^2 ≤ unitCost (w+1) := by
        unfold unitCost
        have : (q+1).size+1 ≤ w+1+1 := by omega
        gcongr <;> norm_num
      refine ⟨?_,Nat.add_le_add (hc.trans hg) hd⟩
      dsimp only
      rw [he,ZMod.natCast_zmod_val,hf]
      cases sub <;> rfl

theorem input_arithmetic (qs : List ℕ) (X : Finset (Space qs)) (s : Stream) (hi : Input qs X s)
    (sub : Bool) {x y : Space qs} (hx : x ∈ supp X) (hy : y ∈ supp X) :
    let r := mixedOp sub s.length qs x y
    r.1 = (if sub then x-y else x+y) ∧ r.2 ≤ s.length * (20*(s.length+2)^2) := by
  obtain ⟨he,hc⟩ := mixedOp_spec sub s.length qs x y (span_key qs X s hi hx) (span_key qs X s hi hy)
  refine ⟨he,hc.trans (Nat.mul_le_mul_right _ ?_)⟩
  obtain ⟨xs,_,rfl⟩ := hi
  rw [List.length_append]
  have := header_count qs
  omega

end PhaseRecovery.Tape
#print axioms PhaseRecovery.Tape.span_key
#print axioms PhaseRecovery.Tape.mixedOp_spec
#print axioms PhaseRecovery.Tape.input_arithmetic
