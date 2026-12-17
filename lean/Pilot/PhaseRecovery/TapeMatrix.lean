import Pilot.PhaseRecovery.TapeTables

open Finset
namespace PhaseRecovery.Tape.KeyExpr
open Uniform Bits LinearPool

/-- Construct the ordered difference matrix from a single binary input.
    The sorting order is the order of the serialized coordinate keys. -/
def matrixInput (s : Stream) : Option (List ℕ × ℕ) := do
  let ⟨qs,t,h⟩ ← parseHead s
  let u := splitRows (coordMeter qs) t
  let v := orderRows u.1
  let k := fetch (coordKey qs) (coordMeter qs) v.1.flatten
  let r := batch s.length v.1.flatten (differences (k.1.sort (· ≤ ·)))
  return (r.1,h+u.2+v.2+k.2.2+r.2)

def matrixCap (t : ℕ) := t+2*t+(5*t^2+2*t)+tableCharge t

theorem matrixInput_spec (qs : List ℕ) (X : Finset (Space qs)) (s : Stream) (hi : Input qs X s) :
    let keys := (supp X).sort (· ≤ ·)
    ∃ k, matrixInput s = some (keys.flatMap (fun x => keys.map fun y => C X (x-y)), k) ∧
      k ≤ matrixCap s.length := by
  obtain ⟨hr,_,hc⟩ := difference_table X s hi
  obtain ⟨xs,hp,rfl⟩ := hi
  have hs := splitRows_exact (coord_meter qs) _ _ xs hp
  obtain ⟨ho,_⟩ := orderRows_records _ _ _ _ hp
  obtain ⟨hk,_,hb⟩ := prepare_spec (coord_read qs) (coord_meter qs) X xs hp
  dsimp only [prepare] at hk hb
  rw [ho] at hk hb
  rw [matrixInput,parseHead_spec]
  simp only [Option.bind_eq_bind,Option.bind,hs,ho,hk]
  change ∃ k, some (_,_) = some (_,k) ∧ _
  refine ⟨_,congrArg some (Prod.ext hr rfl),?_⟩
  rw [Nat.add_assoc (_+_) _ (fetch _ _ _).2.2]
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ?_ ?_) (hb.trans ?_)) hc
  · rw [List.length_append];exact Nat.le_add_right _ _
  · rw [List.length_append];exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
  · rw [List.length_append];gcongr <;> omega

end PhaseRecovery.Tape.KeyExpr
#print axioms PhaseRecovery.Tape.KeyExpr.matrixInput_spec
