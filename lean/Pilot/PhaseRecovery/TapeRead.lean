import Pilot.PhaseRecovery.Controller

namespace PhaseRecovery.Tape
open Uniform Bits

abbrev Stream := List Bool

def frame (xs : Stream) := xs.flatMap (fun b => [true,b]) ++ [false]

/-- Each continuation bit announces one payload bit. A missing stop marker is rejected. -/
def unframe : Stream → Option (Stream × Stream)
  | false::tail => some ([],tail)
  | true::b::tail => (unframe tail).map fun p => (b::p.1,p.2)
  | _ => none

theorem unframe_append (xs tail : Stream) : unframe (frame xs ++ tail) = some (xs,tail) := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    change (unframe (frame xs ++ tail)).map (fun p => (b::p.1,p.2)) = _
    rw [ih]; rfl

theorem frame_length (xs : Stream) : (frame xs).length = 2*xs.length+1 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change (true::a::frame xs).length = _
    rw [List.length_cons,List.length_cons,List.length_cons,ih]; omega

def getNat (s : Stream) := (unframe s).map fun p => (value p.1,p.2)

theorem getNat_append (n : ℕ) (tail : Stream) : getNat (natural n ++ tail) = some (n,tail) := by
  change (unframe (frame (encode n.size n) ++ tail)).map (fun p => (value p.1,p.2)) = _
  rw [unframe_append]
  change some (value (encode n.size n),tail) = _
  rw [(encode_size n).2]

theorem natural_length (n : ℕ) : (natural n).length = 2*n.size+1 := by
  exact (frame_length (encode n.size n)).trans (by rw [(encode_size n).1])

def getInt : Stream → Option (ℤ × Stream)
  | [] => none
  | b::xs => (getNat xs).map fun p => (sign b * (p.1:ℤ),p.2)

theorem getInt_append (z : ℤ) (tail : Stream) : getInt (integer z ++ tail) = some (z,tail) := by
  simp only [integer,List.cons_append,getInt,getNat_append,Option.map,sign,decide_eq_true_eq,
    Int.natCast_natAbs]
  split
  · next h => rw [abs_of_neg h];simp
  · next h => rw [abs_of_nonneg (not_lt.mp h)];simp

theorem integer_length (z : ℤ) : (integer z).length = 2*z.natAbs.size+2 := by
  rw [integer,List.length_cons,natural_length]

def getVector : (d : ℕ) → Stream → Option ((Fin d → ℤ) × Stream)
  | 0,s => some (Fin.elim0,s)
  | d+1,s => do
    let (x,r) ← getInt s
    let (v,t) ← getVector d r
    return (Fin.cons x v,t)

theorem vectorKey_succ {d : ℕ} (x : Fin (d+1) → ℤ) :
    vectorKey x = integer (x 0) ++ vectorKey (fun i : Fin d => x i.succ) := by
  simp only [vectorKey,List.ofFn_succ,List.flatten_cons]

theorem getVector_append {d : ℕ} (x : Fin d → ℤ) (tail : Stream) :
    getVector d (vectorKey x ++ tail) = some (x,tail) := by
  induction d with
  | zero =>
    have h : (Fin.elim0 : Fin 0 → ℤ) = x := Subsingleton.elim _ _
    simp [vectorKey,getVector,h]
  | succ d ih =>
    have he : Fin.cons (x 0) (fun i : Fin d => x i.succ) = x := by
      funext i; cases i using Fin.cases <;> simp
    rw [vectorKey_succ,List.append_assoc,getVector,getInt_append]
    simp [ih,he]

theorem vector_length {d : ℕ} (x : Fin d → ℤ) :
    (vectorKey x).length = 2*(∑ i, ((x i).natAbs.size+1)) := by
  induction d with
  | zero => simp [vectorKey]
  | succ d ih => rw [vectorKey_succ,List.length_append,integer_length,ih,Fin.sum_univ_succ]; ring

end PhaseRecovery.Tape
#print axioms PhaseRecovery.Tape.getVector_append
#print axioms PhaseRecovery.Tape.getInt_append
