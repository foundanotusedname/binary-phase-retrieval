import Pilot.PhaseRecovery.TapeInput

namespace PhaseRecovery.Tape
open Uniform Bits Finset

/-- A decoder that returns the number of input bits examined, including
    the stop bit at the end of each natural number. -/
abbrev Meter (G : Type) := Stream → Option (G × Stream × ℕ)

def unframeM : Meter Stream
  | false::xs => some ([],xs,1)
  | true::a::xs => (unframeM xs).map (fun r => (a::r.1,r.2.1,r.2.2+2))
  | _ => none

theorem unframeM_append (xs tail : Stream) :
    unframeM (frame xs ++ tail) = some (xs,tail,(frame xs).length) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change (unframeM (frame xs ++ tail)).map (fun r => (a::r.1,r.2.1,r.2.2+2)) = _
    rw [ih];rfl

def getNatM (s : Stream) := (unframeM s).map (fun r => (value r.1,r.2))

def ExactRead {G : Type} (put : G → Stream) (read : Meter G) : Prop :=
  ∀ a t, read (put a ++ t) = some (a,t,(put a).length)

theorem natural_meter : ExactRead natural getNatM := by
  intro n t
  change (unframeM (frame (encode n.size n) ++ t)).map (fun r => (value r.1,r.2)) = _
  rw [unframeM_append]
  change some (value (encode n.size n),t,(natural n).length) = _
  rw [(encode_size n).2]

def getIntM : Meter ℤ
  | [] => none
  | b::s => (getNatM s).map (fun r => (sign b * (r.1:ℤ),r.2.1,r.2.2+1))

theorem integer_meter : ExactRead integer getIntM := by
  intro z t
  simp only [integer,List.cons_append,getIntM,natural_meter z.natAbs t,Option.map,sign,
    decide_eq_true_eq,Int.natCast_natAbs,List.length_cons]
  split
  · next h => rw [abs_of_neg h];simp
  · next h => rw [abs_of_nonneg (not_lt.mp h)];simp

def getVectorM : (d : ℕ) → Meter (Fin d → ℤ)
  | 0,t => some (Fin.elim0,t,0)
  | d+1,t => do
    let (x,s,i) ← getIntM t
    let (v,r,j) ← getVectorM d s
    return (Fin.cons x v,r,i+j)

theorem vector_meter (d : ℕ) : ExactRead vectorKey (getVectorM d) := by
  induction d with
  | zero =>
    intro x t
    have hh : (Fin.elim0 : Fin 0 → ℤ) = x := Subsingleton.elim _ _
    simp [vectorKey,getVectorM,hh]
  | succ d ih =>
    intro x t
    have hv : Fin.cons (x 0) (fun i : Fin d => x i.succ) = x := by
      funext i; cases i using Fin.cases <;> simp
    rw [vectorKey_succ,List.append_assoc,getVectorM,integer_meter _ _]
    simp [ih (fun i => x i.succ) t,hv]

variable {G : Type} {put : G → Stream} {get : Reader G} {read : Meter G}

def getRowM (read : Meter G) : Meter (G × ℕ) := fun t => do
  let (x,s,i) ← read t
  let (n,r,j) ← getNatM s
  return ((x,n),r,i+j)

theorem row_meter (hm : ExactRead put read) : ExactRead (row put) (getRowM read) := by
  rintro ⟨x,n⟩ t
  simp [row,getRowM,List.append_assoc,hm x,natural_meter n]

def parseM (read : Meter G) : ℕ → Stream → List (G × ℕ) × ℕ
  | 0,_ => ([],0)
  | k+1,t => if t = [] then ([],0) else
    match getRowM read t with
    | none => ([],0)
    | some (p,r,i) =>
      let z := parseM read k r
      (p::z.1,i+z.2)

theorem parseM_dump (hm : ExactRead put read) (xs : List (G × ℕ)) (k : ℕ) (hk : xs.length ≤ k) :
    parseM read k (dump put xs) = (xs,(dump put xs).length) := by
  induction xs generalizing k with
  | nil => cases k <;> simp [parseM,dump]
  | cons x xs ih =>
    rw [List.length_cons] at hk
    cases k with
    | zero => omega
    | succ k =>
      have hn : row put x ++ dump put xs ≠ [] := by
        intro he
        have ht := congrArg List.length he
        rw [List.length_append,row_length,List.length_nil] at ht
        omega
      change parseM read (k+1) (row put x ++ dump put xs) = (x::xs,(row put x ++ dump put xs).length)
      rw [parseM,if_neg hn,row_meter hm x (dump put xs)]
      simp only [ih k (by omega),List.length_append]

def loadM (read : Meter G) (s : Stream) := parseM read s.length s

theorem loadM_tape [DecidableEq G] [Inhabited G] (h : Parses put get) (hm : ExactRead put read)
    (S : Finset G) (T : G → ℕ) :
    loadM read (tape put S T) = (load get (tape put S T),(tape put S T).length) := by
  have hh := parseM_dump hm (load get (tape put S T)) _ (count_le_length put _)
  rw [dump_load h] at hh
  exact hh

def lookupM (put : G → Stream) (read : Meter G) (s : Stream) (q : G) : ℕ × ℕ :=
  let r := loadM read s
  let a := scan put (put q) r.1
  (a.1,r.2+a.2)

theorem lookupM_tape [DecidableEq G] [Inhabited G] (h : Parses put get) (hm : ExactRead put read)
    (S : Finset G) (T : G → ℕ) (q : G) :
    (lookupM put read (tape put S T) q).1 = (if q ∈ S then T q else 0) ∧
    (lookupM put read (tape put S T) q).2 ≤ 2*(tape put S T).length := by
  obtain ⟨he,hc⟩ := dictionary_spec h S T q
  simp only [lookupM,loadM_tape h hm,two_mul]
  exact ⟨he,Nat.add_le_add_left hc _⟩

end PhaseRecovery.Tape
#print axioms PhaseRecovery.Tape.integer_meter
#print axioms PhaseRecovery.Tape.vector_meter
#print axioms PhaseRecovery.Tape.loadM_tape
#print axioms PhaseRecovery.Tape.lookupM_tape
