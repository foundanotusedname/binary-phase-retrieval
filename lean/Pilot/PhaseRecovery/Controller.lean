import Pilot.PhaseRecovery.BitHorner
import Pilot.PhaseRecovery.GridCost

open Finset
namespace PhaseRecovery.Uniform
open Encoding Lattice LinearPool Bits

/-- A finite controller for a pair of binary stacks. One instruction may pop a
    stack, push one bit, or leave it alone. The controller can inspect both tops. -/
inductive Action where
  | keep
  | pop
  | push (b : Bool)

def act : Action → List Bool → List Bool
  | .keep,x => x
  | .pop,x => x.tail
  | .push b,x => b::x

structure Machine where
  states : ℕ
  initial : Fin states
  step : Fin states → Option Bool → Option Bool → Option (Fin states × Action × Action)

def run (m : Machine) : ℕ → Fin m.states → List Bool → List Bool → List Bool × ℕ
  | 0,_,_,y => (y,0)
  | n+1,s,x,y =>
    match m.step s x.head? y.head? with
    | none => (y,1)
    | some (s',a,b) =>
      let z := run m n s' (act a x) (act b y)
      (z.1,z.2+1)

theorem run_bound (m : Machine) (n : ℕ) (s : Fin m.states) (x y : List Bool) :
    (run m n s x y).2 ≤ n := by
  induction n generalizing s x y with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [run]
    split
    · exact Nat.succ_le_succ (Nat.zero_le n)
    · exact Nat.succ_le_succ (ih _ _ _)

/-- A self-delimiting string with one continuation bit per data bit. -/
def natural (n : ℕ) := (encode n.size n).flatMap (fun b => [true,b]) ++ [false]
def integer (z : ℤ) := decide (z < 0) :: natural z.natAbs

def mask {G : Type} : List G → List Bool → List G
  | [],_ => []
  | _,[] => []
  | x::xs,b::bs => if b then x::mask xs bs else mask xs bs

def records {G : Type} [DecidableEq G] (writeKey : G → List Bool)
    (S : Finset G) (T : G → ℕ) : List (List Bool) :=
  (S.image (fun x => writeKey x ++ natural (T x))).sort (· ≤ ·)

def tape {G : Type} [DecidableEq G] (writeKey : G → List Bool)
    (S : Finset G) (T : G → ℕ) := (records writeKey S T).flatten

noncomputable def instructionRun {G : Type} [DecidableEq G] (writeKey : G → List Bool)
    (m : Machine) (clock : Polynomial ℕ) (S : Finset G) (T : G → ℕ) :=
  let input := tape writeKey S T
  run m (clock.eval input.length) m.initial input []

noncomputable def readOutput {G : Type} [DecidableEq G] (writeKey : G → List Bool)
    (m : Machine) (clock : Polynomial ℕ) (S : Finset G) (T : G → ℕ) : Finset G :=
  let out := mask (records writeKey S T) (instructionRun writeKey m clock S T).1
  S.filter (fun x => (writeKey x ++ natural (T x)) ∈ out)

noncomputable def instructionCost {G : Type} [DecidableEq G] (writeKey : G → List Bool)
    (m : Machine) (clock : Polynomial ℕ) (S : Finset G) (T : G → ℕ) : ℕ :=
  ((tape writeKey S T).length+1)^3 + (instructionRun writeKey m clock S T).2

def vectorKey {d : ℕ} (x : Fin d → ℤ) : List Bool :=
  (List.ofFn fun i => integer (x i)).flatten

abbrev Solver (G : Type) := Finset G → (G → ℕ) → Finset G
abbrev Charge (G : Type) := Finset G → (G → ℕ) → ℕ

def liftCost {d : ℕ} (c : Charge ℤ) : Charge (Fin d → ℤ) := fun S T =>
  let f := code (d := d) (radius S)
  forwardWork S (c (S.image f) (rekey S T f))

def projectCost {d : ℕ} (i : Fin d) (c : Charge (Fin d → ℤ)) : Charge ℤ := fun S T =>
  reverseWork i S (c (S.image (axis i)) (rekey S T (axis i)))

/-- The base instructions run a clocked finite controller or use the proved
    enumeration algorithm. Composition uses the cost of the actual subcall.
    There is no constructor accepting an arbitrary solver and cost. -/
inductive Program : {G : Type} → Solver G → Charge G → Prop where
  | line (m : Machine) (p : Polynomial ℕ) : Program (readOutput integer m p) (instructionCost integer m p)
  | grid {d : ℕ} (m : Machine) (p : Polynomial ℕ) :
    Program (readOutput (vectorKey (d := d)) m p) (instructionCost (vectorKey (d := d)) m p)
  | enumeration : Program solveLine (totalWork true)
  | lift {f : Solver ℤ} {c : Charge ℤ} (d : ℕ) (h : Program f c) :
    Program (transfer (fun S : Finset (Fin d → ℤ) => code (radius S)) f) (liftCost c)
  | project {d : ℕ} {f : Solver (Fin d → ℤ)} {c : Charge (Fin d → ℤ)} (i : Fin d) (h : Program f c) :
    Program (transfer (fun _ => axis i) f) (projectCost i c)

end PhaseRecovery.Uniform
#print axioms PhaseRecovery.Uniform.run_bound
