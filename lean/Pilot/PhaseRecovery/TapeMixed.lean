import Pilot.PhaseRecovery.TapeRaw
import Mathlib.Data.ZMod.Basic

open Finset Real
namespace PhaseRecovery.Tape
open Uniform LinearPool

/-- The modulus is part of the coordinate model. A residue is serialized
    by its least nonnegative representative, with a stop bit. -/
def residue {q : ℕ} (x : ZMod q) := natural x.val

def getResidue (q : ℕ) (s : Stream) := (getNat s).map (fun p => ((p.1 : ZMod q),p.2))

def getResidueM (q : ℕ) (s : Stream) := (getNatM s).map (fun p => ((p.1 : ZMod q),p.2))

theorem residue_read (q : ℕ) [NeZero q] : Parses residue (getResidue q) := by
  intro x t
  simp only [residue,getResidue,getNat_append,Option.map,ZMod.natCast_zmod_val]

theorem residue_meter (q : ℕ) [NeZero q] : ExactRead residue (getResidueM q) := by
  intro x t
  simp only [residue,getResidueM,natural_meter x.val t,Option.map,ZMod.natCast_zmod_val]

variable {G H : Type} {put : G → Stream} {write : H → Stream}
  {get : Reader G} {takeKey : Reader H} {read : Meter G} {takeM : Meter H}

def pairKey (put : G → Stream) (write : H → Stream) (x : G × H) := put x.1 ++ write x.2

def pairRead (get : Reader G) (takeKey : Reader H) : Reader (G × H) := fun s => do
  let (x,t) ← get s
  let (y,r) ← takeKey t
  return ((x,y),r)

def pairMeter (read : Meter G) (takeM : Meter H) : Meter (G × H) := fun s => do
  let (x,t,i) ← read s
  let (y,r,j) ← takeM t
  return ((x,y),r,i+j)

theorem pair_read (h : Parses put get) (k : Parses write takeKey) :
    Parses (pairKey put write) (pairRead get takeKey) := by
  rintro ⟨x,y⟩ t
  simp [pairKey,pairRead,List.append_assoc,h x,k y]

theorem pair_meter (h : ExactRead put read) (k : ExactRead write takeM) :
    ExactRead (pairKey put write) (pairMeter read takeM) := by
  rintro ⟨x,y⟩ t
  simp [pairKey,pairMeter,List.append_assoc,h x,k y]

/-- A concrete alphabet of finite products. A zero modulus denotes an infinite
    integer coordinate. Positive moduli denote finite cyclic coordinates. -/
def Space : List ℕ → Type
  | [] => Unit
  | 0::qs => ℤ × Space qs
  | (q+1)::qs => ZMod (q+1) × Space qs

def coordGroup : (qs : List ℕ) → AddCommGroup (Space qs)
  | [] => inferInstanceAs (AddCommGroup Unit)
  | 0::qs =>
    letI := coordGroup qs
    inferInstanceAs (AddCommGroup (ℤ × Space qs))
  | (q+1)::qs =>
    letI := coordGroup qs
    inferInstanceAs (AddCommGroup (ZMod (q+1) × Space qs))

instance (qs : List ℕ) : AddCommGroup (Space qs) := coordGroup qs

def coordKey : (qs : List ℕ) → Space qs → Stream
  | [] => fun _ => []
  | 0::qs => pairKey integer (coordKey qs)
  | (q+1)::qs => pairKey (residue (q := q+1)) (coordKey qs)

def coordRead : (qs : List ℕ) → Reader (Space qs)
  | [] => fun s => some ((),s)
  | 0::qs => pairRead getInt (coordRead qs)
  | (q+1)::qs => pairRead (getResidue (q+1)) (coordRead qs)

def coordMeter : (qs : List ℕ) → Meter (Space qs)
  | [] => fun s => some ((),s,0)
  | 0::qs => pairMeter getIntM (coordMeter qs)
  | (q+1)::qs => pairMeter (getResidueM (q+1)) (coordMeter qs)

theorem coord_read (qs : List ℕ) : Parses (coordKey qs) (coordRead qs) := by
  induction qs with
  | nil => intro x t; cases x; rfl
  | cons q qs ih =>
    cases q with
    | zero => exact pair_read (put := integer) getInt_append ih
    | succ q => exact pair_read (residue_read (q+1)) ih

theorem coord_meter (qs : List ℕ) : ExactRead (coordKey qs) (coordMeter qs) := by
  induction qs with
  | nil => intro x t; cases x; rfl
  | cons q qs ih =>
    cases q with
    | zero => exact pair_meter integer_meter ih
    | succ q => exact pair_meter (residue_meter (q+1)) ih

instance coordOrder (qs : List ℕ) : LinearOrder (Space qs) :=
  LinearOrder.lift' (coordKey qs) (injective_key (coord_read qs))

def coordSolutions (qs : List ℕ) (flag : Bool) (s : Stream) :=
  allFromBits (coordKey qs) (coordMeter qs) flag s

theorem coord_16B (qs : List ℕ) (a : ℝ) (ha : 0 < a) :
    ∃ P : Polynomial ℕ, ∀ X : Finset (Space qs), X.Nonempty →
      (M X:ℝ) ≤ a*(X.card:ℝ)^(5/2:ℝ)*√(Real.log X.card) → ∀ flag (s : Stream),
      (∃ xs : List Stream, xs.Perm (records (coordKey qs) (supp X) (C X)) ∧ xs.flatten = s) →
      let r := coordSolutions qs flag s
      (∀ Z ∈ r.1, C X = C Z) ∧
      (∀ Z : Finset (Space qs), C X = C Z → ∃! Y, Y ∈ r.1 ∧ related flag Z Y) ∧
        r.2 ≤ P.eval s.length :=
  allFromBits_spec (coord_read qs) (coord_meter qs) a ha

end PhaseRecovery.Tape
#print axioms PhaseRecovery.Tape.coord_read
#print axioms PhaseRecovery.Tape.coord_meter
#print axioms PhaseRecovery.Tape.coord_16B
