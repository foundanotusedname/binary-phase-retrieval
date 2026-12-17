import Pilot.PhaseRecovery.TapeUniform

open Finset Real
namespace PhaseRecovery.Tape
open Uniform LinearPool Encoding

/-- Terminate a schema by false. Every true bit is followed by the
    self-delimiting encoding of the next modulus. -/
def header : List ℕ → Stream
  | [] => [false]
  | q::qs => true :: (natural q ++ header qs)

def readHead : ℕ → Stream → Option (List ℕ × Stream × ℕ)
  | 0,_ => none
  | _+1,[] => none
  | _+1,false::t => some ([],t,1)
  | k+1,true::t => do
    let (q,r,n) ← getNatM t
    let (qs,v,m) ← readHead k r
    return (q::qs,v,n+m+1)

theorem header_count (qs : List ℕ) : qs.length+1 ≤ (header qs).length := by
  induction qs with
  | nil => exact Nat.le_refl _
  | cons q qs ih => simp only [header,List.length_cons,List.length_append];omega

theorem header_width (qs : List ℕ) (q : ℕ) (hq : q ∈ qs) :
    2*q.size+2 ≤ (header qs).length := by
  induction qs with
  | nil => simp at hq
  | cons a qs ih =>
    rw [header,List.length_cons,List.length_append,natural_length]
    rcases List.mem_cons.mp hq with h|h
    · subst a;omega
    · have := ih h;omega

theorem readHead_spec (qs : List ℕ) (t : Stream) (k : ℕ) (hk : qs.length < k) :
    readHead k (header qs ++ t) = some (qs,t,(header qs).length) := by
  induction qs generalizing k with
  | nil => cases k with
    | zero => omega
    | succ k => rfl
  | cons q qs ih =>
    rw [List.length_cons] at hk
    cases k with
    | zero => omega
    | succ k =>
      rw [header,List.cons_append,List.append_assoc,readHead,natural_meter q _]
      simp [ih k (by omega),List.length_append]

def parseHead (s : Stream) := readHead s.length s

theorem parseHead_spec (qs : List ℕ) (t : Stream) :
    parseHead (header qs ++ t) = some (qs,t,(header qs).length) := by
  apply readHead_spec
  rw [List.length_append]
  have := header_count qs
  omega

/-- The runner takes a binary string and a flag. The returned type records the
    actual list of coordinate domains recovered from the string. -/
abbrev Answer := Σ qs : List ℕ, Finset (Finset (Space qs)) × ℕ

def execute (flag : Bool) (s : Stream) : Option Answer := do
  let (qs,t,h) ← parseHead s
  let y := coordSolutions qs flag t
  return ⟨qs,y.1,h+y.2⟩

theorem execute_eq (qs : List ℕ) (t : Stream) (flag : Bool) :
    execute flag (header qs ++ t) = some ⟨qs,(coordSolutions qs flag t).1,
      (header qs).length + (coordSolutions qs flag t).2⟩ := by
  rw [execute,parseHead_spec];rfl

def Input (qs : List ℕ) (X : Finset (Space qs)) (s : Stream) : Prop :=
  ∃ xs : List Stream, xs.Perm (records (coordKey qs) (supp X) (C X)) ∧ header qs ++ xs.flatten = s

theorem input_exists (qs : List ℕ) (X : Finset (Space qs)) :
    Input qs X (header qs ++ tape (coordKey qs) (supp X) (C X)) :=
  ⟨_,List.Perm.refl _,rfl⟩

theorem execute_spec (a : ℝ) (ha : 0 < a) :
    ∃ P : Polynomial ℕ, ∀ (qs : List ℕ) (X : Finset (Space qs)), X.Nonempty →
      (M X:ℝ) ≤ a*(X.card:ℝ)^(5/2:ℝ)*√(Real.log X.card) → ∀ flag s, Input qs X s →
      ∃ (D : Finset (Finset (Space qs))) (k : ℕ), execute flag s = some ⟨qs,D,k⟩ ∧
      (∀ Z ∈ D, C X = C Z) ∧
      (∀ Z : Finset (Space qs), C X = C Z → ∃! Y, Y ∈ D ∧ related flag Z Y) ∧
      k ≤ P.eval s.length := by
  obtain ⟨P,hP⟩ := uniform_16B a ha
  refine ⟨Polynomial.X+P,?_⟩
  rintro qs X hx ht flag _ ⟨xs,hp,rfl⟩
  obtain ⟨hs,hc,hw⟩ := hP qs X hx ht flag xs.flatten ⟨xs,hp,rfl⟩
  refine ⟨_,_,execute_eq qs xs.flatten flag,hs,hc,?_⟩
  rw [Polynomial.eval_add,Polynomial.eval_X,List.length_append]
  exact Nat.add_le_add (Nat.le_add_right _ _) (hw.trans (nat_eval_mono P (Nat.le_add_left _ _)))

end PhaseRecovery.Tape
#print axioms PhaseRecovery.Tape.parseHead_spec
#print axioms PhaseRecovery.Tape.execute_spec
