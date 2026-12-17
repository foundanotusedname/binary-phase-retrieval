import Pilot.PhaseRecovery.TapeCharges

open Finset Real
namespace PhaseRecovery.Tape
open Uniform LinearPool
variable {G : Type} {put : G → Stream} {get : Reader G} {read : Meter G}

/-- Each row is cut from the input using the number of bits actually read.
    No external offsets or lengths are supplied. Count the read and copy passes. -/
def splitAux (read : Meter G) : ℕ → Stream → List Stream × ℕ
  | 0,_ => ([],0)
  | k+1,t => if t = [] then ([],0) else
    match getRowM read t with
    | none => ([],0)
    | some (_,r,i) =>
      let z := splitAux read k r
      (t.take i :: z.1,2*i+z.2)

def splitRows (read : Meter G) (s : Stream) := splitAux read s.length s

theorem splitAux_exact (hm : ExactRead put read) (ys : List Stream)
    (h : ∀ y ∈ ys, ∃ p, row put p = y) (k : ℕ) (hk : ys.length ≤ k) :
    splitAux read k ys.flatten = (ys,2*ys.flatten.length) := by
  induction ys generalizing k with
  | nil => cases k <;> simp [splitAux]
  | cons y ys ih =>
    obtain ⟨p,rfl⟩ := h y (by simp)
    rw [List.length_cons] at hk
    cases k with
    | zero => omega
    | succ k =>
      have hn : row put p ++ ys.flatten ≠ [] := by
        intro he
        have ht := congrArg List.length he
        rw [List.length_append,row_length,List.length_nil] at ht
        omega
      have hh := ih (fun z hz => h z (List.mem_cons_of_mem _ hz)) k (by omega)
      rw [List.flatten_cons,splitAux,if_neg hn,row_meter hm p ys.flatten]
      simp only [hh,List.take_left,List.length_append,Nat.mul_add]

theorem rows_length_le (ys : List Stream) (hh : ∀ y ∈ ys, 1 ≤ y.length) :
    ys.length ≤ ys.flatten.length := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    have hu := hh y (by simp)
    have hv := ih (fun z hz => hh z (List.mem_cons_of_mem _ hz))
    rw [List.flatten_cons,List.length_append,List.length_cons];omega

theorem splitRows_exact [DecidableEq G] (hm : ExactRead put read)
    (S : Finset G) (T : G → ℕ) (xs : List Stream) (hx : xs.Perm (records put S T)) :
    splitRows read xs.flatten = (xs,2*xs.flatten.length) := by
  have h : ∀ y ∈ xs, ∃ p, row put p = y := by
    intro y hy
    obtain ⟨a,_,ha⟩ := (record_iff put S T y).mp (hx.mem_iff.mp hy)
    exact ⟨(a,T a),ha⟩
  have hk : xs.length ≤ xs.flatten.length := by
    apply rows_length_le
    intro y hy
    obtain ⟨p,rfl⟩ := h y hy
    rw [row_length];omega
  exact splitAux_exact hm xs h _ hk

def allFromBits [AddCommGroup G] [LinearOrder G] (put : G → Stream) (read : Meter G)
    (flag : Bool) (s : Stream) :=
  let a := splitRows read s
  let b := enumerateM put read flag a.1
  (b.1,a.2+b.2)

theorem allFromBits_spec [AddCommGroup G] [LinearOrder G] (h : Parses put get)
    (hm : ExactRead put read) (a : ℝ) (ha : 0 < a) :
    ∃ P : Polynomial ℕ, ∀ X : Finset G, X.Nonempty →
      (M X:ℝ) ≤ a*(X.card:ℝ)^(5/2:ℝ)*√(Real.log X.card) → ∀ flag (s : Stream),
      (∃ xs : List Stream, xs.Perm (records put (supp X) (C X)) ∧ xs.flatten = s) →
      let r := allFromBits put read flag s
      (∀ Z ∈ r.1, C X = C Z) ∧ (∀ Z : Finset G, C X = C Z → ∃! Y, Y ∈ r.1 ∧ related flag Z Y) ∧
        r.2 ≤ P.eval s.length := by
  obtain ⟨P,hP⟩ := enumerationM_spec h hm a ha
  refine ⟨2*Polynomial.X+P,?_⟩
  rintro X hx ht flag _ ⟨xs,hp,rfl⟩
  obtain ⟨hs,hc,hw⟩ := hP X hx ht flag xs hp
  dsimp only [allFromBits]
  rw [splitRows_exact hm _ _ xs hp]
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_ofNat]
  exact ⟨hs,hc,Nat.add_le_add_left hw _⟩

def gridFromBits (d : ℕ) (s : Stream) :=
  let a := splitRows (getVectorM d) s
  let b := gridM d a.1
  (b.1,a.2+b.2)

theorem gridFromBits_spec {d : ℕ} (hd : 0 < d) :
    ∃ Q : Polynomial ℕ, ∀ X : Finset (Fin d → ℤ), X.Nonempty →
    (M X:ℝ) ≤ (X.card:ℝ)^(5/2:ℝ)*max (1/256:ℝ) (1/10000*√(Real.log X.card)) →
    ∀ s : Stream, (∃ xs : List Stream, xs.Perm (records vectorKey (supp X) (C X)) ∧ xs.flatten = s) →
    let r := gridFromBits d s
    0 ∈ r.1 ∧ C X = C r.1 ∧ Congruent X r.1 ∧
    (∀ Z : Finset (Fin d → ℤ), C X = C Z → Congruent X Z) ∧ r.2 ≤ Q.eval s.length := by
  obtain ⟨Q,hQ⟩ := gridM_spec hd
  refine ⟨2*Polynomial.X+Q,?_⟩
  rintro X hx ht _ ⟨xs,hp,rfl⟩
  obtain ⟨hz,hc,he,hu,hw⟩ := hQ X hx ht xs hp
  dsimp only [gridFromBits]
  rw [splitRows_exact (vector_meter d) _ _ xs hp]
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_ofNat]
  exact ⟨hz,hc,he,hu,Nat.add_le_add_left hw _⟩

end PhaseRecovery.Tape
#print axioms PhaseRecovery.Tape.splitRows_exact
#print axioms PhaseRecovery.Tape.allFromBits_spec
#print axioms PhaseRecovery.Tape.gridFromBits_spec
