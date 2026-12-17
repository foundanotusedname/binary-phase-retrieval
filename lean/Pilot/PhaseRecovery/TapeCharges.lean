import Pilot.PhaseRecovery.TapeMeter

open Finset Real
namespace PhaseRecovery.Tape
open Uniform LinearPool Encoding Lattice

variable {G : Type} {put : G → Stream} {get : Reader G} {read : Meter G}

/-- Load the list of keys once, then account for a full reload in every lookup. -/
def fetch [DecidableEq G] (put : G → Stream) (read : Meter G) (s : Stream) :=
  let v := loadM read s
  let K := (v.1.map Prod.fst).toFinset
  (K,(fun q => (lookupM put read s q).1),v.2 + ∑ q ∈ K, (lookupM put read s q).2)

theorem fetch_table [AddCommGroup G] [DecidableEq G] (h : Parses put get) (hm : ExactRead put read)
    (X : Finset G) :
    let s := tape put (supp X) (C X)
    let r := fetch put read s
    r.1 = supp X ∧ r.2.1 = C X ∧ r.2.2 ≤ s.length + 2*s.length^2 := by
  letI : Inhabited G := ⟨0⟩
  dsimp only [fetch]
  rw [loadM_tape h hm,load_keys h]
  refine ⟨rfl,?_,?_⟩
  · funext q
    rw [(lookupM_tape h hm (supp X) (C X) q).1]
    split
    · rfl
    · next hq => rw [diff_mem_iff] at hq;omega
  · have hs := sum_le_sum (s := supp X) (fun q _ => (lookupM_tape h hm (supp X) (C X) q).2)
    rw [sum_const,smul_eq_mul] at hs
    have hk := key_count h (supp X) (C X)
    apply Nat.add_le_add_left
    exact (hs.trans (Nat.mul_le_mul_right _ hk)).trans_eq (by ring)

def prepare [DecidableEq G] (put : G → Stream) (read : Meter G) (xs : List Stream) :=
  let z := orderRows xs
  let y := fetch put read z.1.flatten
  (y.1,y.2.1,z.2+y.2.2)

theorem prepare_spec [AddCommGroup G] [DecidableEq G] (h : Parses put get) (hm : ExactRead put read)
    (X : Finset G) (xs : List Stream) (hx : xs.Perm (records put (supp X) (C X))) :
    let r := prepare put read xs
    r.1 = supp X ∧ r.2.1 = C X ∧ r.2.2 ≤ 5*xs.flatten.length^2 + 2*xs.flatten.length := by
  obtain ⟨he,hs⟩ := orderRows_records _ _ _ _ hx
  obtain ⟨hk,ht,hb⟩ := fetch_table h hm X
  have hl : xs.flatten.length = (tape put (supp X) (C X)).length := hx.flatten.length_eq
  dsimp only [prepare]
  rw [he,hl]
  exact ⟨hk,ht,(Nat.add_le_add hs hb).trans_eq (by ring)⟩

def enumerateM [AddCommGroup G] [LinearOrder G] (put : G → Stream) (read : Meter G)
    (flag : Bool) (xs : List Stream) :=
  let t := prepare put read xs
  (fromTable flag t.1 t.2.1,t.2.2 + totalWork flag t.1 t.2.1)

theorem enumerationM_spec [AddCommGroup G] [LinearOrder G] (h : Parses put get)
    (hm : ExactRead put read) (a : ℝ) (ha : 0 < a) :
    ∃ P : Polynomial ℕ, ∀ X : Finset G, X.Nonempty →
      (M X:ℝ) ≤ a*(X.card:ℝ)^(5/2:ℝ)*√(Real.log X.card) → ∀ flag (xs : List Stream),
      xs.Perm (records put (supp X) (C X)) →
      let r := enumerateM put read flag xs
      (∀ Z ∈ r.1, C X = C Z) ∧ (∀ Z : Finset G, C X = C Z → ∃! Y, Y ∈ r.1 ∧ related flag Z Y) ∧
        r.2 ≤ P.eval xs.flatten.length := by
  letI : Inhabited G := ⟨0⟩
  obtain ⟨P,hP⟩ := polynomial_all_sizes (G := G) a ha
  refine ⟨5*Polynomial.X^2 + 2*Polynomial.X + P,?_⟩
  intro X hx ht flag xs hp
  obtain ⟨hs,hc,hw⟩ := hP X hx ht flag (C X) (fun _ _ => rfl)
  obtain ⟨hk,he,hb⟩ := prepare_spec h hm X xs hp
  have hl : (supp X).card ≤ xs.flatten.length := (key_count h (supp X) (C X)).trans_eq hp.flatten.length_eq.symm
  dsimp only [enumerateM]
  rw [hk,he]
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_ofNat]
  exact ⟨hs,hc,Nat.add_le_add hb (hw.trans (nat_eval_mono P hl))⟩

def gridM (d : ℕ) (xs : List Stream) :=
  let r := prepare vectorKey (getVectorM d) xs
  (solveGrid d r.1 r.2.1,r.2.2+gridWork r.1 r.2.1)

theorem gridM_spec {d : ℕ} (hd : 0 < d) :
    ∃ Q : Polynomial ℕ, ∀ X : Finset (Fin d → ℤ), X.Nonempty →
    (M X:ℝ) ≤ (X.card:ℝ)^(5/2:ℝ)*max (1/256:ℝ) (1/10000*√(Real.log X.card)) →
    ∀ xs : List Stream, xs.Perm (records vectorKey (supp X) (C X)) →
    let r := gridM d xs
    0 ∈ r.1 ∧ C X = C r.1 ∧ Congruent X r.1 ∧
    (∀ Z : Finset (Fin d → ℤ), C X = C Z → Congruent X Z) ∧ r.2 ≤ Q.eval xs.flatten.length := by
  obtain ⟨Q,hQ⟩ := grid_16A hd
  refine ⟨5*Polynomial.X^2 + 2*Polynomial.X + Q.comp (Polynomial.X+1),?_⟩
  intro X hx ht xs hp
  obtain ⟨hz,hc,he,hu,hw⟩ := hQ X hx ht (C X) (fun _ _ => rfl)
  have h : Parses vectorKey (getVector d) := getVector_append
  obtain ⟨hk,hi,hb⟩ := prepare_spec h (vector_meter d) X xs hp
  have hl : latticeLength (supp X) ≤ xs.flatten.length + 1 := by
    rw [hp.flatten.length_eq]
    exact grid_input (supp X) (C X)
  dsimp only [gridM]
  rw [hk,hi]
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,
    Polynomial.eval_ofNat,Polynomial.eval_comp,Polynomial.eval_one]
  exact ⟨hz,hc,he,hu,Nat.add_le_add hb (hw.trans (nat_eval_mono Q hl))⟩

end PhaseRecovery.Tape
#print axioms PhaseRecovery.Tape.prepare_spec
#print axioms PhaseRecovery.Tape.enumerationM_spec
#print axioms PhaseRecovery.Tape.gridM_spec
