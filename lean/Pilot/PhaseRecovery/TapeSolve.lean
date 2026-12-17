import Pilot.PhaseRecovery.TapeSize

open Finset Real
namespace PhaseRecovery.Tape
open Uniform Encoding Lattice LinearPool

variable {G : Type} {put : G → Stream} {get : Reader G}

def keys [DecidableEq G] (get : Reader G) (s : Stream) := ((load get s).map Prod.fst).toFinset

def counts (put : G → Stream) (get : Reader G) (s : Stream) := fun q => (dictionary put get s q).1

theorem counts_table [AddCommGroup G] [DecidableEq G] (h : Parses put get) (X : Finset G) :
    counts put get (tape put (supp X) (C X)) = C X := by
  letI : Inhabited G := ⟨0⟩
  funext q
  rw [counts,(dictionary_spec h (supp X) (C X) q).1]
  split
  · rfl
  · next hq => rw [diff_mem_iff] at hq;omega

def enumerate [AddCommGroup G] [LinearOrder G] (put : G → Stream) (get : Reader G)
    (flag : Bool) (s : Stream) := fromTable flag (keys get s) (counts put get s)

def enumerationCost [AddCommGroup G] [LinearOrder G] (put : G → Stream) (get : Reader G)
    (flag : Bool) (s : Stream) :=
  let K := keys get s
  let T := counts put get s
  (∑ x ∈ K, (dictionary put get s x).2) + totalWork flag K T

theorem binary_enumeration [AddCommGroup G] [LinearOrder G] (h : Parses put get)
    (a : ℝ) (ha : 0 < a) :
    ∃ P : Polynomial ℕ, ∀ X : Finset G, X.Nonempty →
    (M X:ℝ) ≤ a*(X.card:ℝ)^(5/2:ℝ)*√(Real.log X.card) → ∀ flag,
    let s := tape put (supp X) (C X)
    let D := enumerate put get flag s
    (∀ Z ∈ D, C X = C Z) ∧ (∀ Z : Finset G, C X = C Z → ∃! Y, Y ∈ D ∧ related flag Z Y) ∧
      enumerationCost put get flag s ≤ P.eval s.length := by
  letI : Inhabited G := ⟨0⟩
  obtain ⟨P,hP⟩ := polynomial_all_sizes (G := G) a ha
  refine ⟨Polynomial.X^2+P,?_⟩
  intro X hx hm flag
  obtain ⟨hs,hc,hw⟩ := hP X hx hm flag (C X) (fun _ _ => rfl)
  have hk := key_count h (supp X) (C X)
  dsimp only [enumerate,enumerationCost,keys]
  rw [load_keys h,counts_table h,Polynomial.eval_add,Polynomial.eval_pow,Polynomial.eval_X]
  refine ⟨hs,hc,Nat.add_le_add ?_ (hw.trans (nat_eval_mono P hk))⟩
  have ht := sum_le_sum (s := supp X) (fun x _ => (dictionary_spec h (supp X) (C X) x).2)
  rw [sum_const,smul_eq_mul] at ht
  rw [pow_two]
  exact ht.trans (Nat.mul_le_mul_right _ hk)

end PhaseRecovery.Tape
#print axioms PhaseRecovery.Tape.counts_table
#print axioms PhaseRecovery.Tape.binary_enumeration
