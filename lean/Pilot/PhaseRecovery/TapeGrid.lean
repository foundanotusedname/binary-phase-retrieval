import Pilot.PhaseRecovery.TapeSolve

open Finset Real
namespace PhaseRecovery.Tape
open Uniform Encoding Lattice

def solve (d : ℕ) (s : Stream) : Finset (Fin d → ℤ) :=
  solveGrid d (keys (getVector d) s) (counts vectorKey (getVector d) s)

def cost (d : ℕ) (s : Stream) :=
  let K := keys (getVector d) s
  let T := counts vectorKey (getVector d) s
  (∑ x ∈ K, (dictionary vectorKey (getVector d) s x).2) + gridWork K T

theorem binary_recovery {d : ℕ} (hd : 0 < d) :
    ∃ Q : Polynomial ℕ, ∀ X : Finset (Fin d → ℤ), X.Nonempty →
    (M X:ℝ) ≤ (X.card:ℝ)^(5/2:ℝ)*max (1/256:ℝ) (1/10000*√(Real.log X.card)) →
    let s := tape vectorKey (supp X) (C X)
    let Y := solve d s
    0 ∈ Y ∧ C X = C Y ∧ Congruent X Y ∧
    (∀ Z : Finset (Fin d → ℤ), C X = C Z → Congruent X Z) ∧ cost d s ≤ Q.eval s.length := by
  obtain ⟨Q,hQ⟩ := grid_16A hd
  refine ⟨Polynomial.X^2 + Q.comp (Polynomial.X+1),?_⟩
  intro X hx hm
  have h : Parses vectorKey (getVector d) := getVector_append
  obtain ⟨hz,hc,he,hu,hw⟩ := hQ X hx hm (C X) (fun _ _ => rfl)
  have hk := key_count h (supp X) (C X)
  dsimp only [solve,cost,keys]
  rw [load_keys h,counts_table h,Polynomial.eval_add,Polynomial.eval_pow,Polynomial.eval_X,
    Polynomial.eval_comp,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one]
  refine ⟨hz,hc,he,hu,Nat.add_le_add ?_ (hw.trans (nat_eval_mono Q (grid_input _ _)))⟩
  have ht := sum_le_sum (s := supp X) (fun x _ => (dictionary_spec h (supp X) (C X) x).2)
  rw [sum_const,smul_eq_mul] at ht
  rw [pow_two]
  exact ht.trans (Nat.mul_le_mul_right _ hk)

end PhaseRecovery.Tape
#print axioms PhaseRecovery.Tape.binary_recovery
