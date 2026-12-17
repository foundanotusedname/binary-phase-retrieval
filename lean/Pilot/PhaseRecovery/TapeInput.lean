import Pilot.PhaseRecovery.TapeOrder
import Pilot.PhaseRecovery.TapeGrid

open Finset Real
namespace PhaseRecovery.Tape
open Uniform LinearPool

/-- Cost of putting the records in canonical order, followed by the dictionary
    comparison and enumeration costs. Input length counts every bit of every row. -/
def sortedCost {G : Type} [AddCommGroup G] [LinearOrder G] (put : G → Stream) (get : Reader G)
    (flag : Bool) (xs : List Stream) :=
  let r := orderRows xs
  r.2 + enumerationCost put get flag r.1.flatten

theorem ordered_enumeration {G : Type} [AddCommGroup G] [LinearOrder G]
    {put : G → Stream} {get : Reader G} (h : Parses put get) (a : ℝ) (ha : 0 < a) :
    ∃ P : Polynomial ℕ, ∀ X : Finset G, X.Nonempty →
    (M X:ℝ) ≤ a*(X.card:ℝ)^(5/2:ℝ)*√(Real.log X.card) → ∀ flag (xs : List Stream),
    xs.Perm (records put (supp X) (C X)) →
    let D := enumerate put get flag (orderRows xs).1.flatten
    (∀ Z ∈ D, C X = C Z) ∧ (∀ Z : Finset G, C X = C Z → ∃! Y, Y ∈ D ∧ related flag Z Y) ∧
      sortedCost put get flag xs ≤ P.eval xs.flatten.length := by
  obtain ⟨P,hP⟩ := binary_enumeration h a ha
  refine ⟨Polynomial.X*(3*Polynomial.X+1)+P,?_⟩
  intro X hx hm flag xs hxs
  obtain ⟨hs,hc,hb⟩ := hP X hx hm flag
  obtain ⟨he,ht⟩ := orderRows_records _ _ _ _ hxs
  have hl : xs.flatten.length = (tape put (supp X) (C X)).length := hxs.flatten.length_eq
  dsimp only [sortedCost]
  rw [he,hl]
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_ofNat,
    Polynomial.eval_one]
  exact ⟨hs,hc,Nat.add_le_add ht hb⟩

theorem ordered_recovery {d : ℕ} (hd : 0 < d) :
    ∃ Q : Polynomial ℕ, ∀ X : Finset (Fin d → ℤ), X.Nonempty →
    (M X:ℝ) ≤ (X.card:ℝ)^(5/2:ℝ)*max (1/256:ℝ) (1/10000*√(Real.log X.card)) →
    ∀ xs : List Stream, xs.Perm (records vectorKey (supp X) (C X)) →
    let s := (orderRows xs).1.flatten
    let Y := solve d s
    0 ∈ Y ∧ C X = C Y ∧ Congruent X Y ∧
    (∀ Z : Finset (Fin d → ℤ), C X = C Z → Congruent X Z) ∧
      (orderRows xs).2 + cost d s ≤ Q.eval xs.flatten.length := by
  obtain ⟨Q,hQ⟩ := binary_recovery hd
  refine ⟨Polynomial.X*(3*Polynomial.X+1)+Q,?_⟩
  intro X hx hm xs hxs
  obtain ⟨hz,hc,he,hu,hw⟩ := hQ X hx hm
  obtain ⟨heq,ht⟩ := orderRows_records _ _ _ _ hxs
  have hl : xs.flatten.length = (tape vectorKey (supp X) (C X)).length := hxs.flatten.length_eq
  dsimp only
  rw [heq,hl]
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_ofNat,
    Polynomial.eval_one]
  exact ⟨hz,hc,he,hu,Nat.add_le_add ht hw⟩

end PhaseRecovery.Tape
#print axioms PhaseRecovery.Tape.ordered_enumeration
#print axioms PhaseRecovery.Tape.ordered_recovery
