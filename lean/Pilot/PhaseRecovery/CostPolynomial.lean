import Pilot.PhaseRecovery.TotalWork
import Mathlib.Algebra.Polynomial.Eval.Defs

open Finset Filter Real
namespace PhaseRecovery.LinearPool

/-- A polynomial over the natural numbers for the work of the enumerator.
The exponent d is fixed once the promised leading constant has been fixed. -/
noncomputable def workPolynomial (d : ℕ) : Polynomial ℕ :=
  let s := (Polynomial.X : Polynomial ℕ)
  let u := s^d
  let m := s+s^2*u
  let row := fun a : Polynomial ℕ => a*(a+1+1)+a
  let test := fun a : Polynomial ℕ =>
    a*(a*3+row a+1+1)+(a*a)*(a*3+row a+1+1+1)+1
  let key := 2*s*(s+1)+(2*s)*(s*(s+1))+2*s*(s+1)
  let params := s*(6*s+4)+s^2*(9*s+5)+s*(3*s+4+s*(s+2))+60*(3*s+1)
  let setup := 2*(s^2+1)^2+s*s^2*(row s+3*s+s+6)+s*(s+1)+s^2*(s^2+1)+
    s^2*(row s+3*s+1+s*(2*(s+1)+1))+(s^2+s+1)^2+s^2*s
  let prep := s^2*(s*(2*(s+1)+1+1)+3*s+2+setup)
  let r := 2*s+2
  let pivot := r+s+s*(s+1)*(2*r+4)
  let q := (4*(s+(s+2)+2)^2+1)^2
  let elim := s*((s^2*s)*(r+3)+pivot)*q
  let dec := s*(s+2)*q+2*s
  params+s*(test (s+2)+3)+prep+s^2*elim+s^2*(u*(dec+test s))+m*(key+m*(s+1))

set_option maxHeartbeats 900000 in
theorem eval_workPolynomial (d s : ℕ) : (workPolynomial d).eval s = totalCap s (s^d) := by
  simp only [workPolynomial,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_X,Polynomial.eval_one,Polynomial.eval_ofNat]
  rfl

variable {G : Type*} [AddCommGroup G] [LinearOrder G]

theorem polynomial_enumeration (a : ℝ) (ha : 0 < a) :
    ∃ P : Polynomial ℕ, ∀ᶠ n : ℕ in atTop, ∀ X : Finset G, X.card = n →
      (M X:ℝ) ≤ a*(n:ℝ)^(5/2:ℝ)*√(log n) → ∀ flag records, (∀ i ∈ supp X, records i = C X i) →
      let D := fromTable flag (supp X) records
      (∀ Z ∈ D, C X = C Z) ∧ (∀ Z : Finset G, C X = C Z → ∃! Y, Y ∈ D ∧ related flag Z Y) ∧
      totalWork flag (supp X) records ≤ P.eval (supp X).card := by
  obtain ⟨d,hd⟩ := recovery_work_16B (G := G) a ha
  refine ⟨workPolynomial d,?_⟩
  filter_upwards [hd] with n h X hx hm flag records hr
  rw [eval_workPolynomial]
  exact h X hx hm flag records hr

end PhaseRecovery.LinearPool
#print axioms PhaseRecovery.LinearPool.polynomial_enumeration
