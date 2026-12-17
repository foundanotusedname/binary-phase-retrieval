import Pilot.PhaseRecovery.MinorSize
import Mathlib.LinearAlgebra.Matrix.Adjugate

open Matrix Finset
namespace PhaseRecovery.LinearPool

variable {k : ℕ}

/-- Clear the common denominator before testing consistency. -/
theorem cramer_solves (A : Matrix (Fin k) (Fin k) ℤ) (b : Fin k → ℤ)
    (hd : A.det ≠ 0) (i : Fin k) :
    ∑ j, (A i j : ℚ) * ((A.cramer b j : ℚ) / A.det) = b i := by
  have h := congrFun (Matrix.mulVec_cramer A b) i
  change ∑ j, A i j * A.cramer b j = A.det * b i at h
  simp_rw [← mul_div_assoc]
  rw [← sum_div,div_eq_iff (by exact_mod_cast hd : (A.det : ℚ) ≠ 0),mul_comm (b i : ℚ)]
  exact_mod_cast h

/-- Any consistent rational vector has these same numerators. -/
theorem cramer_forced (A : Matrix (Fin k) (Fin k) ℤ) (b : Fin k → ℤ)
    (hd : A.det ≠ 0) (v : Fin k → ℚ) (hv : ∀ i, ∑ j, (A i j : ℚ)*v j = b i) (i : Fin k) :
    v i = (A.cramer b i : ℚ) / A.det := by
  apply (eq_div_iff (by exact_mod_cast hd : (A.det:ℚ) ≠ 0)).mpr
  rw [mul_comm,Matrix.cramer_eq_adjugate_mulVec]
  symm
  change ((∑ j, A.adjugate i j * b j : ℤ) : ℚ) = _
  simp only [Int.cast_sum,Int.cast_mul]
  simp_rw [← hv,Finset.mul_sum,← mul_assoc]
  rw [sum_comm]
  have e (l : Fin k) : (∑ j, (A.adjugate i j:ℚ)*(A j l:ℚ)) =
      if i=l then (A.det:ℚ) else 0 := by
    have h := congrArg (fun M : Matrix (Fin k) (Fin k) ℤ => M i l) (Matrix.adjugate_mul A)
    simp only [Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,mul_ite,mul_one,mul_zero] at h
    exact_mod_cast h
  simp_rw [← Finset.sum_mul,e]
  simp

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Square pivot subsystem after fixing a set of free bits to one. -/
def pivot (X V L J : Finset G) (r : Fin k → ↥(rows V (V \ L))) (c : Fin k → ↥(V \ L)) :=
  (augmented X V L J).submatrix r (fun j => some (c j))

def target (X V L J : Finset G) (r : Fin k → ↥(rows V (V \ L))) (i : Fin k) : ℤ :=
  augmented X V L J (r i) none

theorem cramer_minor (X V L J : Finset G) (r : Fin k → ↥(rows V (V \ L)))
    (c : Fin k → ↥(V \ L)) (i : Fin k) :
    (pivot X V L J r c).cramer (target X V L J r) i =
    ((augmented X V L J).submatrix r (fun j => if j=i then none else some (c j))).det := by
  rw [Matrix.cramer_apply]
  apply congrArg Matrix.det
  ext a j
  by_cases h : j=i
  · subst j
    simp [target]
  · simp [h,Ne.symm h,pivot,Matrix.updateCol_apply]

theorem pool_backsolve_size (X V L J : Finset G) (hj : J ⊆ V)
    (r : Fin k → ↥(rows V (V \ L))) (c : Fin k → ↥(V \ L))
    (hd : (pivot X V L J r c).det ≠ 0) :
    let A := pivot X V L J r c
    let b := target X V L J r
    let B := (k.size+(X.card+2*V.card+2).size)*k+1
    A.det.natAbs.size ≤ B ∧ (∀ j, (A.cramer b j).natAbs.size ≤ B) ∧
    (∀ v : Fin k → ℚ, (∀ i, ∑ j, (A i j:ℚ)*v j = b i) ↔
      ∀ i, v i = (A.cramer b i:ℚ)/A.det) := by
  dsimp only
  refine ⟨pool_minor_size X V L J hj k r (fun j => some (c j)),?_,?_⟩
  · intro j
    rw [cramer_minor]
    exact pool_minor_size X V L J hj k r _
  · intro v
    constructor
    · exact cramer_forced _ _ hd v
    · intro hv i
      simp_rw [hv]
      exact cramer_solves _ _ hd i

end PhaseRecovery.LinearPool
#print axioms PhaseRecovery.LinearPool.pool_backsolve_size

