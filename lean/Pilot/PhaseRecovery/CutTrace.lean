import Pilot.PhaseRecovery.CutTensor
import Mathlib.LinearAlgebra.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

open Matrix Finset
namespace PhaseRecovery.Cut
variable {ι κ α β : Type*} [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]

theorem frob_nonneg (A : Matrix ι κ ℝ) : 0 ≤ frobSq A :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem trace_sq_le (A : Matrix ι κ ℝ) (B : Matrix κ ι ℝ) :
    (A*B).trace^2 ≤ frobSq A * frobSq B := by
  rw [← transpose_frob B]
  have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (ι × κ))
    (fun p => A p.1 p.2) (fun p => B p.2 p.1)
  simp only [Fintype.sum_prod_type] at h
  simpa only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,frobSq,rowSq,transpose_apply] using h

theorem trace_frob (A : Matrix ι κ ℝ) (B : Matrix κ ι ℝ) :
    |(A*B).trace| ≤ Real.sqrt (frobSq A) * Real.sqrt (frobSq B) := by
  rw [← Real.sqrt_mul (frob_nonneg A),← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (trace_sq_le A B)

theorem frob_trace (A : Matrix ι κ ℝ) : frobSq A = (A*Aᵀ).trace := by
  simp only [frobSq,rowSq,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,transpose_apply,sq]

theorem trace_project (P Q : Matrix ι ι ℝ) (hs : Qᵀ = Q) (hp : Q*Q = Q) :
    |(Q*P).trace| ≤ Real.sqrt Q.trace * Real.sqrt (frobSq P) := by
  have hh := trace_frob Q P
  rwa [frob_trace Q,hs,hp] at hh

theorem contract_sq (B : Matrix ι κ ℝ) (Q : Matrix ι ι ℝ) (hs : Qᵀ = Q) (hp : Q*Q = Q) :
    frobSq (Q*B) ≤ frobSq B := by
  have h := frob_nonneg (B-Q*B)
  rw [frob_trace,transpose_sub,transpose_mul,hs,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,
    Matrix.trace_sub,Matrix.trace_sub,Matrix.trace_sub] at h
  have ht : (Q*B*(Bᵀ*Q)).trace = (Q*B*Bᵀ).trace := by
    rw [← Matrix.mul_assoc,Matrix.trace_mul_comm,← Matrix.mul_assoc,← Matrix.mul_assoc,hp]
  have hu : (B*(Bᵀ*Q)).trace = (Q*B*Bᵀ).trace := by
    rw [← Matrix.mul_assoc,Matrix.trace_mul_comm,← Matrix.mul_assoc]
  rw [frob_trace,frob_trace,transpose_mul,hs,ht]
  linarith only [h,ht,hu]

theorem residual_sq (B : Matrix ι α ℝ) (Y : Matrix α β ℝ) (D : Matrix β ι ℝ)
    (Q : Matrix ι ι ℝ) (hs : Qᵀ = Q) (hp : Q*Q = Q) (c : ℝ) (hc0 : 0 ≤ c)
    (hop : ∀ x : α → ℝ, ∑ j, (∑ i, x i*Y i j)^2 ≤ c * ∑ i, x i^2) :
    (Q*(B*Y*D)).trace^2 ≤ c*frobSq B*frobSq D := by
  have h : frobSq (Q*B*Y) ≤ c * frobSq (Q*B) := by
    unfold frobSq rowSq
    rw [mul_sum]
    exact sum_le_sum fun i _ => hop ((Q*B) i)
  have hc : c*frobSq (Q*B) ≤ c*frobSq B := by
    exact mul_le_mul_of_nonneg_left (contract_sq B Q hs hp) hc0
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc]
  exact (trace_sq_le _ _).trans (mul_le_mul_of_nonneg_right (h.trans hc) (frob_nonneg D))

end PhaseRecovery.Cut
#print axioms PhaseRecovery.Cut.trace_project
#print axioms PhaseRecovery.Cut.residual_sq


