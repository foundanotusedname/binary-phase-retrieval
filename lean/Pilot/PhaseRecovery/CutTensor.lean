import Mathlib.Data.Matrix.Kronecker
import Mathlib.Data.Matrix.Hadamard
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open Matrix Finset
open scoped Kronecker
namespace PhaseRecovery.Cut
variable {ι κ α β γ δ : Type*}

def rowSq [Fintype κ] (A : Matrix ι κ ℝ) (i : ι) := ∑ k, (A i k)^2

def frobSq [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) := ∑ i, rowSq A i

def leftPair (A : Matrix ι α ℝ) (B : Matrix ι β ℝ) : Matrix ι (α × β) ℝ :=
  Matrix.of fun i j => A i j.1 * B i j.2

def rightPair (A : Matrix α ι ℝ) (B : Matrix β ι ℝ) : Matrix (α × β) ι ℝ :=
  Matrix.of fun j i => A j.1 i * B j.2 i

theorem row_tensor [Fintype α] [Fintype β] (A : Matrix ι α ℝ) (B : Matrix κ β ℝ) (i : ι) (j : κ) :
    rowSq (A ⊗ₖ B) (i,j) = rowSq A i * rowSq B j := by
  simp only [rowSq,Fintype.sum_prod_type,Matrix.kroneckerMap_apply,mul_pow,sum_mul,mul_sum]
  exact sum_comm

theorem left_tensor [Fintype α] [Fintype β] (A : Matrix ι α ℝ) (B : Matrix ι β ℝ) (i : ι) :
    rowSq (leftPair A B) i = rowSq A i * rowSq B i := row_tensor A B i i

theorem right_tensor [Fintype α] [Fintype β] (A : Matrix α ι ℝ) (B : Matrix β ι ℝ) (i : ι) :
    rowSq (rightPair A B)ᵀ i = rowSq Aᵀ i * rowSq Bᵀ i := left_tensor Aᵀ Bᵀ i

theorem frob_tensor [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]
    (A : Matrix ι α ℝ) (B : Matrix κ β ℝ) : frobSq (A ⊗ₖ B) = frobSq A * frobSq B := by
  simp only [frobSq,Fintype.sum_prod_type,row_tensor,sum_mul,mul_sum]
  exact sum_comm

theorem transpose_frob [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) : frobSq Aᵀ = frobSq A := by
  simp only [frobSq,rowSq,transpose_apply]
  exact sum_comm

theorem tensor_factor [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (A : Matrix ι α ℝ) (R : Matrix α β ℝ) (B : Matrix β κ ℝ)
    (D : Matrix ι γ ℝ) (S : Matrix γ δ ℝ) (E : Matrix δ κ ℝ) :
    (A*R*B) ⊙ (D*S*E) = leftPair A D * (R ⊗ₖ S) * rightPair B E := by
  ext i j
  have he := congrArg (fun P : Matrix (ι × ι) (κ × κ) ℝ => P (i,i) (j,j))
    (Matrix.mul_kronecker_mul (A*R) B (D*S) E)
  rw [Matrix.mul_kronecker_mul A R D S] at he
  exact he

theorem tensor_four [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (A : Matrix ι α ℝ) (R : Matrix α β ℝ) (B : Matrix β ι ℝ)
    (D : Matrix ι γ ℝ) (S : Matrix γ δ ℝ) (E : Matrix δ ι ℝ) :
    let T := A*R*B + D*S*E
    T ⊙ Tᵀ =
      (leftPair A Bᵀ * (R ⊗ₖ Rᵀ) * rightPair B Aᵀ + leftPair A Eᵀ * (R ⊗ₖ Sᵀ) * rightPair B Dᵀ) +
      (leftPair D Bᵀ * (S ⊗ₖ Rᵀ) * rightPair E Aᵀ + leftPair D Eᵀ * (S ⊗ₖ Sᵀ) * rightPair E Dᵀ) := by
  dsimp only
  rw [transpose_add,transpose_mul,transpose_mul,transpose_mul,transpose_mul,
    ← Matrix.mul_assoc Bᵀ,← Matrix.mul_assoc Eᵀ,Matrix.add_hadamard,
    Matrix.hadamard_add,Matrix.hadamard_add,tensor_factor,tensor_factor,tensor_factor,tensor_factor]

end PhaseRecovery.Cut
#print axioms PhaseRecovery.Cut.tensor_four
#print axioms PhaseRecovery.Cut.frob_tensor

