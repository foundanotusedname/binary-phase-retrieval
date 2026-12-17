import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
open Finset Matrix Module
open scoped RealInnerProductSpace
namespace PhaseRecovery.LinearPool
variable {ι κ : Type*} [Fintype ι]

/-- Extension to the reals carries a rational rank factorization to one of the same width. -/
theorem rank_extension (A : Matrix κ ι ℚ) : (A.map (algebraMap ℚ ℝ)).rank ≤ A.rank := by
  classical
  let F := A.mulVecLin
  let U := LinearMap.range F
  let e := (Module.finBasis ℚ U).equivFun
  let B := U.subtype.comp e.symm.toLinearMap
  let D := e.toLinearMap.comp F.rangeRestrict
  have h : B.comp D = F := by
    ext x i
    simp [B,D]
    rfl
  have he : LinearMap.toMatrix' B * LinearMap.toMatrix' D = A := by
    rw [← LinearMap.toMatrix'_comp,h]
    change LinearMap.toMatrix' A.mulVecLin = A
    rw [← Matrix.toLin'_apply']
    simp

  have hh := (Matrix.rank_mul_le_left ((LinearMap.toMatrix' B).map (algebraMap ℚ ℝ))
    ((LinearMap.toMatrix' D).map (algebraMap ℚ ℝ))).trans (Matrix.rank_le_card_width _)
  rw [Fintype.card_fin] at hh

  rw [← Matrix.map_mul,he] at hh
  exact hh

variable [DecidableEq ι]

/-- The Gram energy of the off-diagonal rows dominates a contribution from every kernel direction. -/
theorem frobenius (A : Matrix ι ι ℝ) (n : ℝ) (hn : 0 ≤ n) (hd : ∀ i, n ≤ A i i) :
    (finrank ℝ (LinearMap.ker A.toEuclideanLin) : ℝ) * n^2 ≤
      ∑ i, ∑ j ∈ univ.erase i, (A i j)^2 := by
  let K := LinearMap.ker A.toEuclideanLin
  let b := stdOrthonormalBasis ℝ K
  let u := K.subtypeₗᵢ ∘ b
  have ho : Orthonormal ℝ u := b.orthonormal.comp_linearIsometry K.subtypeₗᵢ
  let F := A - Matrix.diagonal (fun i => A i i)
  let row := fun i => (WithLp.equiv 2 (ι → ℝ)).symm (F i)
  have hr (i : ι) : ‖row i‖^2 = ∑ j ∈ univ.erase i, (A i j)^2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    change (∑ j, ‖F i j‖^2) = _
    rw [← add_sum_erase _ (fun j => ‖F i j‖^2) (mem_univ i)]
    have hz : F i i = 0 := by simp [F]
    rw [hz,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_add]
    refine sum_congr rfl fun j hj => ?_
    have hne := (mem_erase.mp hj).1
    simp [F,Matrix.diagonal_apply,Ne.symm hne,Real.norm_eq_abs,sq_abs]
  have hrow (k : Fin (finrank ℝ K)) (i : ι) :
      ⟪u k, row i⟫ = -(A i i * u k i) := by
    have hk : A.toEuclideanLin (u k) = 0 := (b k).property
    have hm : A *ᵥ (WithLp.equiv 2 (ι → ℝ)) (u k) = 0 := by
      rw [← Matrix.piLp_equiv_toEuclideanLin_apply,hk]
      rfl
    rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
    change (F *ᵥ (WithLp.equiv 2 (ι → ℝ)) (u k)) i = _
    rw [show F = A - Matrix.diagonal (fun i => A i i) from rfl,Matrix.sub_mulVec,hm,zero_sub,
      Pi.neg_apply,Matrix.mulVec_diagonal]
    rfl
  have hk (k : Fin (finrank ℝ K)) : n^2 ≤ ∑ i, ‖⟪u k, row i⟫‖^2 := by
    calc
      _ = n^2 * ‖u k‖^2 := by rw [ho.norm_eq_one]; ring
      _ = ∑ i, n^2 * ‖u k i‖^2 := by rw [PiLp.norm_sq_eq_of_L2,Finset.mul_sum]
      _ ≤ _ := by
        refine sum_le_sum fun i _ => ?_
        rw [hrow, norm_neg,norm_mul,mul_pow,Real.norm_eq_abs (A i i),sq_abs]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn (hd i) 2) (sq_nonneg _)
  calc
    _ = ∑ _k : Fin (finrank ℝ K), n^2 := by simp [K]
    _ ≤ ∑ k, ∑ i, ‖⟪u k, row i⟫‖^2 := sum_le_sum fun k _ => hk k
    _ = ∑ i, ∑ k, ‖⟪u k, row i⟫‖^2 := sum_comm
    _ ≤ _ := sum_le_sum fun i _ => (ho.sum_inner_products_le (row i)).trans_eq (hr i)

variable [Fintype κ]

theorem nullity_transfer (P : Matrix κ ι ℚ) :
    finrank ℚ (LinearMap.ker P.mulVecLin) ≤
      finrank ℝ (LinearMap.ker ((P.map (algebraMap ℚ ℝ))ᵀ * P.map (algebraMap ℚ ℝ)).toEuclideanLin) := by
  let A := P.map (algebraMap ℚ ℝ)
  have hq : P.rank + finrank ℚ (LinearMap.ker P.mulVecLin) = Fintype.card ι := by
    rw [Matrix.rank,LinearMap.finrank_range_add_finrank_ker,finrank_pi]
  have hr : A.rank + finrank ℝ (LinearMap.ker (Aᵀ * A).toEuclideanLin) = Fintype.card ι := by
    rw [← Matrix.rank_transpose_mul_self A,Matrix.rank_eq_finrank_range_toLin _
      (PiLp.basisFun 2 ℝ ι) (PiLp.basisFun 2 ℝ ι),← Matrix.toEuclideanLin_eq_toLin,
      LinearMap.finrank_range_add_finrank_ker, finrank_euclideanSpace]
  have h : A.rank ≤ P.rank := rank_extension P
  change _ ≤ finrank ℝ (LinearMap.ker (Aᵀ * A).toEuclideanLin)
  omega

theorem nullity_frobenius (P : Matrix κ ι ℚ) (A : Matrix ι ι ℝ)
    (he : A = (P.map (algebraMap ℚ ℝ))ᵀ * P.map (algebraMap ℚ ℝ))
    (n : ℕ) (hd : ∀ i, (n : ℝ) ≤ A i i) :
    (finrank ℚ (LinearMap.ker P.mulVecLin) : ℝ) * (n:ℝ)^2 ≤
      ∑ i, ∑ j ∈ univ.erase i, (A i j)^2 := by
  subst A
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (nullity_transfer P)) (sq_nonneg _)).trans
    (frobenius _ _ (Nat.cast_nonneg n) hd)

end PhaseRecovery.LinearPool
#print axioms PhaseRecovery.LinearPool.nullity_frobenius

