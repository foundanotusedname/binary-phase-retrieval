import Pilot.PhaseRecovery.Enumerate
import Pilot.PhaseRecovery.EncodingSize
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Fintype.Perm

open Finset Matrix
namespace PhaseRecovery.LinearPool

theorem det_abs_bound {k b : ℕ} (A : Matrix (Fin k) (Fin k) ℤ)
    (ha : ∀ i j, |A i j| ≤ (b:ℤ)) : |A.det| ≤ (↑k*(b:ℤ))^k := by
  rw [Matrix.det_apply']
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin k), (b:ℤ)^k := by
      refine sum_le_sum fun σ _ => ?_
      have hsign : |(↑(Equiv.Perm.sign σ):ℤ)| = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]
      rw [abs_mul,Int.cast_id,hsign,one_mul,Finset.abs_prod]
      have h := prod_le_prod (s := (univ : Finset (Fin k)))
        (f := fun i => |A (σ i) i|) (g := fun _ => (b:ℤ)) (fun _ _ => abs_nonneg _) (fun i _ => ha _ _)
      simpa using h
    _ ≤ _ := by
      rw [sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul,mul_pow]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le_pow k) (by positivity)

theorem det_bit_size {k b : ℕ} (A : Matrix (Fin k) (Fin k) ℤ)
    (ha : ∀ i j, |A i j| ≤ (b:ℤ)) : A.det.natAbs.size ≤ (k.size+b.size)*k+1 := by
  have h := det_abs_bound A ha
  rw [← Int.natCast_natAbs] at h
  have h1 : A.det.natAbs ≤ (k*b)^k := by exact_mod_cast h
  have h2 : k*b ≤ 2^(k.size+b.size) := by
    rw [pow_add]; exact Nat.mul_le_mul (Nat.lt_size_self k).le (Nat.lt_size_self b).le
  rw [Nat.size_le,pow_succ, pow_mul]
  have h3 := h1.trans (Nat.pow_le_pow_left h2 k)
  have h4 : 0 < (2^(k.size+b.size))^k := by positivity
  omega

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def fixedRhs (X L J : Finset G) (d : G) : ℤ :=
  ((C X d-C L d:ℕ):ℤ) - ∑ j ∈ J, (column L j d:ℤ)

theorem matrix_coeff_bound (L : Finset G) (i d : G) : |(column L i d:ℤ)| ≤ 2 := by
  unfold column; split_ifs <;> norm_num

theorem fixed_rhs_bound (X V L J : Finset G) (hj : J ⊆ V) (d : G) :
    |fixedRhs X L J d| ≤ (X.card:ℤ)+2*V.card := by
  have hc : C X d ≤ X.card := card_filter_le _ _
  have hs : |∑ j ∈ J, (column L j d:ℤ)| ≤ (2:ℤ)*V.card := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h := sum_le_sum (s := J) (fun i _ => matrix_coeff_bound L i d)
    rw [sum_const,nsmul_eq_mul,mul_comm] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_card hj) (by norm_num))
  unfold fixedRhs
  exact (abs_sub _ _).trans (add_le_add (by rw [Nat.abs_cast]; omega) hs)

def augmented (X V L J : Finset G) : Matrix ↥(rows V (V \ L)) (Option ↥(V \ L)) ℤ :=
  Matrix.of fun d x => x.elim (fixedRhs X L J d.val) fun y => ↑(column L y.val d.val)

theorem augmented_design (X V L : Finset G) (d : ↥(rows V (V \ L))) (x : ↥(V \ L)) :
    (augmented X V L ∅ d (some x):ℚ) = design V L d x ∧
    (augmented X V L ∅ d none:ℚ) = rhs V L (C X) d := by
  simp [augmented,design,rhs,fixedRhs]

theorem pool_minor_size (X V L J : Finset G) (hj : J ⊆ V) (k : ℕ)
    (r : Fin k → ↥(rows V (V \ L))) (c : Fin k → Option ↥(V \ L)) :
    ((augmented X V L J).submatrix r c).det.natAbs.size ≤
      (k.size+(X.card+2*V.card+2).size)*k+1 := by
  apply det_bit_size
  intro i j
  rw [Matrix.submatrix_apply,augmented,Matrix.of_apply]
  cases c j with
  | none =>
    simp only [Option.elim_none]
    have h := fixed_rhs_bound X V L J hj (r i).val
    omega
  | some x =>
    simp only [Option.elim_some]
    have h := matrix_coeff_bound L x.val (r i).val
    omega

end PhaseRecovery.LinearPool
#print axioms PhaseRecovery.LinearPool.pool_minor_size
