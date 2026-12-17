import Pilot.PhaseRecovery.CutTrace
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Matrix.Rank

open Matrix Finset
namespace PhaseRecovery.Cut
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

theorem gram_basis (R : Matrix ι κ ℝ) :
    ∃ (O : Matrix ι ι ℝ) (v : ι → ℝ), Oᵀ*O = 1 ∧ O*Oᵀ = 1 ∧ (∀ i, 0 ≤ v i) ∧
      R*Rᵀ = O * diagonal v * Oᵀ ∧ ∑ i, v i = frobSq R ∧ (diagonal v).rank ≤ R.rank := by
  let h := Matrix.isHermitian_mul_conjTranspose_self R
  let O : Matrix ι ι ℝ := h.eigenvectorUnitary
  let v := h.eigenvalues
  have ho : Oᵀ*O = 1 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose]
    exact unitary.coe_star_mul_self h.eigenvectorUnitary
  have hu : O*Oᵀ = 1 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose]
    exact unitary.coe_mul_star_self h.eigenvectorUnitary
  have hd : R*Rᵀ = O * diagonal v * Oᵀ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial R, ← Matrix.conjTranspose_eq_transpose_of_trivial O, ← Matrix.star_eq_conjTranspose]
    exact h.spectral_theorem
  refine ⟨O,v,ho,hu,Matrix.eigenvalues_self_mul_conjTranspose_nonneg R,hd,?_,?_⟩
  · rw [frob_trace,hd,Matrix.trace_mul_cycle,ho,Matrix.one_mul,Matrix.trace_diagonal]
  · have he : diagonal v = Oᵀ * (R*Rᵀ) * O := by
      rw [hd, ← Matrix.mul_assoc, ← Matrix.mul_assoc,ho,Matrix.one_mul,
        Matrix.mul_assoc,ho,Matrix.mul_one]
    rw [he]
    exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans
      (Matrix.rank_mul_le_left _ _))

omit [DecidableEq ι] in
theorem gram_quad (R : Matrix ι κ ℝ) (x : ι → ℝ) :
    (∑ j, (∑ i, x i*R i j)^2) = (x ᵥ* (R*Rᵀ)) ⬝ᵥ x := by
  rw [← Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
  simp only [dotProduct,Matrix.vecMul,Matrix.col_apply,sq]

theorem diagonal_bound (Y : Matrix ι κ ℝ) (O : Matrix ι ι ℝ) (v : ι → ℝ)
    (hu : O*Oᵀ = 1) (hg : Y*Yᵀ = O * diagonal v * Oᵀ)
    (c : ℝ) (hv : ∀ i, v i ≤ c) (x : ι → ℝ) :
    (∑ j, (∑ i, x i*Y i j)^2) ≤ c * ∑ i, x i^2 := by
  have hx : ∑ i, (x ᵥ* O) i ^ 2 = ∑ i, x i ^ 2 := by
    have ht := gram_quad O x
    rw [hu,Matrix.vecMul_one] at ht
    simpa only [sq,Matrix.vecMul,dotProduct,Matrix.col_apply] using ht
  rw [gram_quad,hg,← Matrix.vecMul_vecMul,← Matrix.dotProduct_mulVec,
    Matrix.mulVec_transpose,← Matrix.vecMul_vecMul,← hx,mul_sum]
  unfold dotProduct
  refine sum_le_sum fun i _ => ?_
  rw [Matrix.vecMul_diagonal]
  calc
    _ = v i * (x ᵥ* O) i ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hv i) (sq_nonneg _)

theorem spectral_cut (R : Matrix ι κ ℝ) {c : ℝ} (hc : 0 ≤ c) :
    ∃ P : Matrix ι ι ℝ, Pᵀ = P ∧ P*P = P ∧ P.trace = (P.rank : ℝ) ∧ P.rank ≤ R.rank ∧
      P.trace*c ≤ frobSq R ∧
      ∀ x : ι → ℝ, (∑ j, (∑ i, x i*(((1-P)*R : Matrix ι κ ℝ) i j))^2) ≤ c * ∑ i, x i^2 := by
  classical
  obtain ⟨O,v,ho,hu,hv,hd,hs,hr⟩ := gram_basis R
  let f : ι → ℝ := fun i => if c < v i then 1 else 0
  let P := O * diagonal f * Oᵀ
  have hsym : Pᵀ = P := by
    simp [P,Matrix.transpose_mul,Matrix.mul_assoc]
  have hdiag : Oᵀ * P * O = diagonal f := by
    unfold P
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,ho,Matrix.one_mul,Matrix.mul_assoc,ho,Matrix.mul_one]
  have hproj : P*P = P := by
    unfold P
    have hf : (fun i => f i * f i) = f := by funext i; by_cases h : c < v i <;> simp [f,h]
    rw [Matrix.mul_assoc,← Matrix.mul_assoc Oᵀ,← Matrix.mul_assoc Oᵀ,ho,Matrix.one_mul,
      ← Matrix.mul_assoc,Matrix.mul_assoc O,Matrix.diagonal_mul_diagonal,hf]
  have hrank : P.rank = (diagonal f).rank := by
    apply le_antisymm
    · exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
    · rw [← hdiag]
      exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  have ht : P.trace = ∑ i, f i := by
    unfold P
    rw [Matrix.trace_mul_cycle,ho,Matrix.one_mul,Matrix.trace_diagonal]
  refine ⟨P,hsym,hproj,?_,?_,?_,?_⟩
  · rw [ht,hrank,Matrix.rank_diagonal,Fintype.card_subtype]
    simp [f,← Finset.sum_filter]
  · refine hrank.le.trans (le_trans ?_ hr)
    rw [Matrix.rank_diagonal,Matrix.rank_diagonal,Fintype.card_subtype,Fintype.card_subtype]
    apply card_le_card
    intro i hi
    have hi' : c < v i := by simpa [f] using hi
    exact mem_filter.mpr ⟨mem_univ _, (hc.trans_lt hi').ne'⟩
  · rw [ht,← hs,sum_mul]
    refine sum_le_sum fun i _ => ?_
    by_cases hi : c < v i
    · simpa [f,hi] using hi.le
    · simpa [f,hi] using hv i
  · let d := fun i => 1 - f i
    have he : (1-P)*O = O * diagonal d := by
      have hd' : diagonal d = 1 - diagonal f := by
        rw [← Matrix.diagonal_one,Matrix.diagonal_sub]
      rw [hd',Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Matrix.one_mul]
      unfold P
      rw [Matrix.mul_assoc,ho,Matrix.mul_one]
    have he' : Oᵀ*(1-P) = diagonal d * Oᵀ := by
      simpa [Matrix.transpose_mul,hsym] using congrArg Matrix.transpose he
    apply diagonal_bound ((1-P)*R) O (fun i => d i * v i * d i) hu _ c
    · intro i
      by_cases hi : c < v i
      · simpa [d,f,hi] using hc
      · simpa [d,f,hi] using le_of_not_gt hi
    · rw [Matrix.transpose_mul,Matrix.transpose_sub,Matrix.transpose_one,hsym,
        ← Matrix.mul_assoc,Matrix.mul_assoc (1-P) R,hd,← Matrix.mul_assoc,
        ← Matrix.mul_assoc,he,Matrix.mul_assoc _ Oᵀ,he',Matrix.mul_assoc O (diagonal d),
        Matrix.diagonal_mul_diagonal,← Matrix.mul_assoc,Matrix.mul_assoc O,
        Matrix.diagonal_mul_diagonal]

theorem truncate (R : Matrix ι κ ℝ) (r : ℕ) (hr : 0 < r) :
    ∃ L Y : Matrix ι κ ℝ, R = L + Y ∧ L.rank ≤ r ∧
      ∀ x : ι → ℝ, (∑ j, (∑ i, x i*Y i j)^2) ≤ frobSq R / r * ∑ i, x i^2 := by
  have hpos : (0 : ℝ) < r := by exact_mod_cast hr
  obtain ⟨P,_,_,ht,_,he,hop⟩ := spectral_cut R (div_nonneg (frob_nonneg R) hpos.le)
  by_cases hz : frobSq R = 0
  · refine ⟨0,R,by simp,by simp,?_⟩
    have hzero : R = 0 := by
      ext i j
      have h1 : rowSq R i ≤ frobSq R := single_le_sum
        (f := rowSq R) (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i)
      have h2 : (R i j)^2 ≤ rowSq R i := single_le_sum
        (f := fun j => (R i j)^2) (fun _ _ => sq_nonneg _) (mem_univ j)
      rw [Matrix.zero_apply]
      nlinarith
    rw [hz,hzero]
    simp
  · refine ⟨P*R,(1-P)*R,by rw [← Matrix.add_mul,add_sub_cancel,Matrix.one_mul],
      (Matrix.rank_mul_le_left _ _).trans ?_,hop⟩
    rw [ht,← mul_div_assoc,div_le_iff₀ hpos,mul_comm (frobSq R)] at he
    exact_mod_cast le_of_mul_le_mul_right he (lt_of_le_of_ne (frob_nonneg R) (Ne.symm hz))

theorem column_projection (L : Matrix ι κ ℝ) :
    ∃ P : Matrix ι ι ℝ, Pᵀ = P ∧ P*P = P ∧ P.trace ≤ (L.rank : ℝ) ∧ (1-P)*L = 0 := by
  obtain ⟨P,hpt,hpp,ht,hr,_,hop⟩ := spectral_cut L (le_refl (0 : ℝ))
  refine ⟨P,hpt,hpp,ht.trans_le (by exact_mod_cast hr),?_⟩
  let Y : Matrix ι κ ℝ := (1-P)*L
  change Y = 0
  ext i j
  have h : ∑ k, (Y i k)^2 ≤ 0 := by
    simpa [Y] using hop (fun u => if i = u then 1 else 0)
  have h' : (Y i j)^2 ≤ ∑ k, (Y i k)^2 :=
    single_le_sum (f := fun k => (Y i k)^2) (fun _ _ => sq_nonneg _) (mem_univ j)
  rw [Matrix.zero_apply]
  nlinarith

end PhaseRecovery.Cut
#print axioms PhaseRecovery.Cut.spectral_cut
#print axioms PhaseRecovery.Cut.truncate
#print axioms PhaseRecovery.Cut.column_projection
