import Pilot.PhaseRecovery.CutSubst

open Finset Matrix
noncomputable section
namespace PhaseRecovery.Cut
open Expansion
variable {ι G : Type*} [Fintype ι]

def paired (T : Matrix ι ι ℝ) := T ⊙ Tᵀ

omit [Fintype ι] in
theorem paired_diff (M N : Matrix ι ι ℝ) {a b : ℝ} (hm : ∀ i j, |M i j| ≤ a)
    (hn : ∀ i j, |N i j| ≤ b) (i j : ι) :
    |(paired N - paired M) i j| ≤ a*|(N-M) i j| + b*|(N-M) j i| := by
  have h : (paired N - paired M) i j = M j i*(N-M) i j + N i j*(N-M) j i := by
    simp only [paired,Matrix.sub_apply,Matrix.hadamard_apply,Matrix.transpose_apply]
    ring
  rw [h]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (hm _ _) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right (hn _ _) (abs_nonneg _))

theorem paired_error (M N : Matrix ι ι ℝ) {a b e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (he : 0 ≤ e)
    (hm : ∀ i j, |M i j| ≤ a) (hn : ∀ i j, |N i j| ≤ b)
    (hd : frobSq (N-M) ≤ e^2) (ht : ∑ i, |(N-M) i i| ≤ e) :
    frobSq (paired N - paired M) ≤ ((a+b)*e)^2 ∧
    (paired M).trace - (a+b)*e ≤ (paired N).trace := by
  constructor
  · rw [add_mul]
    refine matrix_bound _ (fun p => a*|(N-M) p.1 p.2|) (fun p => b*|(N-M) p.2 p.1|)
      (mul_nonneg ha he) (mul_nonneg hb he) ?_ ?_ (paired_diff M N hm hn)
    · simp only [mul_pow,sq_abs,← mul_sum,← matrix_sq]
      exact mul_le_mul_of_nonneg_left hd (sq_nonneg _)
    · have h' := (transpose_frob (N-M)).trans_le hd
      rw [matrix_sq] at h'
      simp only [mul_pow,sq_abs,← mul_sum]
      exact mul_le_mul_of_nonneg_left h' (sq_nonneg _)
  · have h : |(paired N - paired M).trace| ≤ (a+b)*e := by
      unfold Matrix.trace
      refine (abs_sum_le_sum_abs _ _).trans ?_
      refine (sum_le_sum (s := univ) (fun i _ => paired_diff M N hm hn i i)).trans ?_
      simp only [← add_mul,← mul_sum]
      exact mul_le_mul_of_nonneg_left ht (add_nonneg ha hb)
    rw [Matrix.trace_sub] at h
    linarith [(abs_le.mp h).1]

theorem matrix_peak [DecidableEq ι] (T E : Matrix ι ι ℝ) {k e : ℝ}
    (hk : 0 ≤ k) (he : 0 ≤ e) (ht : ∀ i j, |T i j| ≤ k)
    (hp : ∀ i j, i ≠ j → |T i j| ≤ |E i j| ∨ |T j i| ≤ |E j i|)
    (hs : frobSq E ≤ (Fintype.card ι * e)^2) :
    frobSq (paired T) ≤ (Real.sqrt (Fintype.card ι)*k^2 + Real.sqrt 2*k*(Fintype.card ι * e))^2 := by
  have h (i j : ι) : (paired T i j)^2 ≤ (if i=j then (k^2)^2 else 0) +
      k^2*((E i j)^2+(E j i)^2) := by
    change (T i j * T j i)^2 ≤ _
    rw [mul_pow,mul_add]
    have h1 := sq_le_sq.mpr ((ht i j).trans (le_abs_self k))
    have h2 := sq_le_sq.mpr ((ht j i).trans (le_abs_self k))
    split_ifs with hij
    · rw [sq (k^2)]
      exact (mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)).trans
        (le_add_of_nonneg_right (by positivity))
    · rw [zero_add]
      rcases hp i j hij with hd|hd
      · rw [mul_comm]
        exact (mul_le_mul h2 (sq_le_sq.mpr hd) (sq_nonneg _) (sq_nonneg _)).trans
          (le_add_of_nonneg_right (by positivity))
      · exact (mul_le_mul h1 (sq_le_sq.mpr hd) (sq_nonneg _) (sq_nonneg _)).trans
          (le_add_of_nonneg_left (by positivity))
  have hh := sum_le_sum (s := univ) (fun i _ => sum_le_sum (s := univ) (fun j _ => h i j))
  simp only [sum_add_distrib,sum_ite_eq,mem_univ,if_true,sum_const,card_univ,nsmul_eq_mul,
    ← mul_sum] at hh
  have hz : (∑ i, ∑ j, (E j i)^2) = frobSq E := sum_comm
  rw [hz] at hh
  change frobSq (paired T) ≤ (Fintype.card ι : ℝ)*(k^2)^2 + k^2*(frobSq E + frobSq E) at hh
  refine hh.trans ?_
  rw [add_sq,mul_pow,Real.sq_sqrt (by positivity),mul_pow,mul_pow,Real.sq_sqrt (by norm_num)]
  have h0 : 0 ≤ 2*(Real.sqrt (Fintype.card ι)*k^2)*(Real.sqrt 2*k*(Fintype.card ι * e)) := by positivity
  nlinarith only [h0,mul_le_mul_of_nonneg_left hs (sq_nonneg k)]

variable [AddCommGroup G] [DecidableEq G]

theorem orig_trace (X Z A : Finset G) (w : G) (hw : 1/2 ≤ |conv X Z A w|) :
    (A.card:ℝ)/4 ≤ (paired (orig X Z A w)).trace := by
  have h := pow_le_pow_left₀ (by norm_num) hw 2
  rw [sq_abs] at h
  simp only [paired,orig,Matrix.trace,Matrix.diag_apply,Matrix.hadamard_apply,Matrix.transpose_apply,
    Matrix.of_apply,add_sub_cancel_right,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,← sq]
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg A.card)]

theorem orig_bound [LinearOrder G] [IsOrderedAddMonoid G] {X Z A B : Finset G}
    (hc : C X = C Z) (hn : X.Nonempty) (ha : A.Nonempty)
    (hw : W X Z = A ∪ B) (hd : Disjoint A B) (w : G)
    (hmin : ∀ j < w, |conv X Z A j| ≤ |conv X Z A j-Clip.u X Z j|) :
    frobSq (paired (orig X Z A w)) ≤ (Real.sqrt A.card * (K0 X Z)^2 +
      Real.sqrt 2 * K0 X Z * (A.card * e0 X Z A B))^2 := by
  let F : Matrix ↥A ↥A ℝ := Matrix.of fun a b => conv X Z A (w+a.val-b.val)-Clip.u X Z (w+a.val-b.val)
  have he : frobSq F ≤ (Fintype.card ↥A * e0 X Z A B)^2 := by
    have hh (b : ↥A) : rowSq Fᵀ b ≤ A.card * (e0 X Z A B)^2 := by
      have h := local_error hc hn ha hw hd (fun a => w+a-b.val) (fun a b' => by
        rw [show w+b'-b.val-(w+a-b.val) = b'-a by abel])
      rw [← sums_on A (fun a => (conv X Z A (w+a-b.val)-Clip.u X Z (w+a-b.val))^2)] at h
      exact h
    rw [← transpose_frob]
    exact (total_rows _ hh).trans_eq (by rw [Fintype.card_coe]; ring)
  have hp (i j : ↥A) (hij : i.val < j.val) : |orig X Z A w i j| ≤ |F i j| := by
    exact hmin _ (sub_lt_iff_lt_add.mpr (add_lt_add_left hij w))
  have h := matrix_peak (orig X Z A w) F (K0_nonneg _ _) (e0_nonneg _ _ _ _)
    (fun _ _ => conv_abs hc _ _) (fun i j hij => (lt_or_gt_of_ne (mt Subtype.ext hij)).imp
      (hp i j) (hp j i)) he
  rw [Fintype.card_coe] at h
  exact h

end PhaseRecovery.Cut
#print axioms PhaseRecovery.Cut.paired_error
#print axioms PhaseRecovery.Cut.matrix_peak
#print axioms PhaseRecovery.Cut.orig_bound

