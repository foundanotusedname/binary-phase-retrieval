import Pilot.PhaseRecovery.CutError

open Finset Matrix
noncomputable section
namespace PhaseRecovery.Cut
open Expansion
variable {ι G : Type*} [Fintype ι]

theorem matrix_sq (M : Matrix ι ι ℝ) : frobSq M = ∑ p : ι × ι, (M p.1 p.2)^2 := by
  simp only [Fintype.sum_prod_type,frobSq,rowSq]

theorem matrix_bound (M : Matrix ι ι ℝ) (f g : ι × ι → ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hf : ∑ p, (f p)^2 ≤ a^2) (hg : ∑ p, (g p)^2 ≤ b^2)
    (hm : ∀ i j, |M i j| ≤ f (i,j)+g (i,j)) : frobSq M ≤ (a+b)^2 := by
  rw [matrix_sq]
  refine le_trans (sum_le_sum ?_) (sum_sq_add univ _ _ ha hb hf hg)
  intro p _
  exact sq_le_sq.mpr ((hm _ _).trans (le_abs_self _))

theorem matrix_add (M N : Matrix ι ι ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hm : frobSq M ≤ a^2) (hn : frobSq N ≤ b^2) : frobSq (M+N) ≤ (a+b)^2 := by
  rw [matrix_sq] at hm hn ⊢
  exact sum_sq_add univ _ _ ha hb hm hn

theorem rowcol_bound (M : Matrix ι ι ℝ) (f : ι → ℝ) {h k e : ℝ} (hh : 0 ≤ h) (hk : 0 ≤ k)
    (he : 0 ≤ e) (hf : ∑ i, (f i)^2 ≤ Fintype.card ι * e^2)
    (hm : ∀ i j, |M i j| ≤ h*f j + k*f i) :
    frobSq M ≤ (Fintype.card ι*((h+k)*e))^2 ∧
    ∑ i, |M i i| ≤ Fintype.card ι*((h+k)*e) := by
  let n : ℝ := Fintype.card ι
  have hn : 0 ≤ n := Nat.cast_nonneg _
  constructor
  · rw [add_mul, mul_add]
    refine matrix_bound M (fun p => h*f p.2) (fun p => k*f p.1)
      (mul_nonneg hn (mul_nonneg hh he)) (mul_nonneg hn (mul_nonneg hk he)) ?_ ?_ hm
    · simp only [Fintype.sum_prod_type]
      rw [sum_const,card_univ,nsmul_eq_mul]
      simp only [mul_pow,← mul_sum]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf (sq_nonneg h))
        hn).trans_eq (by unfold n; ring)
    · simp only [Fintype.sum_prod_type]
      rw [sum_comm,sum_const,card_univ,nsmul_eq_mul]
      simp only [mul_pow,← mul_sum]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf (sq_nonneg k))
        hn).trans_eq (by unfold n; ring)
  · have hu := cs_bound univ (fun _ => 1) f (Real.sqrt_nonneg n)
      (mul_nonneg (Real.sqrt_nonneg n) he) (by rw [Real.sq_sqrt hn]; simp [n])
      (by rw [mul_pow,Real.sq_sqrt hn]; exact hf)
    simp only [one_mul,← mul_assoc,← sq,Real.sq_sqrt hn] at hu
    refine (sum_le_sum (s := univ) (fun i _ => hm i i)).trans ?_
    simp only [← add_mul,← mul_sum]
    exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hu) (add_nonneg hh hk)).trans_eq
      (by unfold n; ring)

variable [AddCommGroup G] [DecidableEq G]

def orig (X Z A : Finset G) (w : G) : Matrix ↥A ↥A ℝ :=
  Matrix.of fun a b => conv X Z A (w+a.val-b.val)

theorem h_cs {X Z : Finset G} (hc : C X = C Z) (D : Finset G) (x : G) (f : G → ℝ)
    {e : ℝ} (he : 0 ≤ e) (hf : ∑ d ∈ D, (f d)^2 ≤ e^2) :
    |∑ d ∈ D, H X (x-d)*f d| ≤ hNorm X * e := cs_bound D _ _ (h_nonneg X) he
      (mass_map D (H X) (fun d => x-d) (fun _ _ h => sub_right_injective h)
        (fun I => (kernel_mass hc I).1)) hf

theorem k_cs {X Z : Finset G} (hc : C X = C Z) (D : Finset G) (x : G) (f : G → ℝ)
    {e : ℝ} (he : 0 ≤ e) (hf : ∑ d ∈ D, (f d)^2 ≤ e^2) :
    |∑ d ∈ D, K X Z (x+d)*f d| ≤ kNorm X Z * e := cs_bound D _ _ (k_nonneg X Z) he
      (mass_map D (K X Z) (fun d => x+d) (add_right_injective x)
        (fun I => (kernel_mass hc I).2)) hf

theorem subst_abs {X Z : Finset G} (hc : C X = C Z) (hn : X.Nonempty) (A D : Finset G) (w : G)
    (a b : ↥A) : |substMatrix X Z A D w a b| ≤ K1 X Z D := by
  have he := add_nonneg (Real.sqrt_nonneg ((W X Z).card:ℝ))
    (mul_nonneg (Real.sqrt_nonneg (D.card:ℝ)) (eta_nonneg X Z))
  rw [K1,sigma,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (h_cs hc D _ _ he (input_sq hc hn D b.val))
    (k_cs hc D _ _ he (input_sq hc hn D a.val)))

theorem subst_diff {X Z A B : Finset G} (hc : C X = C Z) (hn : X.Nonempty)
    (hw : W X Z = A ∪ B) (hd : Disjoint A B) (w : G) (a b : ↥A) :
    let D := sums A A
    |(substMatrix X Z A D w - orig X Z A w) a b| ≤
      hNorm X * radius X Z B D b.val + kNorm X Z * radius X Z B D a.val := by
  dsimp only
  rw [Matrix.sub_apply,orig,Matrix.of_apply,exact_subst X Z A w a b,substMatrix,Matrix.of_apply,
    add_sub_add_comm,← sum_sub_distrib,← sum_sub_distrib]
  simp only [← mul_sub]
  exact (abs_add_le _ _).trans (add_le_add
    (h_cs hc _ _ _ (radius_nonneg _ _ _ _ _) (error_sq hc hn hw hd _ b.val))
    (k_cs hc _ _ _ (radius_nonneg _ _ _ _ _) (error_sq hc hn hw hd _ a.val)))

theorem subst_error {X Z A B : Finset G} (hc : C X = C Z) (hn : X.Nonempty) (ha : A.Nonempty)
    (hw : W X Z = A ∪ B) (hd : Disjoint A B) (w : G) :
    let D := sums A A
    let M := substMatrix X Z A D w - orig X Z A w
    frobSq M ≤ (A.card*q0 X Z A B D)^2 ∧ ∑ i, |M i i| ≤ A.card*q0 X Z A B D := by
  let D := sums A A
  have hh : (∑ i : ↥A, (radius X Z B D i.val)^2) ≤ Fintype.card ↥A * (rms X Z A B D)^2 := by
    rw [Fintype.card_coe,sums_on A (fun i => (radius X Z B D i)^2)]
    exact radius_sq _ _ _ _ ha
  have h := rowcol_bound (substMatrix X Z A D w - orig X Z A w) (fun i => radius X Z B D i.val)
    (h_nonneg X) (k_nonneg X Z) (rms_nonneg _ _ _ _ _) hh (subst_diff hc hn hw hd w)
  rw [Fintype.card_coe] at h
  exact h

end PhaseRecovery.Cut
#print axioms PhaseRecovery.Cut.rowcol_bound
#print axioms PhaseRecovery.Cut.subst_abs
#print axioms PhaseRecovery.Cut.subst_error
