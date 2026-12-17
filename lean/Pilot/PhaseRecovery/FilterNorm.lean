import Pilot.PhaseRecovery.CollisionMass

open Finset
noncomputable section
namespace PhaseRecovery.Laurent

def rev (P : Poly) : Poly := ∑ i ∈ P.support, mono (-i) (P i)
def wt (P : Poly) := mass (fun x => |(x:ℝ)|) P
def en (P : Poly) := mass (fun x => (x:ℝ)^2) P
def corr (P Q : Poly) : ℝ := ((P * rev Q) 0 : ℝ)

theorem en_nonneg (P : Poly) : 0 ≤ en P := mass_nonneg (fun _ => sq_nonneg _) _
theorem wt_nonneg (P : Poly) : 0 ≤ wt P := mass_nonneg (fun _ => abs_nonneg _) _

theorem wt_mul (P Q : Poly) : wt (P*Q) ≤ wt P * wt Q :=
  mass_mul (by simp) (fun x => abs_nonneg _) (fun x y => by rw [Int.cast_add]; exact abs_add_le _ _)
    (fun x y => by rw [Int.cast_mul,abs_mul]) _ _

theorem rev_apply (P : Poly) (j : ℤ) : rev P j = P (-j) := by
  rw [rev,poly_sum_apply]
  simp only [mono_apply,neg_eq_iff_eq_neg,sum_ite_eq']
  split
  · rfl
  next h => exact (not_ne_iff.mp (mt Finsupp.mem_support_iff.mpr h)).symm

theorem rev_mul (P Q : Poly) : rev (P*Q) = rev P * rev Q := by
  ext j
  rw [rev_apply]
  conv_lhs => rw [← mono_sum P,sum_mul,poly_sum_apply]
  rw [show rev P = ∑ i ∈ P.support, mono (-i) (P i) from rfl,sum_mul,poly_sum_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [mono,mono,AddMonoidAlgebra.single_mul_apply,AddMonoidAlgebra.single_mul_apply,rev_apply]
  congr 2; ring

theorem rev_rev (P : Poly) : rev (rev P) = P := by ext i; simp only [rev_apply,neg_neg]

theorem rev_one : rev 1 = 1 := by
  ext i
  rw [rev_apply]
  change mono 0 1 (-i) = mono 0 1 i
  simp [mono_apply,eq_comm]

theorem rev_pow (P : Poly) (n : ℕ) : rev (P^n) = (rev P)^n := by
  induction n with
  | zero => simp [rev_one]
  | succ n ih => rw [pow_succ,rev_mul,ih,pow_succ]

theorem conv (P Q : Poly) (j : ℤ) : (P*Q) j = ∑ i ∈ P.support, P i * Q (j-i) := by
  conv_lhs => rw [← mono_sum P,sum_mul,poly_sum_apply]
  simp only [mono,AddMonoidAlgebra.single_mul_apply,sub_eq_add_neg,add_comm]

theorem conv_real (P Q : Poly) (j : ℤ) : ((P*Q) j : ℝ) = ∑ i ∈ P.support, (P i:ℝ) * (Q (j-i):ℝ) := by
  rw [conv,Int.cast_sum]; simp only [Int.cast_mul]

theorem corr_on (P Q : Poly) (S : Finset ℤ) (h : P.support ⊆ S) :
    corr P Q = ∑ i ∈ S, (P i:ℝ) * Q i := by
  rw [corr,conv_real]
  simp only [rev_apply,zero_sub,neg_neg]
  refine sum_subset h fun i _ hi => ?_
  rw [not_ne_iff.mp (mt Finsupp.mem_support_iff.mpr hi),Int.cast_zero,zero_mul]

theorem en_eq (P : Poly) : en P = corr P P := by
  rw [corr_on _ _ P.support (Subset.refl _),en,mass]; simp only [sq]

theorem corr_cs (P Q : Poly) : corr P Q ^ 2 ≤ en P * en Q := by
  let S := P.support ∪ Q.support
  have h : P.support ⊆ S := subset_union_left
  have k : Q.support ⊆ S := subset_union_right
  rw [corr_on P Q S h,en,en,mass_on (by simp) h,mass_on (by simp) k]
  exact sum_mul_sq_le_sq_mul_sq S (fun i => (P i:ℝ)) (fun i => (Q i:ℝ))

theorem en_one : en 1 = 1 := by rw [en,mass_one (by simp)]; norm_num

theorem en_mul_rev (P Q : Poly) : en (P * rev Q) = en (P * Q) := by
  rw [en_eq,en_eq,corr,corr,rev_mul,rev_mul,rev_rev]
  congr 2; ring

theorem moment_step (G X : Poly) : en (G*X)^2 ≤ en (G*X^2)*en G := by
  have h := corr_cs (G*X*rev X) G
  rw [en_mul_rev, mul_assoc G X X,← sq] at h
  have e : corr (G*X*rev X) G = en (G*X) := by
    rw [en_eq,corr,corr,rev_mul]; congr 2; ring
  rw [e] at h
  exact h

theorem weighted_jensen (G X : Poly) : en (G*X)^3 ≤ en (G*X^3) * en G ^ 2 := by
  have h := moment_step G X
  have k := moment_step (G*X) X
  rw [mul_assoc G X X,← sq,mul_assoc G X (X^2),← pow_succ'] at k
  rcases (en_nonneg (G*X)).eq_or_lt with hz|hp
  · rw [← hz,zero_pow (by decide : 3 ≠ 0)]
    exact mul_nonneg (en_nonneg _) (sq_nonneg _)
  apply le_of_mul_le_mul_right _ hp
  calc
    _ = (en (G*X)^2)^2 := by ring
    _ ≤ (en (G*X^2)*en G)^2 := pow_le_pow_left₀ (sq_nonneg _) h _
    _ = en (G*X^2)^2 * en G ^ 2 := mul_pow _ _ _
    _ ≤ (en (G*X^3)*en (G*X))*en G ^ 2 := mul_le_mul_of_nonneg_right k (sq_nonneg _)
    _ = _ := by ring

theorem unweighted_jensen (X : Poly) : en X ^ 3 ≤ en (X^3) := by
  simpa only [one_mul,en_one,one_pow,mul_one] using weighted_jensen 1 X

theorem rev_mono (i x : ℤ) : rev (mono i x) = mono (-i) x := by
  ext j; simp only [rev_apply,mono_apply,neg_eq_iff_eq_neg]

theorem en_shift (P : Poly) (i : ℤ) : en (mono i 1 * P) = en P := by
  rw [en_eq,en_eq,corr,corr,rev_mul,rev_mono]
  rw [show mono i 1 * P * (mono (-i) 1 * rev P) = (mono i 1 * mono (-i) 1)*(P * rev P) by ring,
    mono_mul,add_neg_cancel,one_mul,show mono 0 1 = 1 from rfl,one_mul]

theorem auto_bound (P : Poly) (i : ℤ) : |((P*rev P) i : ℝ)| ≤ en P := by
  have h := corr_cs (mono (-i) 1 * P) P
  rw [en_shift,corr,mul_assoc,mono,AddMonoidAlgebra.single_mul_apply,neg_neg,add_zero,one_mul] at h
  nlinarith only [h,en_nonneg P,sq_abs ((P*rev P) i:ℝ),abs_nonneg ((P*rev P) i:ℝ)]

theorem wt_rev (P : Poly) : wt (rev P) = wt P := by
  have h : (rev P).support = P.support.image (fun x => -x) := by
    ext i
    rw [Finsupp.mem_support_iff,rev_apply,mem_image]
    exact ⟨fun hi => ⟨-i,Finsupp.mem_support_iff.mpr hi,neg_neg i⟩,by
      rintro ⟨j,hj,rfl⟩; rw [neg_neg]; exact Finsupp.mem_support_iff.mp hj⟩
  rw [wt,wt,mass,mass,h,sum_image (fun i _ j _ hij => neg_injective hij)]
  simp only [rev_apply,neg_neg]

theorem young (G P : Poly) : en (G*P) ≤ wt G ^ 2 * en P := by
  have h := wt_mul G (rev G)
  rw [wt_rev,← sq] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (en_nonneg P))
  rw [en_eq (G*P),corr,rev_mul,show G*P*(rev G*rev P) = G*rev G*(P*rev P) by ring,
    conv_real,wt,mass,sum_mul]
  refine sum_le_sum fun i _ => ?_
  exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (auto_bound _ _) (abs_nonneg _))

end PhaseRecovery.Laurent
#print axioms PhaseRecovery.Laurent.weighted_jensen
#print axioms PhaseRecovery.Laurent.young
