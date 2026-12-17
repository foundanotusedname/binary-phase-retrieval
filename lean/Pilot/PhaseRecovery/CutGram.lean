import Pilot.PhaseRecovery.CutFactor

open Finset Matrix
noncomputable section
namespace PhaseRecovery.Cut
open Expansion
variable {ι κ G : Type*} [Fintype ι] [Fintype κ]

theorem gram_op (M : Matrix ι κ ℝ) (y : κ → ℝ) :
    (∑ i, (∑ j, M i j * y j)^2) ≤ Real.sqrt (frobSq (M*Mᵀ)) * ∑ j, y j ^ 2 := by
  classical
  obtain ⟨O,v,ho,hu,hv,he,_,_⟩ := gram_basis Mᵀ
  have ht : frobSq (M*Mᵀ) = frobSq (Mᵀ*M) := by
    rw [frob_trace,frob_trace,transpose_mul,transpose_transpose,transpose_mul,
      transpose_transpose,Matrix.mul_assoc,← Matrix.mul_assoc Mᵀ M,Matrix.trace_mul_comm,
      Matrix.mul_assoc Mᵀ M]
    simp only [Matrix.mul_assoc]
  have hv2 : frobSq (Mᵀ*M) = ∑ i, v i ^ 2 := by
    rw [transpose_transpose] at he
    rw [frob_trace,Matrix.transpose_mul,Matrix.transpose_transpose,he,
      Matrix.mul_assoc,← Matrix.mul_assoc Oᵀ,← Matrix.mul_assoc Oᵀ,ho,Matrix.one_mul,
      ← Matrix.mul_assoc,Matrix.mul_assoc O,Matrix.diagonal_mul_diagonal,Matrix.trace_mul_cycle,
      ho,Matrix.one_mul,Matrix.trace_diagonal]
    simp only [sq]
  have hm (i : κ) : v i ≤ Real.sqrt (frobSq (M*Mᵀ)) := by
    rw [ht,hv2,← Real.sqrt_sq (hv i)]
    exact Real.sqrt_le_sqrt (single_le_sum (f := fun j => v j^2) (fun _ _ => sq_nonneg _) (mem_univ i))
  simpa only [Matrix.transpose_apply,mul_comm] using diagonal_bound Mᵀ O v hu he _ hm y

theorem cs_bound (I : Finset G) (f g : G → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : ∑ i ∈ I, (f i)^2 ≤ a^2) (hg : ∑ i ∈ I, (g i)^2 ≤ b^2) :
    |∑ i ∈ I, f i*g i| ≤ a*b := by
  rw [← Real.sqrt_sq_eq_abs,← Real.sqrt_sq (mul_nonneg ha hb),mul_pow]
  exact Real.sqrt_le_sqrt ((sum_mul_sq_le_sq_mul_sq I f g).trans
    (mul_le_mul hf hg (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)))

theorem sum_sq_add (I : Finset G) (f g : G → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : ∑ i ∈ I, (f i)^2 ≤ a^2) (hg : ∑ i ∈ I, (g i)^2 ≤ b^2) :
    (∑ i ∈ I, (f i+g i)^2) ≤ (a+b)^2 := by
  have hh := (le_abs_self _).trans (cs_bound I f g ha hb hf hg)
  simp only [add_sq,sum_add_distrib,mul_assoc,← mul_sum]
  linarith

variable [AddCommGroup G] [DecidableEq G]

def J (A B : Finset G) : ℝ := ∑ d ∈ supp A, (C A d : ℝ)*C B d

theorem J_nonneg (A B : Finset G) : 0 ≤ J A B := sum_nonneg fun _ _ => by positivity

theorem J_sum (A B : Finset G) : J A B = ∑ s ∈ sums A B, (R A B s:ℝ)^2 := by
  unfold J
  exact_mod_cast (mixed_identity A B).symm

theorem J_rows (A B : Finset G) : (∑ a ∈ A, ∑ b ∈ A, (C B (b-a):ℝ)^2) ≤ B.card*J A B := by
  have h : (∑ a ∈ A, ∑ b ∈ A, (C B (b-a))^2) ≤ B.card*(∑ d ∈ supp A, C A d*C B d) := by
    rw [by_diff A (fun d => (C B d)^2),mul_sum]
    refine sum_le_sum fun d _ => ?_
    have hle : C B d ≤ B.card := card_filter_le _ _
    rw [sq,← mul_assoc,mul_comm B.card]
    exact Nat.mul_le_mul_left _ hle
  unfold J
  exact_mod_cast h

def rowSign (X Z B : Finset G) (x : G) : ℝ := if x ∈ B then Clip.u X Z x else 0

theorem sign_gram {X Z B : Finset G} (hb : B ⊆ W X Z) (I : Finset G) (x z : G) :
    |∑ y ∈ I, rowSign X Z B (x-y)*rowSign X Z B (z-y)| ≤ (C B (z-x):ℝ) := by
  let S := I.filter fun y => x-y ∈ B ∧ z-y ∈ B
  have h : S.card ≤ C B (z-x) := by
    refine card_le_card_of_injOn (fun y => x-y) ?_ ?_
    · intro y hy
      obtain ⟨_,h1,h2⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨h1,by rw [show x-y+(z-x)=z-y by abel]; exact h2⟩
    · exact (show Function.Injective (fun y => x-y) from fun _ _ e => sub_right_injective e).injOn
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ = ∑ _y ∈ S, (1:ℝ) := by
      unfold S
      rw [sum_filter]
      apply sum_congr rfl
      intro i
      intro hi
      by_cases hx : x-i ∈ B <;> by_cases hz : z-i ∈ B
      · simp [rowSign,hx,hz,abs_mul,abs_u (hb hx),abs_u (hb hz)]
      all_goals simp [rowSign,hx,hz]
    _ = S.card := by simp
    _ ≤ _ := by exact_mod_cast h

def rowMatrix (X Z A B I : Finset G) (s : G → G) : Matrix ↥A ↥I ℝ :=
  Matrix.of fun a y => rowSign X Z B (s a.val-y.val)

theorem row_gram {X Z B : Finset G} (hb : B ⊆ W X Z) (A I : Finset G) (s : G → G)
    (hs : ∀ a b, C B (s b-s a) = C B (b-a)) :
    let M := rowMatrix X Z A B I s
    frobSq (M*Mᵀ) ≤ (W X Z).card * J A B := by
  dsimp only
  refine le_trans ?_ ((J_rows A B).trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast card_le_card hb) (J_nonneg A B)))
  rw [← sums_on A (fun a => ∑ b ∈ A, (C B (b-a):ℝ)^2)]
  refine sum_le_sum fun a _ => ?_
  rw [← sums_on A (fun b => (C B (b-a.val):ℝ)^2)]
  refine sum_le_sum fun b _ => ?_
  have h := sign_gram hb I (s a.val) (s b.val)
  rw [hs,← sums_on I (fun y => rowSign X Z B (s a.val-y)*rowSign X Z B (s b.val-y))] at h
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) h 2

def root4 (x : ℝ) := Real.sqrt (Real.sqrt x)

theorem root4_nonneg (x : ℝ) : 0 ≤ root4 x := Real.sqrt_nonneg _

theorem row_conv {X Z B : Finset G} (hb : B ⊆ W X Z) (A : Finset G) (s : G → G)
    (hs : ∀ a b, C B (s b-s a) = C B (b-a)) (F : G → ℝ) {t : ℝ}
    (hf : ∀ I : Finset G, (∑ y ∈ I, (F y)^2) ≤ t^2) :
    (∑ a ∈ A, (∑ i ∈ B, F (s a-i)*Clip.u X Z i)^2) ≤
      (t*root4 ((W X Z).card*J A B))^2 := by
  let I := (A ×ˢ B).image fun p => s p.1-p.2
  let M := rowMatrix X Z A B I s
  have eq (a : ↥A) : (∑ j : ↥I, M a j*F j.val) = ∑ i ∈ B, F (s a.val-i)*Clip.u X Z i := by
    change (∑ j : ↥I, rowSign X Z B (s a.val-j.val)*F j.val) = _
    have hi : B.image (fun i => s a.val-i) ⊆ I := image_subset_iff.mpr (fun i h =>
      mem_image.mpr ⟨(a.val,i),mem_product.mpr ⟨a.property,h⟩,rfl⟩)
    rw [sums_on I (fun j => rowSign X Z B (s a.val-j)*F j),← sum_subset hi (by
      intro y _ hy
      have hn : s a.val-y ∉ B := fun h => hy (mem_image.mpr ⟨_,h,sub_sub_cancel _ _⟩)
      simp [rowSign,hn]),sum_image (show Function.Injective (fun i => s a.val-i) from
        fun _ _ e => sub_right_injective e).injOn]
    exact sum_congr rfl fun i hi => by simp [rowSign,hi,mul_comm]
  have h := gram_op M (fun j => F j.val)
  simp only [eq] at h
  rw [sums_on A (fun a => (∑ i ∈ B, F (s a-i)*Clip.u X Z i)^2),
    sums_on I (fun j => (F j)^2)] at h
  rw [mul_pow,root4,Real.sq_sqrt (Real.sqrt_nonneg _),mul_comm (t^2)]
  exact h.trans (mul_le_mul (Real.sqrt_le_sqrt (row_gram hb A I s hs)) (hf I)
    (sum_nonneg fun _ _ => sq_nonneg _) (Real.sqrt_nonneg _))

theorem coeff_reflect (B : Finset G) (x : G) : C B (-x) = C B x :=
  (Switch.mixed_neg B B x).symm

theorem local_part {X Z B : Finset G} (hc : C X = C Z) (hb : B ⊆ W X Z)
    (A : Finset G) (s : G → G) (hs : ∀ a b, C B (s b-s a) = C B (b-a)) :
    (∑ a ∈ A, (conv X Z B (s a))^2) ≤ (sigma X Z * root4 ((W X Z).card*J A B))^2 := by
  have h := row_conv hb A s hs (H X) (fun I => (kernel_mass hc I).1)
  have g := row_conv hb A (fun a => -s a) (fun a b => by
    rw [show -s b - -s a = -(s b - s a) by abel,coeff_reflect,hs]) (fun y => K X Z (-y))
    (fun I => mass_map I (K X Z) (fun y => -y) neg_injective (fun J => (kernel_mass hc J).2))
  have ht : 0 ≤ hNorm X := by unfold hNorm; positivity
  have hk : 0 ≤ kNorm X Z := by unfold kNorm; positivity
  have ht' := sum_sq_add A _ _ (mul_nonneg ht (root4_nonneg _)) (mul_nonneg hk (root4_nonneg _)) h g
  rw [sigma,add_mul]
  simpa only [conv,add_mul,sum_add_distrib,neg_sub,sub_neg_eq_add,add_comm] using ht'

end PhaseRecovery.Cut
#print axioms PhaseRecovery.Cut.gram_op
#print axioms PhaseRecovery.Cut.row_gram
#print axioms PhaseRecovery.Cut.local_part
