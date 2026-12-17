import Pilot.PhaseRecovery.Clip
import Pilot.PhaseRecovery.Frobenius

open Finset Matrix Module
namespace PhaseRecovery.Expansion
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def W (X Z : Finset G) := (X \ Z) ∪ (Z \ X)

theorem size_W {X Z : Finset G} (hc : C X = C Z) : (W X Z).card = 2*(X \ Z).card := by
  have hd : Disjoint (X \ Z) (Z \ X) := disjoint_left.mpr fun _ h h' =>
    (mem_sdiff.mp h).2 (mem_sdiff.mp h').1
  rw [W,card_union_of_disjoint hd,card_sdiff_comm (same_size hc).symm,two_mul]

def cost (X Z : Finset G) := 4*E X + 2*X.card*(W X Z).card

def entry (X Z : Finset G) (x y : G) := C X (x-y) + R X Z (x+y)

noncomputable def Q (X Z I : Finset G) : Matrix ↥I ↥I ℝ :=
  Matrix.of fun x y => (entry X Z x.val y.val:ℝ)

theorem diag (X Z I : Finset G) (x : ↥I) : (X.card:ℝ) ≤ Q X Z I x x := by
  have hz : C X 0 = X.card := by
    unfold C
    rw [filter_true_of_mem (fun _ h => by simpa using h)]
  simp [Q,entry,hz]

theorem square_entry (X Z : Finset G) (x y : G) (h : y ≠ x) :
    (entry X Z x y)^2 ≤ 18 + 4*(Clip.h X 1 (x-y))^2 + 4*(Clip.g X Z 1 (x+y))^2 := by
  have hd : x-y ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  have h₁ : C X (x-y) ≤ Clip.h X 1 (x-y)+1 := by rw [Clip.h,if_neg hd]; omega
  have h₂ : R X Z (x+y) ≤ Clip.g X Z 1 (x+y)+2 := by unfold Clip.g; omega
  let a := Clip.h X 1 (x-y)
  let b := Clip.g X Z 1 (x+y)
  have h₃ : entry X Z x y ≤ a+b+3 := by unfold entry a b; omega
  refine (Nat.pow_le_pow_left h₃ 2).trans ?_
  change (a+b+3)^2 ≤ 18 + 4*a^2+4*b^2
  nlinarith only [sq_nonneg ((a:ℤ)+b-3),sq_nonneg ((a:ℤ)-b)]

theorem row_bound (X Z I : Finset G) (hc : C X = C Z) (x : G) :
    ∑ y ∈ I.erase x, (entry X Z x y)^2 ≤ 18*I.card + 2*cost X Z := by
  let A := I.erase x
  have h₁ : ∑ y ∈ A, (Clip.h X 1 (x-y))^2 ≤ E X := by
    have h := (clip_square_bounds X Z (A.image (fun y => x-y)) hc).1
    rw [sum_image (show Function.Injective (fun y : G => x-y) from fun _ _ e => sub_right_injective e).injOn] at h
    exact h
  have h₂ : ∑ y ∈ A, (Clip.g X Z 1 (x+y))^2 ≤ E X + X.card*(W X Z).card := by
    have h := (clip_square_bounds X Z (A.image (fun y => x+y)) hc).2
    rw [sum_image (add_right_injective x).injOn] at h
    rw [size_W hc]
    simpa only [Clip.g,mul_one] using h
  refine (sum_le_sum (s := A) (fun y hy => square_entry X Z x y (mem_erase.mp hy).1)).trans ?_
  rw [sum_add_distrib,sum_add_distrib,sum_const,Nat.nsmul_eq_mul,← mul_sum,← mul_sum]
  have hcard : A.card ≤ I.card := card_le_card (erase_subset _ _)
  unfold cost
  nlinarith only [h₁,h₂,hcard]

theorem norm_bound (X Z I : Finset G) (hc : C X = C Z) :
    (∑ i, ∑ j ∈ univ.erase i, (Q X Z I i j)^2) ≤ ((18*I.card^2 + 2*cost X Z*I.card : ℕ):ℝ) := by
  have hh (i : ↥I) : ∑ j ∈ univ.erase i, (Q X Z I i j)^2 ≤ ((18*I.card + 2*cost X Z : ℕ):ℝ) := by
    let f := fun y => (entry X Z i.val y : ℝ)^2
    change (∑ j ∈ univ.erase i, f j.val) ≤ _
    have he : (∑ j ∈ univ.erase i, f j.val) = ∑ y ∈ I.erase i.val, f y := by
      rw [sum_erase_eq_sub (mem_univ _),sum_erase_eq_sub i.property, sum_subtype I (fun y => Iff.rfl) f]
    rw [he]
    unfold f
    exact_mod_cast row_bound X Z I hc i.val
  refine (sum_le_sum (fun i _ => hh i)).trans ?_
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_coe]
  push_cast
  exact le_of_eq (by ring)

theorem kernel_bound (X Z I : Finset G) (hc : C X = C Z) :
    X.card^2 * finrank ℝ (LinearMap.ker (Q X Z I).toEuclideanLin) ≤ 18*I.card^2 + 2*cost X Z*I.card := by
  have h := (LinearPool.frobenius (Q X Z I) X.card (Nat.cast_nonneg _) (diag X Z I)).trans (norm_bound X Z I hc)
  rw [mul_comm]
  exact_mod_cast h

end PhaseRecovery.Expansion
#print axioms PhaseRecovery.Expansion.kernel_bound
