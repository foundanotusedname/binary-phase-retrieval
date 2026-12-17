import Pilot.PhaseRecovery.Compression

open Finset
namespace PhaseRecovery.Expansion
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def sums (A B : Finset G) := (A ×ˢ B).image fun p => p.1+p.2

theorem by_diff (A : Finset G) (f : G → ℕ) :
    (∑ x ∈ A, ∑ y ∈ A, f (y-x)) = ∑ d ∈ supp A, C A d*f d := by
  let g := fun p : G × G => p.2-p.1
  have hd : ∀ p ∈ A ×ˢ A, g p ∈ supp A := fun p hp => mem_image_of_mem _ hp
  rw [← sum_product',← sum_fiberwise_of_maps_to hd]
  refine sum_congr rfl fun d _ => ?_
  have h : C A d = ((A ×ˢ A).filter fun p => g p=d).card := (mixed_edges A A d).symm
  rw [h]
  exact sum_const_nat fun p hp => congrArg f (mem_filter.mp hp).2

theorem by_sum (A B : Finset G) (f : G → ℕ) :
    (∑ x ∈ A, ∑ y ∈ B, f (x+y)) = ∑ s ∈ sums A B, R A B s*f s := by
  let g := fun p : G × G => p.1+p.2
  have hd : ∀ p ∈ A ×ˢ B, g p ∈ sums A B := fun p hp => mem_image_of_mem _ hp
  rw [← sum_product',← sum_fiberwise_of_maps_to hd]
  refine sum_congr rfl fun s _ => ?_
  rw [← R_as_filter]
  exact sum_const_nat fun p hp => congrArg f (mem_filter.mp hp).2

theorem mixed_identity (A B : Finset G) :
    (∑ s ∈ sums A B, (R A B s)^2) = ∑ d ∈ supp A, C A d * C B d := by
  simp only [sq,← by_sum,← by_diff,mixed_sum_row]

omit [AddCommGroup G] in
theorem act_W (X Z : Finset G) (f : G → ℝ) :
    Clip.act X Z f = ∑ x ∈ W X Z, f x * Clip.u X Z x := by
  have hd : Disjoint (X \ Z) (Z \ X) := disjoint_left.mpr fun _ h h' =>
    (mem_sdiff.mp h).2 (mem_sdiff.mp h').1
  rw [Clip.act_cancel,W,sum_union hd,sub_eq_add_neg,← sum_neg_distrib]
  congr 1
  · exact sum_congr rfl fun x hx => by simp [Clip.u,(mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2]
  · exact sum_congr rfl fun x hx => by simp [Clip.u,(mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2]

omit [AddCommGroup G] in
theorem abs_u {X Z : Finset G} {x : G} (hx : x ∈ W X Z) : |Clip.u X Z x| = 1 := by
  rcases mem_union.mp hx with h|h <;> simp [Clip.u,(mem_sdiff.mp h).1,(mem_sdiff.mp h).2]

omit [AddCommGroup G] in
theorem outside_u {X Z : Finset G} {x : G} (hx : x ∉ W X Z) : Clip.u X Z x = 0 := by
  simp only [W,mem_union,mem_sdiff] at hx
  unfold Clip.u
  split <;> split <;> first | rfl | norm_num
  all_goals tauto

theorem local_mass {X Z : Finset G} (hc : C X = C Z) {j : G} (hj : j ∈ W X Z) :
    X.card ≤ 3*(W X Z).card + ∑ i ∈ W X Z, (Clip.h X 1 (j-i) + Clip.g X Z 1 (j+i)) := by
  have hzero := Clip.coeff_identity X Z hc j
  rw [act_W] at hzero
  have hsum : ∑ i ∈ W X Z, ((Clip.h X 1 (j-i):ℝ) + Clip.g X Z 1 (j+i) + Clip.rest X Z 1 j i) *
      Clip.u X Z i = -(X.card*Clip.u X Z j) := by
    simp only [Clip.split_one X Z 1 j] at hzero
    simp only [add_mul,sum_add_distrib,ite_mul,zero_mul,sum_ite_eq',if_pos hj] at hzero ⊢
    linarith only [hzero]
  have hh := abs_sum_le_sum_abs (fun i => ((Clip.h X 1 (j-i):ℝ)+Clip.g X Z 1 (j+i)+Clip.rest X Z 1 j i) *
    Clip.u X Z i) (W X Z)
  rw [hsum,abs_neg,abs_mul,abs_u hj,mul_one,abs_of_nonneg (Nat.cast_nonneg _)] at hh
  have hm : (X.card:ℝ) ≤ ∑ i ∈ W X Z, ((3:ℝ)+((Clip.h X 1 (j-i):ℝ)+Clip.g X Z 1 (j+i))) := by
    refine hh.trans (sum_le_sum fun i hi => ?_)
    rw [abs_mul,abs_u hi,mul_one,abs_of_nonneg (by positivity)]
    have hb : Clip.rest X Z 1 j i ≤ 3 := by unfold Clip.rest; split <;> omega
    have hb' : (Clip.rest X Z 1 j i:ℝ) ≤ 3 := by exact_mod_cast hb
    linarith
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_comm] at hm
  exact_mod_cast hm

theorem energy_16D (X Z : Finset G) (hc : C X = C Z) :
    (X.card - 3*(W X Z).card)^2 * (W X Z).card^2 ≤ cost X Z * ∑ d ∈ supp (W X Z), C (W X Z) d ^2 := by
  let A := W X Z
  let m := A.card
  let h := Clip.h X 1
  let g := Clip.g X Z 1
  let a := ∑ d ∈ supp A, C A d*h d
  let b := ∑ s ∈ sums A A, R A A s*g s
  let e := ∑ d ∈ supp A, C A d^2
  have hab : (X.card - 3*m)*m ≤ a+b := by
    have hs := sum_le_sum (s := A) (fun j hj => local_mass hc hj)
    simp only [sum_add_distrib,sum_const,Nat.nsmul_eq_mul] at hs
    have hd : (∑ j ∈ A, ∑ i ∈ A, h (j-i)) = a := sum_comm.trans (by_diff A h)
    have hr : (∑ j ∈ A, ∑ i ∈ A, g (j+i)) = b := by_sum A A g
    change m*X.card ≤ m*(3*m) + ((∑ j ∈ A, ∑ i ∈ A, h (j-i)) + ∑ j ∈ A, ∑ i ∈ A, g (j+i)) at hs
    rw [hd,hr] at hs
    rw [Nat.sub_mul,mul_comm X.card,mul_comm (3*m)]
    omega
  have ha : a^2 ≤ e * E X := (sum_mul_sq_le_sq_mul_sq (supp A) (C A) h).trans
    (Nat.mul_le_mul_left _ (clip_square_bounds X Z (supp A) hc).1)
  have hb : b^2 ≤ e * (E X+X.card*m) := by
    have hh := sum_mul_sq_le_sq_mul_sq (sums A A) (R A A) g
    rw [mixed_identity] at hh
    have hg : (∑ s ∈ sums A A, g s^2) ≤ E X + X.card*m := by
      unfold m A
      rw [size_W hc]
      exact (clip_square_bounds X Z _ hc).2
    simp only [← sq] at hh
    exact hh.trans (Nat.mul_le_mul_left _ hg)
  change (X.card-3*m)^2*m^2 ≤ (4*E X + 2*X.card*m)*e
  rw [← mul_pow]
  refine (Nat.pow_le_pow_left hab 2).trans ?_
  nlinarith only [ha,hb,sq_nonneg ((a:ℤ)-b)]

end PhaseRecovery.Expansion
#print axioms PhaseRecovery.Expansion.energy_16D
#print axioms PhaseRecovery.Expansion.mixed_identity

