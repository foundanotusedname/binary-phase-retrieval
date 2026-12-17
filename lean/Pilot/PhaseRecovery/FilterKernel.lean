import Pilot.PhaseRecovery.SupportEnergy
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.Group.UniqueProds.Basic

open Finset Matrix Module
namespace PhaseRecovery.Expansion
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
noncomputable section

def U (X Z : Finset G) : AddMonoidAlgebra ℝ G :=
  Finsupp.onFinset (W X Z) (Clip.u X Z) (fun _ h => Classical.byContradiction fun hx => h (outside_u hx))

theorem U_apply (X Z : Finset G) (x : G) : U X Z x = Clip.u X Z x := Finsupp.onFinset_apply

theorem U_support (X Z : Finset G) : (U X Z).support = W X Z := by
  ext x
  rw [Finsupp.mem_support_iff,U_apply]
  exact ⟨fun h => Classical.byContradiction fun hx => h (outside_u hx),fun h he => by
    have hh := abs_u h
    rw [he,abs_zero] at hh
    exact zero_ne_one hh⟩

theorem U_ne {X Z : Finset G} (hne : X ≠ Z) : U X Z ≠ 0 := by
  intro he
  have h : W X Z = ∅ := by rw [← U_support,he]; rfl
  apply hne
  ext x
  have hx : x ∉ W X Z := by simp [h]
  simp only [W,mem_union,mem_sdiff] at hx
  tauto

def kernelSum (A : AddMonoidAlgebra ℝ G) (f : G → ℝ) := ∑ x ∈ A.support, f x * A x

theorem multiply_sum (A B : AddMonoidAlgebra ℝ G) (f : G → ℝ) :
    kernelSum (A*B) f = ∑ b ∈ B.support, (∑ a ∈ A.support, f (a+b) * A a) * B b := by
  let S := sums A.support B.support
  have hs : (A*B).support ⊆ S := by
    intro x hx
    by_contra hn
    apply (Finsupp.mem_support_iff.mp hx)
    rw [AddMonoidAlgebra.mul_apply]
    unfold Finsupp.sum
    refine sum_eq_zero fun a ha => sum_eq_zero fun b hb => if_neg ?_
    exact fun e => hn (mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,e⟩)
  unfold kernelSum
  rw [sum_subset hs (fun x _ hx => by rw [not_iff_not.mpr Finsupp.mem_support_iff,not_not] at hx; rw [hx,mul_zero])]
  simp only [AddMonoidAlgebra.mul_apply,Finsupp.sum,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  simp_rw [sum_mul]
  rw [sum_comm (s := B.support)]
  refine sum_congr rfl fun a ha => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b hb => ?_
  have hm : a+b ∈ S := mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,rfl⟩
  rw [sum_ite_eq,if_pos hm,mul_assoc]

omit [DecidableEq G] in
theorem symmetric_sum (B : AddMonoidAlgebra ℝ G) (hb : ∀ i, B (-i) = B i) (f : G → ℝ) :
    (∑ b ∈ B.support, f b * B b) = ∑ b ∈ B.support, f (-b) * B b := by
  have hs (a : G) (ha : a ∈ B.support) : -a ∈ B.support := by
    rw [Finsupp.mem_support_iff,hb]
    exact Finsupp.mem_support_iff.mp ha
  exact sum_nbij' Neg.neg Neg.neg hs hs (fun a _ => neg_neg a) (fun a _ => neg_neg a)
    fun a _ => by simp only [neg_neg,hb]

theorem kernel_multiply (X Z : Finset G) (hc : C X = C Z) (B : AddMonoidAlgebra ℝ G)
    (hb : ∀ i, B (-i) = B i) (j : G) :
    kernelSum (U X Z * B) (fun i => (entry X Z j i : ℝ)) = 0 := by
  rw [multiply_sum,U_support]
  simp only [entry,Nat.cast_add,U_apply,add_mul,sum_add_distrib]
  rw [symmetric_sum B hb (fun b => ∑ a ∈ W X Z, (R X Z (j+(a+b)):ℝ) * Clip.u X Z a),← sum_add_distrib]
  refine sum_eq_zero fun b _ => ?_
  rw [← add_mul,← sum_add_distrib]
  have h := Clip.coeff_identity X Z hc (j-b)
  rw [act_W] at h
  have h1 (a : G) : j-(a+b)=j-b-a := by abel
  have h2 (a : G) : j+(a+ -b)=j-b+a := by abel
  simp only [h1,h2,← add_mul,h,zero_mul]

def restrictVec (I : Finset G) (A : AddMonoidAlgebra ℝ G) : EuclideanSpace ℝ ↥I :=
  (WithLp.equiv 2 (↥I → ℝ)).symm (fun i => A i.val)

theorem product_mem (X Z I : Finset G) (hc : C X = C Z) (B : AddMonoidAlgebra ℝ G)
    (hb : ∀ i, B (-i) = B i) (hs : (U X Z * B).support ⊆ I) :
    restrictVec I (U X Z * B) ∈ LinearMap.ker (Q X Z I).toEuclideanLin := by
  rw [LinearMap.mem_ker,Matrix.toEuclideanLin_apply]
  apply (WithLp.equiv 2 (↥I → ℝ)).injective
  rw [Equiv.apply_symm_apply]
  funext j
  change (∑ i : ↥I, (entry X Z j.val i.val : ℝ) * (U X Z * B) i.val) = 0
  have hh := kernel_multiply X Z hc B hb j.val
  unfold kernelSum at hh
  rw [sum_subset hs (fun x _ hx => by rw [not_iff_not.mpr Finsupp.mem_support_iff,not_not] at hx; rw [hx,mul_zero]),
    sum_subtype I (fun _ => Iff.rfl)] at hh
  exact hh

theorem filter_16D [UniqueSums G] (X Z : Finset G) (hc : C X = C Z) (hne : X ≠ Z)
    (B : AddMonoidAlgebra ℝ G) (hb : ∀ i, B (-i) = B i) (hb0 : B ≠ 0) :
    U X Z * B ≠ 0 ∧ X.card^2 ≤ 18*(U X Z * B).support.card^2 + 2*cost X Z*(U X Z * B).support.card := by
  have hp := mul_ne_zero (U_ne hne) hb0
  let I := (U X Z * B).support
  have hv := product_mem X Z I hc B hb (Subset.refl _)
  have hh : restrictVec I (U X Z * B) ≠ 0 := by
    intro h
    apply hp
    ext x
    by_cases hx : x ∈ I
    · exact congrArg (fun v : EuclideanSpace ℝ ↥I => v ⟨x,hx⟩) h
    · exact not_ne_iff.mp (fun h => hx (Finsupp.mem_support_iff.mpr h))
  let K := LinearMap.ker (Q X Z I).toEuclideanLin
  haveI : Nontrivial K := ⟨⟨⟨_,hv⟩,0,fun h => hh (congrArg Subtype.val h)⟩⟩
  have hd : 0 < finrank ℝ K := Module.finrank_pos
  exact ⟨hp,(Nat.le_mul_of_pos_right _ hd).trans (kernel_bound X Z I hc)⟩

end
end PhaseRecovery.Expansion
#print axioms PhaseRecovery.Expansion.filter_16D


