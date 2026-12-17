import Pilot.PhaseRecovery.FilterKernel

open Finset Matrix Module
namespace PhaseRecovery.Expansion
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
noncomputable section

def orbits (H : Finset G) := H.image (fun x => ({x,-x} : Finset G))

theorem orbit_card (H : Finset G) : (H.card+1)/2 ≤ (orbits H).card := by
  have hs : H ⊆ (orbits H).biUnion id := by
    intro x hx
    exact mem_biUnion.mpr ⟨_,mem_image_of_mem _ hx,mem_insert_self _ _⟩
  have h : H.card ≤ (orbits H).card*2 := by
    refine ((card_le_card hs).trans card_biUnion_le).trans ?_
    rw [← Nat.nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun S hS => ?_
    obtain ⟨x,_,rfl⟩ := mem_image.mp hS
    exact (card_insert_le _ _).trans (by simp)
  omega

def mask (S : Finset G) : AddMonoidAlgebra ℝ G :=
  Finsupp.onFinset S (fun x => if x ∈ S then 1 else 0) (by
    intro x h
    by_contra hx
    simp [hx] at h)

omit [AddCommGroup G] in
theorem mask_apply (S : Finset G) (x : G) : mask S x = if x ∈ S then 1 else 0 := Finsupp.onFinset_apply

theorem mask_even {H S : Finset G} (hS : S ∈ orbits H) (x : G) : mask S (-x) = mask S x := by
  obtain ⟨a,_,rfl⟩ := mem_image.mp hS
  have he : -x ∈ ({a,-a} : Finset G) ↔ x ∈ ({a,-a} : Finset G) := by
    simp only [mem_insert,mem_singleton,neg_inj,neg_eq_iff_eq_neg,neg_neg]
    exact or_comm
  rw [mask_apply,mask_apply,if_congr he rfl rfl]

theorem orbit_unique {H S : Finset G} (hS : S ∈ orbits H) {a : G} (ha : a ∈ S) :
    S = {a,-a} := by
  obtain ⟨x,_,rfl⟩ := mem_image.mp hS
  simp only [mem_insert,mem_singleton] at ha
  rcases ha with rfl|rfl
  · rfl
  · rw [neg_neg,pair_comm]

theorem mask_support {H S : Finset G} (hs : ∀ x ∈ H, -x ∈ H) (hS : S ∈ orbits H) :
    (mask S).support ⊆ H := by
  intro x hx
  rw [Finsupp.mem_support_iff,mask_apply] at hx
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hS
  by_cases hm : x ∈ ({a,-a} : Finset G)
  · simp only [mem_insert,mem_singleton] at hm
    rcases hm with rfl|rfl
    · exact ha
    · exact hs a ha
  · simp [hm] at hx

theorem product_support (X Z : Finset G) (B : AddMonoidAlgebra ℝ G) {H : Finset G}
    (hb : B.support ⊆ H) : (U X Z * B).support ⊆ sums (W X Z) H := by
  intro x hx
  by_contra hn
  apply Finsupp.mem_support_iff.mp hx
  rw [AddMonoidAlgebra.mul_apply]
  unfold Finsupp.sum
  refine sum_eq_zero fun a ha => sum_eq_zero fun b h => if_neg ?_
  rw [U_support] at ha
  exact fun e => hn (mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb h⟩,e⟩)

def evalAt (x : G) : AddMonoidAlgebra ℝ G →ₗ[ℝ] ℝ where
  toFun f := f x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem masks_independent (H : Finset G) :
    LinearIndependent ℝ (fun S : ↥(orbits H) => mask S.val) := by
  apply Fintype.linearIndependent_iff.mpr
  intro f h S
  obtain ⟨a,ha⟩ : S.val.Nonempty := by
    obtain ⟨x,_,he⟩ := mem_image.mp S.property
    exact ⟨x,by rw [← he]; simp⟩
  have hsum := congrArg (evalAt a) h
  rw [map_sum,map_zero,sum_eq_single S] at hsum
  · rw [map_smul] at hsum
    change f S * mask S.val a = 0 at hsum
    rwa [mask_apply,if_pos ha,mul_one] at hsum
  · intro T _ ht
    have hnot : a ∉ T.val := fun ha' => ht (Subtype.ext ((orbit_unique T.property ha').trans
      (orbit_unique S.property ha).symm))
    rw [map_smul]
    change f T * mask T.val a = 0
    rw [mask_apply,if_neg hnot,mul_zero]
  · simp

def restrictLinear (I : Finset G) : AddMonoidAlgebra ℝ G →ₗ[ℝ] EuclideanSpace ℝ ↥I where
  toFun A := restrictVec I A
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem shift_dimension [UniqueSums G] (X Z H : Finset G) (hc : C X = C Z) (hne : X ≠ Z)
    (hs : ∀ x ∈ H, -x ∈ H) :
    (H.card+1)/2 ≤ finrank ℝ (LinearMap.ker (Q X Z (sums (W X Z) H)).toEuclideanLin) := by
  let I := sums (W X Z) H
  let K := LinearMap.ker (Q X Z I).toEuclideanLin
  let B := fun S : ↥(orbits H) => mask S.val
  have sub (S : ↥(orbits H)) : (U X Z * B S).support ⊆ I :=
    product_support X Z _ (mask_support hs S.property)
  let v : ↥(orbits H) → K := fun S => ⟨restrictVec I (U X Z * B S),
    product_mem X Z I hc _ (mask_even S.property) (sub S)⟩
  have hi : LinearIndependent ℝ v := by
    apply Fintype.linearIndependent_iff.mpr
    intro f hf S
    apply (Fintype.linearIndependent_iff.mp (masks_independent H)) f _ S
    apply (mul_eq_zero.mp (show U X Z * (∑ T, f T • B T) = 0 from ?_)).resolve_left (U_ne hne)
    rw [mul_sum]
    simp_rw [mul_smul_comm]
    have hsum := congrArg K.subtype hf
    rw [map_sum,map_zero] at hsum
    have hsum' : restrictLinear I (∑ T, f T • (U X Z * B T)) = 0 := by
      rw [map_sum]
      simp only [map_smul] at hsum ⊢
      exact hsum
    ext x
    by_cases hx : x ∈ I
    · exact congrArg (fun u : EuclideanSpace ℝ ↥I => u ⟨x,hx⟩) hsum'
    · change evalAt x _ = 0
      rw [map_sum]
      refine sum_eq_zero fun T _ => ?_
      rw [map_smul]
      have hh : (U X Z * B T) x = 0 := not_ne_iff.mp fun h => hx (sub T (Finsupp.mem_support_iff.mpr h))
      change f T * (U X Z * B T) x = 0
      rw [hh,mul_zero]
  refine (orbit_card H).trans ?_
  simpa only [Fintype.card_coe] using hi.fintype_card_le_finrank

theorem shift_16D [UniqueSums G] (X Z H : Finset G) (hc : C X = C Z) (hne : X ≠ Z)
    (hs : ∀ x ∈ H, -x ∈ H) :
    X.card^2 * ((H.card+1)/2) ≤ 18*(sums (W X Z) H).card^2 + 2*cost X Z*(sums (W X Z) H).card :=
  (Nat.mul_le_mul_left _ (shift_dimension X Z H hc hne hs)).trans (kernel_bound _ _ _ hc)

end
end PhaseRecovery.Expansion
#print axioms PhaseRecovery.Expansion.shift_16D

