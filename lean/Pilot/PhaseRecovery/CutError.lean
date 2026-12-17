import Pilot.PhaseRecovery.CutLocal

open Finset Matrix
noncomputable section
namespace PhaseRecovery.Cut
open Expansion
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def load (B D : Finset G) (b : G) : ℝ := ((D.filter fun d => d-b ∈ B).card : ℝ)

def radius (X Z B D : Finset G) (b : G) : ℝ := Real.sqrt D.card * eta X Z + Real.sqrt (load B D b)

def rms (X Z A B D : Finset G) : ℝ := Real.sqrt D.card * eta X Z +
  root4 (D.card*J A B) / Real.sqrt A.card

def q0 (X Z A B D : Finset G) := sigma X Z * rms X Z A B D

def K1 (X Z D : Finset G) := sigma X Z * (Real.sqrt (W X Z).card + Real.sqrt D.card * eta X Z)

theorem load_nonneg (B D : Finset G) (b : G) : 0 ≤ load B D b := Nat.cast_nonneg _

theorem radius_nonneg (X Z B D : Finset G) (b : G) : 0 ≤ radius X Z B D b :=
  add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (eta_nonneg _ _)) (Real.sqrt_nonneg _)

theorem rms_nonneg (X Z A B D : Finset G) : 0 ≤ rms X Z A B D :=
  add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (eta_nonneg _ _))
    (div_nonneg (root4_nonneg _) (Real.sqrt_nonneg _))

theorem q0_nonneg (X Z A B D : Finset G) : 0 ≤ q0 X Z A B D :=
  mul_nonneg (sigma_nonneg _ _) (rms_nonneg _ _ _ _ _)

theorem K1_nonneg (X Z D : Finset G) : 0 ≤ K1 X Z D := mul_nonneg (sigma_nonneg _ _)
  (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (eta_nonneg _ _)))

theorem load_sum (A B D : Finset G) : ∑ b ∈ A, load B D b ≤ Real.sqrt (D.card * J A B) := by
  have he : (∑ b ∈ A, load B D b) = ∑ d ∈ D, (R A B d:ℝ) := by
    simp only [load,R,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    exact sum_comm
  have hm : (∑ d ∈ D, (R A B d:ℝ)^2) ≤ J A B := by
    rw [J_sum]
    have hu : ∑ d ∈ D, (R A B d:ℝ)^2 = ∑ d ∈ D ∩ sums A B, (R A B d:ℝ)^2 := by
      refine (sum_subset inter_subset_left ?_).symm
      intro d hd hdn
      have hz : R A B d = 0 := by
        by_contra hn
        obtain ⟨b,hb⟩ := card_pos.mp (Nat.pos_of_ne_zero hn)
        exact hdn (mem_inter.mpr ⟨hd,mem_image.mpr ⟨(b,d-b),mem_product.mpr (mem_filter.mp hb),by simp⟩⟩)
      simp [hz]
    rw [hu]
    exact sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => sq_nonneg _)
  rw [he,Real.sqrt_mul (Nat.cast_nonneg _)]
  have h := cs_bound D (fun _ => 1) (fun d => (R A B d:ℝ)) (Real.sqrt_nonneg (D.card:ℝ))
    (Real.sqrt_nonneg (J A B)) (by rw [Real.sq_sqrt (by positivity)]; simp)
    (by rw [Real.sq_sqrt (J_nonneg _ _)]; exact hm)
  simp only [one_mul] at h
  exact (le_abs_self _).trans h

theorem radius_sq (X Z B D : Finset G) {A : Finset G} (ha : A.Nonempty) :
    ∑ b ∈ A, (radius X Z B D b)^2 ≤ A.card*(rms X Z A B D)^2 := by
  have hp : 0 < Real.sqrt A.card := Real.sqrt_pos.2 (by exact_mod_cast card_pos.mpr ha)
  have hd : 0 ≤ Real.sqrt D.card * eta X Z := mul_nonneg (Real.sqrt_nonneg _) (eta_nonneg _ _)
  have h := sum_sq_add A (fun _ => Real.sqrt D.card * eta X Z) (fun b => Real.sqrt (load B D b))
    (mul_nonneg hp.le hd) (root4_nonneg (D.card*J A B))
    (by rw [mul_pow,Real.sq_sqrt (by positivity)]; simp)
    (by simp only [Real.sq_sqrt (load_nonneg _ _ _),root4,Real.sq_sqrt (Real.sqrt_nonneg _)];
        exact load_sum A B D)
  have ht : (A.card:ℝ)*(rms X Z A B D)^2 = (Real.sqrt A.card * (Real.sqrt D.card * eta X Z) +
      root4 (D.card*J A B))^2 := by
    conv_lhs => lhs; rw [← Real.sq_sqrt (Nat.cast_nonneg A.card)]
    rw [← mul_pow,rms,mul_add,mul_div_cancel₀ _ hp.ne']
  rw [ht]
  exact h

theorem shift_error {X Z : Finset G} (hc : C X = C Z) (hn : X.Nonempty) (D : Finset G) (b : G) :
    ∑ d ∈ D, (conv X Z (W X Z) (d-b)-Clip.u X Z (d-b))^2 ≤ (Real.sqrt D.card * eta X Z)^2 := by
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  simpa using sum_le_sum (s := D) (fun d _ => sq_le_sq.mpr ((coeff_error hc hn (d-b)).trans
    (le_abs_self (eta X Z))))

theorem input_sq {X Z : Finset G} (hc : C X = C Z) (hn : X.Nonempty) (D : Finset G) (b : G) :
    ∑ d ∈ D, (conv X Z (W X Z) (d-b))^2 ≤
      (Real.sqrt (W X Z).card + Real.sqrt D.card * eta X Z)^2 := by
  have h1 := mass_map D (Clip.u X Z) (fun d => d-b) (fun _ _ e => sub_left_injective e) (sign_mass X Z)
  have h := sum_sq_add D (fun d => Clip.u X Z (d-b)) _ (Real.sqrt_nonneg (W X Z).card)
    (mul_nonneg (Real.sqrt_nonneg _) (eta_nonneg _ _))
    (by rw [Real.sq_sqrt (by positivity)]; exact h1) (shift_error hc hn D b)
  simpa only [add_sub_cancel] using h

theorem error_sq {X Z A B : Finset G} (hc : C X = C Z) (hn : X.Nonempty)
    (hw : W X Z = A ∪ B) (hd : Disjoint A B) (D : Finset G) (b : G) :
    ∑ d ∈ D, (conv X Z (W X Z) (d-b)-rowSign X Z A (d-b))^2 ≤ (radius X Z B D b)^2 := by
  have hb : ∑ d ∈ D, (rowSign X Z B (d-b))^2 ≤ (Real.sqrt (load B D b))^2 := by
    rw [Real.sq_sqrt (load_nonneg _ _ _),load,card_filter,Nat.cast_sum]
    refine sum_le_sum fun d _ => ?_
    by_cases h : d-b ∈ B
    · have h1 : d-b ∈ W X Z := by rw [hw]; exact mem_union_right _ h
      rw [rowSign,if_pos h,if_pos h,← sq_abs,abs_u h1]; norm_num
    · simp [rowSign,h]
  have h := sum_sq_add D _ _ (mul_nonneg (Real.sqrt_nonneg _) (eta_nonneg _ _))
    (Real.sqrt_nonneg _) (shift_error hc hn D b) hb
  have he (j : G) : conv X Z (W X Z) j - Clip.u X Z j + rowSign X Z B j =
      conv X Z (W X Z) j - rowSign X Z A j := by
    by_cases ha : j ∈ A
    · simp [rowSign,ha,disjoint_left.mp hd ha]
    by_cases hb : j ∈ B
    · simp [rowSign,ha,hb]
    have hz : j ∉ W X Z := by simp [hw,ha,hb]
    simp [rowSign,ha,hb,outside_u hz]
  simp only [he] at h
  exact h

theorem exact_subst (X Z A : Finset G) (w : G) (a b : ↥A) :
    conv X Z A (w+a.val-b.val) =
      (∑ d ∈ sums A A, H X (w+a.val-d)*rowSign X Z A (d-b.val)) +
      ∑ d ∈ sums A A, K X Z (w-b.val+d)*rowSign X Z A (d-a.val) := by
  have shift (c : ↥A) (f : G → ℝ) : (∑ d ∈ sums A A, f d * rowSign X Z A (d-c.val)) =
      ∑ i ∈ A, f (i+c.val)*Clip.u X Z i := by
    have hi : A.image (fun i => i+c.val) ⊆ sums A A := image_subset_iff.mpr (fun i h =>
      mem_image.mpr ⟨(i,c.val),mem_product.mpr ⟨h,c.property⟩,rfl⟩)
    rw [← sum_subset hi (by
      intro d _ hd
      have hn : d-c.val ∉ A := fun h => hd (mem_image.mpr ⟨_,h,sub_add_cancel _ _⟩)
      simp [rowSign,hn]),sum_image (add_left_injective c.val).injOn]
    exact sum_congr rfl fun i hi => by simp [rowSign,hi]
  rw [shift b (fun d => H X (w+a.val-d)),shift a (fun d => K X Z (w-b.val+d)),← sum_add_distrib]
  exact sum_congr rfl fun i _ => by rw [add_mul,show w+a.val-(i+b.val) = w+a.val-b.val-i by abel,
    show w-b.val+(i+a.val) = w+a.val-b.val+i by abel]

end PhaseRecovery.Cut
#print axioms PhaseRecovery.Cut.radius_sq
#print axioms PhaseRecovery.Cut.error_sq
#print axioms PhaseRecovery.Cut.exact_subst
