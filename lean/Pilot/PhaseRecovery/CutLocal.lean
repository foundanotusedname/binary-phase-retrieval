import Pilot.PhaseRecovery.CutGram

open Finset Matrix
noncomputable section
namespace PhaseRecovery.Cut
open Expansion
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def K0 (X Z : Finset G) := sigma X Z * Real.sqrt (W X Z).card

def e0 (X Z A B : Finset G) := eta X Z + sigma X Z * root4 ((W X Z).card*J A B) / Real.sqrt A.card

theorem h_nonneg (X : Finset G) : 0 ≤ hNorm X := by unfold hNorm; positivity

theorem k_nonneg (X Z : Finset G) : 0 ≤ kNorm X Z := by unfold kNorm; positivity

theorem sigma_nonneg (X Z : Finset G) : 0 ≤ sigma X Z := add_nonneg (h_nonneg _) (k_nonneg _ _)

omit [AddCommGroup G] in
theorem eta_nonneg (X Z : Finset G) : 0 ≤ eta X Z := by unfold eta; positivity

theorem K0_nonneg (X Z : Finset G) : 0 ≤ K0 X Z := mul_nonneg (sigma_nonneg _ _) (Real.sqrt_nonneg _)

theorem e0_nonneg (X Z A B : Finset G) : 0 ≤ e0 X Z A B :=
  add_nonneg (eta_nonneg _ _) (div_nonneg (mul_nonneg (sigma_nonneg _ _) (root4_nonneg _))
    (Real.sqrt_nonneg _))

theorem conv_abs {X Z : Finset G} (hc : C X = C Z) (A : Finset G) (j : G) :
    |conv X Z A j| ≤ K0 X Z := by
  have h := mass_map A (H X) (fun i => j-i) (fun _ _ e => sub_right_injective e)
    (fun I => (kernel_mass hc I).1)
  have g := mass_map A (K X Z) (fun i => j+i) (add_right_injective j) (fun I => (kernel_mass hc I).2)
  have hu := sign_mass X Z A
  exact cs_bound A _ _ (sigma_nonneg X Z) (Real.sqrt_nonneg _) (sum_sq_add A _ _
    (h_nonneg _) (k_nonneg _ _) h g) (by rw [Real.sq_sqrt (by positivity)]; exact hu)

theorem local_error {X Z A B : Finset G} (hc : C X = C Z) (hn : X.Nonempty)
    (ha : A.Nonempty) (hw : W X Z = A ∪ B) (hd : Disjoint A B)
    (s : G → G) (hs : ∀ a b, C B (s b-s a) = C B (b-a)) :
    ∑ a ∈ A, (conv X Z A (s a)-Clip.u X Z (s a))^2 ≤ (A.card : ℝ)*(e0 X Z A B)^2 := by
  have hb : B ⊆ W X Z := hw.symm ▸ subset_union_right
  have hp : 0 < Real.sqrt A.card := Real.sqrt_pos.2 (by exact_mod_cast card_pos.mpr ha)
  have h1 : (∑ a ∈ A, (conv X Z (W X Z) (s a)-Clip.u X Z (s a))^2) ≤
      (Real.sqrt A.card * eta X Z)^2 := by
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    simpa using sum_le_sum (s := A) (fun a _ => sq_le_sq.mpr ((coeff_error hc hn (s a)).trans
      (le_abs_self (eta X Z))))
  have h2 : (∑ a ∈ A, (-conv X Z B (s a))^2) ≤ (sigma X Z * root4 ((W X Z).card*J A B))^2 := by
    simp only [neg_sq]; exact local_part hc hb A s hs
  have hh := sum_sq_add A _ _ (mul_nonneg hp.le (eta_nonneg _ _))
    (mul_nonneg (sigma_nonneg _ _) (root4_nonneg _)) h1 h2
  have he (j : G) : conv X Z (W X Z) j - Clip.u X Z j + -conv X Z B j =
      conv X Z A j - Clip.u X Z j := by
    unfold conv
    rw [hw,sum_union hd]; ring
  simp only [he] at hh
  have ht : (A.card:ℝ)*(e0 X Z A B)^2 = (Real.sqrt A.card * eta X Z +
      sigma X Z * root4 ((W X Z).card*J A B))^2 := by
    conv_lhs => lhs; rw [← Real.sq_sqrt (Nat.cast_nonneg A.card)]
    rw [← mul_pow,e0,mul_add,mul_div_cancel₀ _ hp.ne']
  rwa [ht]

theorem some_large {X Z A B : Finset G} (hc : C X = C Z) (hn : X.Nonempty)
    (ha : A.Nonempty) (hw : W X Z = A ∪ B) (hd : Disjoint A B) (he : e0 X Z A B < 1/2) :
    ∃ a ∈ A, 1/2 ≤ |conv X Z A a| := by
  by_contra! hh
  have h := local_error hc hn ha hw hd id (by intros; rfl)
  have hl (a : G) (ha : a ∈ A) : (1/2:ℝ)^2 ≤ (conv X Z A a-Clip.u X Z a)^2 := by
    have hu : |Clip.u X Z a| = 1 := abs_u (show a ∈ W X Z by rw [hw]; exact mem_union_left _ ha)
    have h1 := abs_sub_abs_le_abs_sub (Clip.u X Z a) (conv X Z A a)
    rw [hu,abs_sub_comm] at h1
    rw [← sq_abs (conv X Z A a-Clip.u X Z a)]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [hh a ha]) _
  have hle := (sum_le_sum hl).trans h
  rw [sum_const,nsmul_eq_mul] at hle
  have hp : (0:ℝ) < A.card := by exact_mod_cast card_pos.mpr ha
  exact (not_lt.mpr (le_of_mul_le_mul_left hle hp))
    (pow_lt_pow_left₀ he (e0_nonneg _ _ _ _) (by decide))

def supportSet (X Z A : Finset G) : Finset G := indexSet (supp X ∪ sums X Z) A

theorem conv_out {X Z A : Finset G} {j : G} (hj : j ∉ supportSet X Z A) : conv X Z A j = 0 := by
  refine sum_eq_zero fun i hi => ?_
  have h : C X (j-i) = 0 := by
    by_contra hne
    obtain ⟨a,ha⟩ := card_pos.mp (Nat.pos_of_ne_zero hne)
    obtain ⟨ha,hb⟩ := mem_filter.mp ha
    have hm : j-i ∈ supp X := mem_image.mpr ⟨(a,a+(j-i)),mem_product.mpr ⟨ha,hb⟩,by simp⟩
    exact hj (mem_union_left _ (mem_image.mpr ⟨(j-i,i),mem_product.mpr ⟨mem_union_left _ hm,hi⟩,
      sub_add_cancel _ _⟩))
  have k : R X Z (j+i) = 0 := by
    by_contra hne
    obtain ⟨a,ha⟩ := card_pos.mp (Nat.pos_of_ne_zero hne)
    have hm : j+i ∈ sums X Z := mem_image.mpr ⟨(a,j+i-a),mem_product.mpr (mem_filter.mp ha),by simp⟩
    exact hj (mem_union_right _ (mem_image.mpr ⟨(j+i,i),mem_product.mpr ⟨mem_union_right _ hm,hi⟩,
      add_sub_cancel_right _ _⟩))
  simp [H,K,Clip.h,Clip.g,h,k]

omit [AddCommGroup G] in
theorem half_error (X Z : Finset G) (a : G) (t : ℝ) (ht : |t| < 1/2) :
    |t| ≤ |t-Clip.u X Z a| := by
  by_cases ha : a ∈ W X Z
  · have h := abs_sub_abs_le_abs_sub (Clip.u X Z a) t
    rw [abs_u ha,abs_sub_comm] at h
    linarith
  · rw [outside_u ha,sub_zero]

theorem first_large [LinearOrder G] {X Z A B : Finset G} (hc : C X = C Z) (hn : X.Nonempty)
    (ha : A.Nonempty) (hw : W X Z = A ∪ B) (hd : Disjoint A B) (he : e0 X Z A B < 1/2) :
    ∃ w, 1/2 ≤ |conv X Z A w| ∧ ∀ j < w, |conv X Z A j| ≤ |conv X Z A j-Clip.u X Z j| := by
  let S := (supportSet X Z A).filter fun j => 1/2 ≤ |conv X Z A j|
  have hs (j : G) (hj : 1/2 ≤ |conv X Z A j|) : j ∈ S := by
    refine mem_filter.mpr ⟨?_,hj⟩
    by_contra h
    rw [conv_out h,abs_zero] at hj
    norm_num at hj
  obtain ⟨a,_,hh⟩ := some_large hc hn ha hw hd he
  have hS : S.Nonempty := ⟨a,hs a hh⟩
  refine ⟨S.min' hS,(mem_filter.mp (S.min'_mem hS)).2,?_⟩
  intro j hj
  exact half_error _ _ _ _ (lt_of_not_ge fun h => (not_le.mpr hj) (S.min'_le _ (hs j h)))

end PhaseRecovery.Cut
#print axioms PhaseRecovery.Cut.local_error
#print axioms PhaseRecovery.Cut.first_large
