import Pilot.PhaseRecovery.CutUpper
import Pilot.PhaseRecovery.SupportEnergy

open Finset Matrix
noncomputable section
namespace PhaseRecovery.Cut
open Expansion
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def H (X : Finset G) (j : G) : ℝ := -(Clip.h X 1 j : ℝ) / X.card

def K (X Z : Finset G) (j : G) : ℝ := -(Clip.g X Z 1 j : ℝ) / X.card

def hNorm (X : Finset G) : ℝ := Real.sqrt (E X) / X.card

def kNorm (X Z : Finset G) : ℝ := Real.sqrt ((E X : ℝ) + X.card * (W X Z).card) / X.card

def sigma (X Z : Finset G) := hNorm X + kNorm X Z

def eta (X Z : Finset G) : ℝ := 3*(W X Z).card / X.card

def conv (X Z A : Finset G) (j : G) : ℝ :=
  ∑ i ∈ A, (H X (j-i) + K X Z (j+i)) * Clip.u X Z i

theorem coeff_all (X Z : Finset G) (j : G) : conv X Z (W X Z) j = Clip.v X Z 1 j := by
  rw [Clip.v,act_W,← sum_neg_distrib,Finset.sum_div]
  refine sum_congr rfl fun i _ => ?_
  unfold H K
  ring

theorem coeff_error {X Z : Finset G} (hc : C X = C Z) (hn : X.Nonempty) (j : G) :
    |conv X Z (W X Z) j - Clip.u X Z j| ≤ eta X Z := by
  rw [coeff_all,eta,size_W hc]
  simpa using Clip.pointwise X Z hc hn 1 j

theorem kernel_mass {X Z : Finset G} (hc : C X = C Z) (I : Finset G) :
    (∑ i ∈ I, (H X i)^2) ≤ (hNorm X)^2 ∧ (∑ i ∈ I, (K X Z i)^2) ≤ (kNorm X Z)^2 := by
  have h1 : ∑ i ∈ I, (Clip.h X 1 i)^2 ≤ E X := (clip_square_bounds X Z I hc).1
  have h2 : ∑ i ∈ I, (Clip.g X Z 1 i)^2 ≤ E X + X.card*(W X Z).card := by
    rw [size_W hc]
    simpa only [Clip.g,mul_one] using (clip_square_bounds X Z I hc).2
  simp only [H,K,hNorm,kNorm,div_pow,neg_sq,← Finset.sum_div,Real.sq_sqrt (Nat.cast_nonneg _),
    Real.sq_sqrt (show 0 ≤ (E X:ℝ) + X.card * (W X Z).card by positivity)]
  constructor
  · exact div_le_div_of_nonneg_right (by exact_mod_cast h1) (sq_nonneg _)
  · exact div_le_div_of_nonneg_right (by exact_mod_cast h2) (sq_nonneg _)

omit [AddCommGroup G] in
theorem sign_mass (X Z I : Finset G) : ∑ i ∈ I, (Clip.u X Z i)^2 ≤ ((W X Z).card : ℝ) := by
  have h : ∑ i ∈ I, (Clip.u X Z i)^2 = ((I ∩ W X Z).card : ℝ) := by
    calc
      _ = ∑ i ∈ I, if i ∈ W X Z then (1:ℝ) else 0 := by
        refine sum_congr rfl fun i _ => ?_
        by_cases hi : i ∈ W X Z
        · rw [if_pos hi,← sq_abs,abs_u hi,one_pow]
        · rw [if_neg hi,outside_u hi]; norm_num
      _ = _ := by rw [← sum_filter,show I.filter (fun i => i ∈ W X Z) = I ∩ W X Z by ext; simp]; simp
  rw [h]
  exact_mod_cast card_le_card (inter_subset_right (s₁ := I) (s₂ := W X Z))

omit [AddCommGroup G] in
theorem mass_map (I : Finset G) (f : G → ℝ) (g : G → G) (hg : Function.Injective g)
    {e : ℝ} (hf : ∀ J : Finset G, ∑ x ∈ J, (f x)^2 ≤ e) :
    ∑ x ∈ I, (f (g x))^2 ≤ e := by
  have h := hf (I.image g)
  rwa [sum_image hg.injOn] at h

omit [AddCommGroup G] [DecidableEq G] in
theorem sums_on (I : Finset G) (f : G → ℝ) :
    ∑ x : ↥I, f x.val = ∑ x ∈ I, f x := (sum_subtype I (fun _ => Iff.rfl) f).symm

def indexSet (A W : Finset G) : Finset G := sums A W ∪ ((A ×ˢ W).image (fun p => p.1-p.2))

def middle (X Z I D : Finset G) : Matrix ↥D (↥I ⊕ ↥I) ℝ :=
  Matrix.of fun d => Sum.elim (fun y => H X (d.val-y.val)) (fun y => K X Z (d.val-y.val))

def columns (X Z I A : Finset G) : Matrix (↥I ⊕ ↥I) ↥A ℝ :=
  Matrix.of fun y b => Sum.elim (fun i => Clip.u X Z (i.val-b.val)) (fun i => Clip.u X Z (b.val-i.val)) y

theorem conv_factor (X Z A D : Finset G) (d : ↥D) (b : ↥A) :
    let I := indexSet A (W X Z)
    (middle X Z I D * columns X Z I A) d b = conv X Z (W X Z) (d.val-b.val) := by
  let I := indexSet A (W X Z)
  dsimp only
  rw [Matrix.mul_apply,Fintype.sum_sum_type]
  change (∑ y : ↥I, H X (d.val-y.val) * Clip.u X Z (y.val-b.val)) +
    (∑ y : ↥I, K X Z (d.val-y.val)* Clip.u X Z (b.val-y.val)) = _
  rw [sums_on I (fun y => H X (d.val-y)*Clip.u X Z (y-b.val)),
    sums_on I (fun y => K X Z (d.val-y)*Clip.u X Z (b.val-y))]
  simp only [conv,add_mul,sum_add_distrib]
  congr 1
  · have hs : (W X Z).image (fun i => b.val+i) ⊆ I := image_subset_iff.mpr fun i hi =>
      mem_union_left _ (mem_image.mpr ⟨(b.val,i),mem_product.mpr ⟨b.property,hi⟩,rfl⟩)
    rw [← sum_subset hs (by
      intro y _ hy
      have hm : y-b.val ∉ W X Z := fun h => hy (mem_image.mpr ⟨_,h,add_sub_cancel _ _⟩)
      rw [outside_u hm,mul_zero]),sum_image (add_right_injective b.val).injOn]
    exact sum_congr rfl fun i _ => by rw [add_sub_cancel_left,sub_add_eq_sub_sub]
  · have hs : (W X Z).image (fun i => b.val-i) ⊆ I := image_subset_iff.mpr fun i hi =>
      mem_union_right _ (mem_image.mpr ⟨(b.val,i),mem_product.mpr ⟨b.property,hi⟩,rfl⟩)
    rw [← sum_subset hs (by
      intro y _ hy
      have hm : b.val-y ∉ W X Z := fun h => hy (mem_image.mpr ⟨_,h,sub_sub_cancel _ _⟩)
      rw [outside_u hm,mul_zero]),sum_image (show Function.Injective (fun i => b.val-i) from
        fun _ _ e => sub_right_injective e).injOn]
    exact sum_congr rfl fun i _ => by rw [sub_sub_cancel,sub_sub_eq_add_sub,add_sub_right_comm]

theorem middle_sq {X Z : Finset G} (hc : C X = C Z) (I D : Finset G) :
    frobSq (middle X Z I D) ≤ D.card*(sigma X Z)^2 := by
  rw [← Fintype.card_coe D]
  apply total_rows
  intro d
  have hi : Function.Injective (fun i => d.val-i) := fun _ _ e => sub_right_injective e
  have a := mass_map I (H X) _ hi (fun J => (kernel_mass hc J).1)
  have b := mass_map I (K X Z) _ hi (fun J => (kernel_mass hc J).2)
  rw [rowSq,Fintype.sum_sum_type]
  rw [← sums_on I (fun i => (H X (d.val-i))^2)] at a
  rw [← sums_on I (fun i => (K X Z (d.val-i))^2)] at b
  refine (add_le_add a b).trans ?_
  unfold sigma
  have h : 0 ≤ hNorm X := by unfold hNorm; positivity
  have g : 0 ≤ kNorm X Z := by unfold kNorm; positivity
  nlinarith

theorem columns_sq (X Z I A : Finset G) (b : ↥A) :
    rowSq (columns X Z I A)ᵀ b ≤ 2*((W X Z).card : ℝ) := by
  have a := mass_map I (Clip.u X Z) (fun i => i-b.val) (fun _ _ e => sub_left_injective e) (sign_mass X Z)
  have c := mass_map I (Clip.u X Z) (fun i => b.val-i) (fun _ _ e => sub_right_injective e) (sign_mass X Z)
  rw [← sums_on I (fun i => (Clip.u X Z (i-b.val))^2)] at a
  rw [← sums_on I (fun i => (Clip.u X Z (b.val-i))^2)] at c
  rw [rowSq,Fintype.sum_sum_type,two_mul]
  exact add_le_add a c

def leftH (X A D : Finset G) (w : G) : Matrix ↥A ↥D ℝ :=
  Matrix.of fun a d => H X (w+a.val-d.val)

def leftK (X Z A D : Finset G) (w : G) : Matrix ↥A ↥D ℝ :=
  Matrix.of fun a d => K X Z (w-a.val+d.val)

def substMatrix (X Z A D : Finset G) (w : G) : Matrix ↥A ↥A ℝ :=
  Matrix.of fun a b => (∑ d ∈ D, H X (w+a.val-d) * conv X Z (W X Z) (d-b.val)) +
    ∑ d ∈ D, K X Z (w-b.val+d) * conv X Z (W X Z) (d-a.val)

theorem subst_factor (X Z A D : Finset G) (w : G) :
    let I := indexSet A (W X Z)
    let L := middle X Z I D
    let B := columns X Z I A
    substMatrix X Z A D w = leftH X A D w * L * B + (leftK X Z A D w * L * B)ᵀ := by
  dsimp only
  rw [Matrix.mul_assoc,Matrix.mul_assoc]
  ext a b
  simp only [substMatrix,Matrix.of_apply,Matrix.add_apply,Matrix.transpose_apply]
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have he (d : ↥D) (i : ↥A) : (middle X Z (indexSet A (W X Z)) D * columns X Z
      (indexSet A (W X Z)) A) d i = conv X Z (W X Z) (d.val-i.val) := conv_factor X Z A D d i
  simp only [he,leftH,leftK,Matrix.of_apply]
  rw [sums_on D (fun d => H X (w+a.val-d)*conv X Z (W X Z) (d-b.val)),
    sums_on D (fun d => K X Z (w-b.val+d)*conv X Z (W X Z) (d-a.val))]

theorem trace_subst {X Z : Finset G} (hc : C X = C Z) (A D : Finset G) (w : G)
    (r : ℕ) (hr : 0 < r) :
    let T := substMatrix X Z A D w
    let P := T ⊙ Tᵀ
    |P.trace| ≤ 2*Real.sqrt r*Real.sqrt (frobSq P) +
      A.card * (2*(W X Z).card*D.card*(sigma X Z)^4) / Real.sqrt r := by
  have ha (a : ↥A) : rowSq (leftH X A D w) a ≤ (hNorm X)^2 := by
    have h := mass_map D (H X) (fun d => w+a.val-d) (fun _ _ e => sub_right_injective e)
      (fun J => (kernel_mass hc J).1)
    rw [← sums_on D (fun d => (H X (w+a.val-d))^2)] at h
    exact h
  have hd (a : ↥A) : rowSq (leftK X Z A D w) a ≤ (kNorm X Z)^2 := by
    have h := mass_map D (K X Z) (fun d => w-a.val+d) (add_right_injective _)
      (fun J => (kernel_mass hc J).2)
    rw [← sums_on D (fun d => (K X Z (w-a.val+d))^2)] at h
    exact h
  let I := indexSet A (W X Z)
  have h := trace_two (leftH X A D w) (leftK X Z A D w) (middle X Z I D) (columns X Z I A)
    (by unfold hNorm; positivity) (by unfold kNorm; positivity) (by positivity) (by positivity)
    ha hd (columns_sq X Z I A) (middle_sq hc I D) r hr
  dsimp only at h ⊢
  rw [Fintype.card_coe] at h
  rw [subst_factor]
  exact h

end PhaseRecovery.Cut
#print axioms PhaseRecovery.Cut.conv_factor
#print axioms PhaseRecovery.Cut.middle_sq
#print axioms PhaseRecovery.Cut.columns_sq
#print axioms PhaseRecovery.Cut.trace_subst
