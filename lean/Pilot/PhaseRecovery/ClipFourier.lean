import Pilot.PhaseRecovery.Torus
import Pilot.PhaseRecovery.Clip

open MeasureTheory AddCircle Finset
open scoped ComplexConjugate
noncomputable section
namespace PhaseRecovery.Clip
open Torus

def W (X Z : Finset ℤ) : Finset ℤ := (X \ Z) ∪ (Z \ X)

def K (X Z : Finset ℤ) : Finset ℤ := supp X ∪ ((X ×ˢ Z).image (fun p => p.1+p.2))

def J (X Z : Finset ℤ) : Finset ℤ :=
  let A := X ∪ Z
  let D := (K X Z) ×ˢ A
  A ∪ ((D.image (fun p => p.1+p.2)) ∪ (D.image (fun p => p.1-p.2)))

def U (X Z : Finset ℤ) := poly (J X Z) (fun j => (u X Z j : ℂ))
def V (X Z : Finset ℤ) (s : ℕ) := poly (J X Z) (fun j => (v X Z s j : ℂ))
def H (X Z : Finset ℤ) (s : ℕ) := poly (K X Z) (fun j => (h X s j : ℂ))
def D (X Z : Finset ℤ) (s : ℕ) := poly (K X Z) (fun j => (g X Z s j : ℂ))
def chars (A : Finset ℤ) (t : T) : ℂ := ∑ j ∈ A, fourier j t

theorem W_card (X Z : Finset ℤ) (hc : C X = C Z) : (W X Z).card = 2*(X \ Z).card := by
  have hd : Disjoint (X \ Z) (Z \ X) := disjoint_left.mpr fun j hj hj' =>
    (mem_sdiff.mp hj).2 (mem_sdiff.mp hj').1
  rw [W,card_union_of_disjoint hd,card_sdiff_comm (same_size hc).symm,two_mul]

theorem W_sub (X Z : Finset ℤ) : W X Z ⊆ J X Z := by
  intro j hj
  apply mem_union_left
  rcases mem_union.mp hj with hp|hp
  · exact mem_union_left _ (mem_sdiff.mp hp).1
  · exact mem_union_right _ (mem_sdiff.mp hp).1

theorem u_sq (X Z : Finset ℤ) (j : ℤ) :
    (u X Z j : ℂ)^2 = if j ∈ W X Z then 1 else 0 := by
  by_cases hx : j ∈ X <;> by_cases hz : j ∈ Z <;> norm_num [u,W,hx,hz]

theorem u_norm (X Z : Finset ℤ) (j : ℤ) :
    ‖(u X Z j : ℂ)‖ = if j ∈ W X Z then 1 else 0 := by
  by_cases hx : j ∈ X <;> by_cases hz : j ∈ Z <;> norm_num [u,W,hx,hz]

theorem indicator_sum {A S : Finset ℤ} (hA : A ⊆ S) (t : T) :
    (∑ j ∈ S, (if j ∈ A then (1:ℂ) else 0) * fourier j t) = chars A t := by
  simp only [ite_mul,one_mul,zero_mul,← sum_filter]
  rw [show S.filter (fun j => j ∈ A) = A from filter_mem_eq_inter.trans (inter_eq_right.mpr hA)]
  rfl

theorem u_poly_sq (X Z : Finset ℤ) :
    poly (J X Z) (fun j => (u X Z j : ℂ)^2) = chars (W X Z) := by
  funext t
  simp only [poly,u_sq]
  exact indicator_sum (W_sub X Z) t

theorem U_chars (X Z : Finset ℤ) (t : T) : U X Z t = chars X t - chars Z t := by
  have hx : X ⊆ J X Z := subset_union_left.trans subset_union_left
  have hz : Z ⊆ J X Z := subset_union_right.trans subset_union_left
  simp only [U,poly,u,Complex.ofReal_sub,apply_ite Complex.ofReal,Complex.ofReal_one,Complex.ofReal_zero,
    sub_mul,sum_sub_distrib,indicator_sum hx,indicator_sum hz]

theorem u_mass (X Z : Finset ℤ) : (∑ j ∈ J X Z, ‖(u X Z j : ℂ)‖) = (W X Z).card := by
  simp only [u_norm,← sum_filter]
  have he : (J X Z).filter (fun j => j ∈ W X Z) = W X Z := by
    ext j; rw [mem_filter,and_iff_right_of_imp (fun hj => W_sub X Z hj)]
  rw [he,sum_const,nsmul_eq_mul,mul_one]

theorem U_bound (X Z : Finset ℤ) (t : T) : ‖U X Z t‖ ≤ (W X Z).card := by
  refine (norm_sum_le _ _).trans_eq ?_
  simp only [norm_mul,char_norm,mul_one,u_mass]

theorem U_l2 (X Z : Finset ℤ) : l2 (U X Z) = Real.sqrt (W X Z).card := by
  unfold U
  rw [l2_poly]
  congr 1
  rw [← u_mass]
  exact sum_congr rfl fun j _ => by rw [u_norm]; split <;> norm_num

theorem out_h (X Z : Finset ℤ) (s : ℕ) {d : ℤ} (hd : d ∉ K X Z) : h X s d = 0 := by
  have he : C X d = 0 := by
    by_contra hn
    obtain ⟨a,ha⟩ := card_pos.mp (Nat.pos_of_ne_zero hn)
    obtain ⟨ha,hb⟩ := mem_filter.mp ha
    exact hd (mem_union_left _ (mem_image.mpr ⟨(a,a+d),mem_product.mpr ⟨ha,hb⟩,by simp⟩))
  simp [h,he]

theorem out_g (X Z : Finset ℤ) (s : ℕ) {d : ℤ} (hd : d ∉ K X Z) : g X Z s d = 0 := by
  have he : R X Z d = 0 := by
    by_contra hn
    obtain ⟨a,ha⟩ := card_pos.mp (Nat.pos_of_ne_zero hn)
    exact hd (mem_union_right _ (mem_image.mpr ⟨(a,d-a),mem_product.mpr (mem_filter.mp ha),by simp⟩))
  simp [g,he]

theorem shift_poly (A S : Finset ℤ) (f : ℤ → ℂ) (a : ℤ) (t : T)
    (hf : ∀ j ∉ A, f j = 0) (hs : ∀ j ∈ A, j+a ∈ S) :
    (∑ j ∈ S, f (j-a) * fourier j t) = poly A f t * fourier a t := by
  have hi : Set.InjOn (fun j : ℤ => j+a) (A : Set ℤ) := fun _ _ _ _ he => add_right_cancel he
  have hsub : A.image (fun j => j+a) ⊆ S := image_subset_iff.mpr hs
  rw [← sum_subset hsub (by
    intro j _ hj
    have he : j-a ∉ A := fun hja => hj (mem_image.mpr ⟨j-a,hja,sub_add_cancel _ _⟩)
    rw [hf _ he,zero_mul]),sum_image hi,poly,sum_mul]
  exact sum_congr rfl fun j _ => by rw [add_sub_cancel_right,fourier_add,mul_assoc]

theorem shift_pair (X Z : Finset ℤ) (s : ℕ) (t : T) {a : ℤ} (ha : a ∈ X ∪ Z) :
    (∑ j ∈ J X Z, ((h X s (j-a) : ℂ) + g X Z s (j+a)) * fourier j t) =
      H X Z s t * fourier a t + D X Z s t * conj (fourier a t) := by
  have hh := shift_poly (K X Z) (J X Z) (fun d => (h X s d : ℂ)) a t
    (fun d hd => by simp only [out_h X Z s hd,Nat.cast_zero])
    (fun d hd => mem_union_right _ (mem_union_left _ (mem_image.mpr ⟨(d,a),mem_product.mpr ⟨hd,ha⟩,rfl⟩)))
  have hg := shift_poly (K X Z) (J X Z) (fun d => (g X Z s d : ℂ)) (-a) t
    (fun d hd => by simp only [out_g X Z s hd,Nat.cast_zero])
    (fun d hd => mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨(d,a),mem_product.mpr ⟨hd,ha⟩,sub_eq_add_neg _ _⟩)))
  simp only [sub_neg_eq_add,fourier_neg] at hg
  dsimp only at hh
  simp only [add_mul,sum_add_distrib,hh,hg,H,D]

theorem sum_pair (X Z A : Finset ℤ) (ha : A ⊆ X ∪ Z) (s : ℕ) (t : T) :
    (∑ j ∈ J X Z, (∑ a ∈ A, ((h X s (j-a) : ℂ) + g X Z s (j+a))) * fourier j t) =
      H X Z s t * chars A t + D X Z s t * conj (chars A t) := by
  simp only [sum_mul]
  rw [sum_comm]
  have he := sum_congr (s₁ := A) rfl (fun a h => shift_pair X Z s t (ha h))
  rw [he,sum_add_distrib,← mul_sum,← mul_sum,← map_sum]; rfl

theorem V_formula (X Z : Finset ℤ) (s : ℕ) (t : T) :
    V X Z s t = -(H X Z s t * U X Z t + D X Z s t * conj (U X Z t)) / (X.card : ℂ) := by
  simp only [V,poly,v,act,Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_sub,
    Complex.ofReal_sum,Complex.ofReal_add,Complex.ofReal_natCast,div_mul_eq_mul_div,
    neg_mul,sub_mul,← sum_div,sum_neg_distrib,sum_sub_distrib]
  rw [sum_pair X Z X subset_union_left,sum_pair X Z Z subset_union_right,U_chars,map_sub]
  ring

end PhaseRecovery.Clip
#print axioms PhaseRecovery.Clip.V_formula
#print axioms PhaseRecovery.Clip.U_l2
