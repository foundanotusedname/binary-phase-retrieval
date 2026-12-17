import Pilot.PhaseRecovery.ClipNorm
import Mathlib.Analysis.Fourier.AddCircleMulti

open MeasureTheory AddCircle Finset UnitAddTorus
open scoped ComplexConjugate
noncomputable section
namespace PhaseRecovery.GridClip
open PhaseRecovery.Clip
variable {d : ℕ}
local notation "T" => UnitAddTorus (Fin d)

def poly (S : Finset (Fin d → ℤ)) (a : (Fin d → ℤ) → ℂ) (t : T) : ℂ := ∑ j ∈ S, a j * mFourier j t

theorem char_norm (j : (Fin d → ℤ)) (t : T) : ‖mFourier j t‖ = 1 := by
  simp only [mFourier, ContinuousMap.coe_mk, norm_prod, PhaseRecovery.Torus.char_norm, Finset.prod_const_one]

theorem char_integral (j : (Fin d → ℤ)) : (∫ t : T, mFourier j t) = if j = 0 then 1 else 0 := by
  rw [mFourier, ContinuousMap.coe_mk, MeasureTheory.integral_fintype_prod_eq_prod]
  by_cases hj : j = 0
  · subst j
    simp only [Pi.zero_apply, Torus.char_integral, if_true, Finset.prod_const_one]
  rw [if_neg hj]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hj
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  exact (Torus.char_integral (j i)).trans (if_neg hi)

theorem continuous_poly (S : Finset (Fin d → ℤ)) (a : (Fin d → ℤ) → ℂ) : Continuous (poly S a) := by
  unfold poly
  exact continuous_finset_sum _ fun j _ => continuous_const.mul (mFourier j).continuous

theorem coeff (S : Finset (Fin d → ℤ)) (a : (Fin d → ℤ) → ℂ) (k : (Fin d → ℤ)) :
    (∫ t : T, poly S a t * mFourier (-k) t) = if k ∈ S then a k else 0 := by
  simp only [poly,sum_mul,mul_assoc,← mFourier_add]
  rw [integral_finset_sum _ (fun j _ => (continuous_const.mul (mFourier (j + -k)).continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  simp only [integral_const_mul,char_integral,← sub_eq_add_neg,sub_eq_zero,mul_ite,mul_one,mul_zero,sum_ite_eq']

theorem integral_pair (S : Finset (Fin d → ℤ)) (a b : (Fin d → ℤ) → ℂ) :
    (∫ t : T, poly S a t * conj (poly S b t)) = ∑ k ∈ S, a k * conj (b k) := by
  have he (t : T) : poly S a t * conj (poly S b t) =
      ∑ k ∈ S, poly S a t * mFourier (-k) t * conj (b k) := by
    unfold poly
    rw [map_sum,mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [map_mul, mFourier_neg]; ring
  simp_rw [he]
  rw [integral_finset_sum _ (fun k _ => (((continuous_poly S a).mul (mFourier (-k)).continuous).mul continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  exact sum_congr rfl fun k hk => by rw [integral_mul_const,coeff,if_pos hk]

theorem parseval (S : Finset (Fin d → ℤ)) (a : (Fin d → ℤ) → ℂ) :
    (∫ t : T, ‖poly S a t‖ ^ 2) = ∑ k ∈ S, ‖a k‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal,Complex.ofReal_sum]
  simpa only [Complex.mul_conj,Complex.normSq_eq_norm_sq] using integral_pair S a a

def l1 (f : T → ℂ) : ℝ := ∫ x, ‖f x‖

def l2 (f : T → ℂ) : ℝ := Real.sqrt (∫ x, ‖f x‖ ^ 2)

theorem cauchy {f g : T → ℂ} (hf : Continuous f) (hg : Continuous g) :
    (∫ t, ‖f t‖ * ‖g t‖) ≤ l2 f * l2 g := by
  have ht := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := (volume : Measure T))
    (f := fun t => ‖f t‖) (g := fun t => ‖g t‖) Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall fun _ => norm_nonneg _) (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    (hf.norm.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hg.norm.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  simpa only [l2,Real.sqrt_eq_rpow,Real.rpow_two] using ht

theorem l2_sq (f : T → ℂ) : (l2 f)^2 = ∫ x, ‖f x‖^2 :=
  Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

theorem l2_poly (S : Finset (Fin d → ℤ)) (a : (Fin d → ℤ) → ℂ) :
    l2 (poly S a) = Real.sqrt (∑ k ∈ S, ‖a k‖ ^ 2) := by rw [l2,parseval]

theorem l1_triangle {f g : T → ℂ} (hf : Continuous f) (hg : Continuous g) :
    l1 (fun x => f x + g x) ≤ l1 f + l1 g := by
  have fi : Integrable (fun x => ‖f x‖) := hf.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have gi : Integrable (fun x => ‖g x‖) := hg.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold l1
  rw [← integral_add fi gi]
  exact integral_mono ((hf.add hg).norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) (fi.add gi) (fun x => norm_add_le _ _)

theorem l2_triangle {f g : T → ℂ} (hf : Continuous f) (hg : Continuous g) :
    l2 (fun x => f x + g x) ≤ l2 f + l2 g := by
  have hi {q : T → ℝ} (hq : Continuous q) : Integrable q :=
    hq.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  apply (sq_le_sq₀ (show 0 ≤ l2 (fun x => f x + g x) from Real.sqrt_nonneg _) (show 0 ≤ l2 f + l2 g from add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
  rw [
    l2_sq,add_sq,l2_sq,l2_sq]
  calc
    _ ≤ ∫ x, (‖f x‖^2 + 2*(‖f x‖*‖g x‖) + ‖g x‖^2) := by
      apply integral_mono (hi ((hf.add hg).norm.pow 2)) (hi (((hf.norm.pow 2).add
        (continuous_const.mul (hf.norm.mul hg.norm))).add (hg.norm.pow 2)))
      intro x
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (f x) (g x)) 2).trans_eq (by ring)
    _ ≤ _ := by
      have h1 := hi (hf.norm.pow 2)
      have h2 := hi (hg.norm.pow 2)
      have h3 := hi ((continuous_const (y := (2:ℝ))).mul (hf.norm.mul hg.norm))
      have h13 : Integrable (fun x => ‖f x‖^2 + 2*(‖f x‖*‖g x‖)) := h1.add h3
      rw [integral_add h13 h2,integral_add h1 h3,integral_const_mul]
      linarith only [cauchy hf hg]

def W (X Z : Finset (Fin d → ℤ)) : Finset (Fin d → ℤ) := (X \ Z) ∪ (Z \ X)

def K (X Z : Finset (Fin d → ℤ)) : Finset (Fin d → ℤ) := supp X ∪ ((X ×ˢ Z).image (fun p => p.1+p.2))

def J (X Z : Finset (Fin d → ℤ)) : Finset (Fin d → ℤ) :=
  let A := X ∪ Z
  let D := (K X Z) ×ˢ A
  A ∪ ((D.image (fun p => p.1+p.2)) ∪ (D.image (fun p => p.1-p.2)))

def U (X Z : Finset (Fin d → ℤ)) := poly (J X Z) (fun j => (u X Z j : ℂ))
def V (X Z : Finset (Fin d → ℤ)) (s : ℕ) := poly (J X Z) (fun j => (v X Z s j : ℂ))
def H (X Z : Finset (Fin d → ℤ)) (s : ℕ) := poly (K X Z) (fun j => (h X s j : ℂ))
def D (X Z : Finset (Fin d → ℤ)) (s : ℕ) := poly (K X Z) (fun j => (g X Z s j : ℂ))
def chars (A : Finset (Fin d → ℤ)) (t : T) : ℂ := ∑ j ∈ A, mFourier j t

theorem W_card (X Z : Finset (Fin d → ℤ)) (hc : C X = C Z) : (W X Z).card = 2*(X \ Z).card := by
  have hd : Disjoint (X \ Z) (Z \ X) := disjoint_left.mpr fun j hj hj' =>
    (mem_sdiff.mp hj).2 (mem_sdiff.mp hj').1
  rw [W,card_union_of_disjoint hd,card_sdiff_comm (same_size hc).symm,two_mul]

theorem W_sub (X Z : Finset (Fin d → ℤ)) : W X Z ⊆ J X Z := by
  intro j hj
  apply mem_union_left
  rcases mem_union.mp hj with hp|hp
  · exact mem_union_left _ (mem_sdiff.mp hp).1
  · exact mem_union_right _ (mem_sdiff.mp hp).1

theorem u_sq (X Z : Finset (Fin d → ℤ)) (j : (Fin d → ℤ)) :
    (u X Z j : ℂ)^2 = if j ∈ W X Z then 1 else 0 := by
  by_cases hx : j ∈ X <;> by_cases hz : j ∈ Z <;> norm_num [u,W,hx,hz]

theorem u_norm (X Z : Finset (Fin d → ℤ)) (j : (Fin d → ℤ)) :
    ‖(u X Z j : ℂ)‖ = if j ∈ W X Z then 1 else 0 := by
  by_cases hx : j ∈ X <;> by_cases hz : j ∈ Z <;> norm_num [u,W,hx,hz]

theorem indicator_sum {A S : Finset (Fin d → ℤ)} (hA : A ⊆ S) (t : T) :
    (∑ j ∈ S, (if j ∈ A then (1:ℂ) else 0) * mFourier j t) = chars A t := by
  simp only [ite_mul,one_mul,zero_mul,← sum_filter]
  rw [show S.filter (fun j => j ∈ A) = A from filter_mem_eq_inter.trans (inter_eq_right.mpr hA)]
  rfl

theorem u_poly_sq (X Z : Finset (Fin d → ℤ)) :
    poly (J X Z) (fun j => (u X Z j : ℂ)^2) = chars (W X Z) := by
  funext t
  simp only [poly,u_sq]
  exact indicator_sum (W_sub X Z) t

theorem U_chars (X Z : Finset (Fin d → ℤ)) (t : T) : U X Z t = chars X t - chars Z t := by
  have hx : X ⊆ J X Z := subset_union_left.trans subset_union_left
  have hz : Z ⊆ J X Z := subset_union_right.trans subset_union_left
  simp only [U,poly,u,Complex.ofReal_sub,apply_ite Complex.ofReal,Complex.ofReal_one,Complex.ofReal_zero,
    sub_mul,sum_sub_distrib,indicator_sum hx,indicator_sum hz]

theorem u_mass (X Z : Finset (Fin d → ℤ)) : (∑ j ∈ J X Z, ‖(u X Z j : ℂ)‖) = (W X Z).card := by
  simp only [u_norm,← sum_filter]
  have he : (J X Z).filter (fun j => j ∈ W X Z) = W X Z := by
    ext j; rw [mem_filter,and_iff_right_of_imp (fun hj => W_sub X Z hj)]
  rw [he,sum_const,nsmul_eq_mul,mul_one]

theorem U_bound (X Z : Finset (Fin d → ℤ)) (t : T) : ‖U X Z t‖ ≤ (W X Z).card := by
  refine (norm_sum_le _ _).trans_eq ?_
  simp only [norm_mul,char_norm,mul_one,u_mass]

theorem U_l2 (X Z : Finset (Fin d → ℤ)) : l2 (U X Z) = Real.sqrt (W X Z).card := by
  unfold U
  rw [l2_poly]
  congr 1
  rw [← u_mass]
  exact sum_congr rfl fun j _ => by rw [u_norm]; split <;> norm_num

theorem out_h (X Z : Finset (Fin d → ℤ)) (s : ℕ) {d : (Fin d → ℤ)} (hd : d ∉ K X Z) : h X s d = 0 := by
  have he : C X d = 0 := by
    by_contra hn
    obtain ⟨a,ha⟩ := card_pos.mp (Nat.pos_of_ne_zero hn)
    obtain ⟨ha,hb⟩ := mem_filter.mp ha
    exact hd (mem_union_left _ (mem_image.mpr ⟨(a,a+d),mem_product.mpr ⟨ha,hb⟩,by simp⟩))
  simp [h,he]

theorem out_g (X Z : Finset (Fin d → ℤ)) (s : ℕ) {d : (Fin d → ℤ)} (hd : d ∉ K X Z) : g X Z s d = 0 := by
  have he : R X Z d = 0 := by
    by_contra hn
    obtain ⟨a,ha⟩ := card_pos.mp (Nat.pos_of_ne_zero hn)
    exact hd (mem_union_right _ (mem_image.mpr ⟨(a,d-a),mem_product.mpr (mem_filter.mp ha),by simp⟩))
  simp [g,he]

theorem shift_poly (A S : Finset (Fin d → ℤ)) (f : (Fin d → ℤ) → ℂ) (a : (Fin d → ℤ)) (t : T)
    (hf : ∀ j ∉ A, f j = 0) (hs : ∀ j ∈ A, j+a ∈ S) :
    (∑ j ∈ S, f (j-a) * mFourier j t) = poly A f t * mFourier a t := by
  have hi : Set.InjOn (fun j : (Fin d → ℤ) => j+a) (A : Set (Fin d → ℤ)) := fun _ _ _ _ he => add_right_cancel he
  have hsub : A.image (fun j => j+a) ⊆ S := image_subset_iff.mpr hs
  rw [← sum_subset hsub (by
    intro j _ hj
    have he : j-a ∉ A := fun hja => hj (mem_image.mpr ⟨j-a,hja,sub_add_cancel _ _⟩)
    rw [hf _ he,zero_mul]),sum_image hi,poly,sum_mul]
  exact sum_congr rfl fun j _ => by rw [add_sub_cancel_right,mFourier_add,mul_assoc]

theorem shift_pair (X Z : Finset (Fin d → ℤ)) (s : ℕ) (t : T) {a : (Fin d → ℤ)} (ha : a ∈ X ∪ Z) :
    (∑ j ∈ J X Z, ((h X s (j-a) : ℂ) + g X Z s (j+a)) * mFourier j t) =
      H X Z s t * mFourier a t + D X Z s t * conj (mFourier a t) := by
  have hh := shift_poly (K X Z) (J X Z) (fun d => (h X s d : ℂ)) a t
    (fun d hd => by simp only [out_h X Z s hd,Nat.cast_zero])
    (fun d hd => mem_union_right _ (mem_union_left _ (mem_image.mpr ⟨(d,a),mem_product.mpr ⟨hd,ha⟩,rfl⟩)))
  have hg := shift_poly (K X Z) (J X Z) (fun d => (g X Z s d : ℂ)) (-a) t
    (fun d hd => by simp only [out_g X Z s hd,Nat.cast_zero])
    (fun d hd => mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨(d,a),mem_product.mpr ⟨hd,ha⟩,sub_eq_add_neg _ _⟩)))
  simp only [sub_neg_eq_add,mFourier_neg] at hg
  dsimp only at hh
  simp only [add_mul,sum_add_distrib,hh,hg,H,D]

theorem sum_pair (X Z A : Finset (Fin d → ℤ)) (ha : A ⊆ X ∪ Z) (s : ℕ) (t : T) :
    (∑ j ∈ J X Z, (∑ a ∈ A, ((h X s (j-a) : ℂ) + g X Z s (j+a))) * mFourier j t) =
      H X Z s t * chars A t + D X Z s t * conj (chars A t) := by
  simp only [sum_mul]
  rw [sum_comm]
  have he := sum_congr (s₁ := A) rfl (fun a h => shift_pair X Z s t (ha h))
  rw [he,sum_add_distrib,← mul_sum,← mul_sum,← map_sum]; rfl

theorem V_formula (X Z : Finset (Fin d → ℤ)) (s : ℕ) (t : T) :
    V X Z s t = -(H X Z s t * U X Z t + D X Z s t * conj (U X Z t)) / (X.card : ℂ) := by
  simp only [V,poly,v,act,Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_sub,
    Complex.ofReal_sum,Complex.ofReal_add,Complex.ofReal_natCast,div_mul_eq_mul_div,
    neg_mul,sub_mul,← sum_div,sum_neg_distrib,sum_sub_distrib]
  rw [sum_pair X Z X subset_union_left,sum_pair X Z Z subset_union_right,U_chars,map_sub]
  ring

theorem l2_nonneg (f : T → ℂ) : 0 ≤ l2 f := Real.sqrt_nonneg _

theorem l1_nonneg (f : T → ℂ) : 0 ≤ l1 f := integral_nonneg fun _ => norm_nonneg _

theorem l1_mul {f g : T → ℂ} (hf : Continuous f) (hg : Continuous g) :
    l1 (fun x => f x*g x) ≤ l2 f*l2 g := by
  simpa only [l1,norm_mul] using cauchy hf hg

theorem l2_mul {f g : T → ℂ} {b : ℝ} (hf : Continuous f) (hg : Continuous g)
    (hb : 0 ≤ b) (he : ∀ x, ‖g x‖ ≤ b) : l2 (fun x => f x*g x) ≤ l2 f*b := by
  apply (sq_le_sq₀ (l2_nonneg _) (mul_nonneg (l2_nonneg _) hb)).mp
  rw [mul_pow,l2_sq,l2_sq,← integral_mul_const]
  apply integral_mono (((hf.mul hg).norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (((hf.norm.pow 2).mul continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  intro x
  simp only [norm_mul,mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (he x) 2) (sq_nonneg _)

theorem l1_div (f : T → ℂ) (n : ℕ) : l1 (fun x => -f x / (n:ℂ)) = l1 f / n := by
  simp only [l1,norm_div,norm_neg,Complex.norm_natCast,integral_div]

theorem l2_div (f : T → ℂ) (n : ℕ) : l2 (fun x => -f x / (n:ℂ)) = l2 f / n := by
  simp only [l2,norm_div,norm_neg,Complex.norm_natCast,div_pow,integral_div]
  rw [Real.sqrt_div (integral_nonneg fun _ => sq_nonneg _),Real.sqrt_sq (by positivity)]

theorem l2_conj (f : T → ℂ) : l2 (fun x => conj (f x)) = l2 f := by
  simp only [l2,Complex.norm_conj]

theorem l2_nat_le (A : Finset (Fin d → ℤ)) (a : (Fin d → ℤ) → ℕ) {L : ℕ} (he : (∑ j ∈ A, a j^2) ≤ L) :
    l2 (poly A (fun j => (a j : ℂ))) ≤ Real.sqrt L := by
  rw [l2_poly]
  apply Real.sqrt_le_sqrt
  simp only [Complex.norm_natCast]
  exact_mod_cast he

def sigma (X Z : Finset (Fin d → ℤ)) : ℝ :=
  (Real.sqrt (E X) + Real.sqrt (E X + (X.card : ℝ)*(W X Z).card)) / X.card

def eta (X Z : Finset (Fin d → ℤ)) : ℝ := 3*(W X Z).card / (X.card : ℝ)

theorem tails (X Z : Finset (Fin d → ℤ)) (hc : C X = C Z) (s : ℕ) (hs : 1 ≤ s) :
    (l2 (H X Z s) + l2 (D X Z s)) / X.card ≤ sigma X Z := by
  obtain ⟨hh,hg⟩ := clip_square_bounds X Z (K X Z) hc
  have h1 : l2 (H X Z s) ≤ Real.sqrt (E X) := by
    apply l2_nat_le (K X Z) (h X s)
    refine le_trans (sum_le_sum fun j _ => Nat.pow_le_pow_left ?_ 2) hh
    unfold h; split <;> omega
  have h2 : l2 (D X Z s) ≤ Real.sqrt (↑(E X + X.card*(2*(X \ Z).card) : ℕ)) := by
    apply l2_nat_le (K X Z) (g X Z s)
    refine le_trans (sum_le_sum fun j _ => Nat.pow_le_pow_left ?_ 2) hg
    unfold g; omega
  unfold sigma
  rw [W_card X Z hc]
  push_cast at h2 ⊢
  exact div_le_div_of_nonneg_right (add_le_add h1 h2) (by positivity)

theorem V_bounds (X Z : Finset (Fin d → ℤ)) (hc : C X = C Z) (s : ℕ) (hs : 1 ≤ s) :
    l1 (V X Z s) ≤ Real.sqrt (W X Z).card * sigma X Z ∧
    l2 (V X Z s) ≤ (W X Z).card * sigma X Z := by
  have hu : Continuous (U X Z) := continuous_poly _ _
  have hu' : Continuous (fun x => conj (U X Z x)) := continuous_star.comp hu
  have hh : Continuous (H X Z s) := continuous_poly _ _
  have hg : Continuous (D X Z s) := continuous_poly _ _
  have hb (x : T) : ‖conj (U X Z x)‖ ≤ (W X Z).card := by rw [Complex.norm_conj]; exact U_bound X Z x
  have hv : V X Z s = fun x => -(H X Z s x * U X Z x + D X Z s x * conj (U X Z x)) / (X.card:ℂ) :=
    funext (V_formula X Z s)
  rw [hv,l1_div,l2_div]
  constructor
  · refine le_trans (div_le_div_of_nonneg_right ((l1_triangle (hh.mul hu) (hg.mul hu')).trans
      (add_le_add (l1_mul hh hu) (l1_mul hg hu'))) (Nat.cast_nonneg X.card)) ?_
    rw [l2_conj,U_l2,← add_mul,mul_comm, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (tails X Z hc s hs) (Real.sqrt_nonneg _)
  · refine le_trans (div_le_div_of_nonneg_right ((l2_triangle (hh.mul hu) (hg.mul hu')).trans
      (add_le_add (l2_mul hh hu (by positivity) (U_bound X Z)) (l2_mul hg hu' (by positivity) hb)))
      (Nat.cast_nonneg X.card)) ?_
    rw [← add_mul,mul_comm,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (tails X Z hc s hs) (by positivity)

theorem truncation (X Z : Finset (Fin d → ℤ)) (hc : C X = C Z) (hn : X.Nonempty) :
    (∀ j, j ∉ K X Z → h X 1 j = 0 ∧ g X Z 1 j = 0) ∧
    (∑ j ∈ K X Z, h X 1 j ^ 2) ≤ E X ∧
    (∑ j ∈ K X Z, g X Z 1 j ^ 2) ≤ E X + X.card * (W X Z).card ∧
    (∀ j, |v X Z 1 j - u X Z j| ≤ eta X Z) ∧
    (∀ t, V X Z 1 t = -(H X Z 1 t * U X Z t + D X Z 1 t * conj (U X Z t)) / (X.card:ℂ)) ∧
    l1 (V X Z 1) ≤ Real.sqrt (W X Z).card * sigma X Z ∧
    l2 (V X Z 1) ≤ (W X Z).card * sigma X Z := by
  obtain ⟨hh,hg⟩ := clip_square_bounds X Z (K X Z) hc
  refine ⟨fun _ hj => ⟨out_h X Z 1 hj,out_g X Z 1 hj⟩, ?_, ?_, ?_,
    V_formula X Z 1, V_bounds X Z hc 1 le_rfl⟩
  · simpa only [h,ite_pow,zero_pow (by decide : (2:ℕ) ≠ 0)] using hh
  · simpa only [g,mul_one,W_card X Z hc] using hg
  · intro j
    simpa only [eta,W_card X Z hc,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,mul_one] using
      pointwise X Z hc hn 1 j

end PhaseRecovery.GridClip
#print axioms PhaseRecovery.GridClip.truncation
