import Pilot.PhaseRecovery.Outer
import Pilot.PhaseRecovery.SupportEnergy

open MeasureTheory AddCircle Finset
open scoped ComplexConjugate
noncomputable section
namespace PhaseRecovery.Level
open Torus Clip

def hR (X : Finset ℤ) (s : ℝ) (j : ℤ) : ℝ := if j = 0 then 0 else max ((C X j:ℝ)-s) 0

def gR (X Z : Finset ℤ) (s : ℝ) (j : ℤ) : ℝ := max ((R X Z j:ℝ)-2*s) 0

def valR (X Z : Finset ℤ) (s : ℝ) (j : ℤ) : ℝ :=
  -act X Z (fun a => hR X s (j-a)+gR X Z s (j+a)) / X.card

def HR (X Z : Finset ℤ) (s : ℝ) := poly (K X Z) (fun j => (hR X s j : ℂ))

def GR (X Z : Finset ℤ) (s : ℝ) := poly (K X Z) (fun j => (gR X Z s j : ℂ))

def VR (X Z : Finset ℤ) (s : ℝ) := poly (J X Z) (fun j => (valR X Z s j : ℂ))

def mass (X Z : Finset ℤ) (s : ℝ) := ∑ j ∈ K X Z, (hR X s j + gR X Z s j)

def normU (X Z : Finset ℤ) := l1 (U X Z)

def scale (X Z : Finset ℤ) := 1+Real.sqrt (W X Z).card * sigma X Z

def target (X Z : Finset ℤ) := (X.card:ℝ)^2/(3072*(normU X Z)^2*(scale X Z)^2*(W X Z).card)

def budget (X Z : Finset ℤ) := 3*(E X:ℝ)+X.card*(W X Z).card

theorem h_nonneg (X : Finset ℤ) (s : ℝ) (j : ℤ) : 0 ≤ hR X s j := by
  unfold hR; split <;> [exact le_rfl; exact le_max_right _ _]

theorem g_nonneg (X Z : Finset ℤ) (s : ℝ) (j : ℤ) : 0 ≤ gR X Z s j := le_max_right _ _

theorem mass_nonneg (X Z : Finset ℤ) (s : ℝ) : 0 ≤ mass X Z s :=
  sum_nonneg fun _ _ => add_nonneg (h_nonneg _ _ _) (g_nonneg _ _ _ _)

theorem h_upper (X : Finset ℤ) {s : ℝ} (hs : 1 ≤ s) (j : ℤ) : hR X s j ≤ (h X 1 j:ℝ) := by
  by_cases hj : j = 0
  · simp [hR,h,hj]
  rw [hR,if_neg hj,h,if_neg hj]
  apply max_le _ (Nat.cast_nonneg _)
  have he : (C X j:ℝ) ≤ ↑(C X j-1:ℕ)+1 := by exact_mod_cast (show C X j ≤ C X j-1+1 by omega)
  linarith

theorem g_upper (X Z : Finset ℤ) {s : ℝ} (hs : 1 ≤ s) (j : ℤ) : gR X Z s j ≤ (g X Z 1 j:ℝ) := by
  apply max_le _ (Nat.cast_nonneg _)
  have he : (R X Z j:ℝ) ≤ ↑(g X Z 1 j)+2 := by
    exact_mod_cast (show R X Z j ≤ g X Z 1 j + 2 by unfold g; omega)
  linarith

theorem out_hR (X Z : Finset ℤ) {s : ℝ} (hs : 1 ≤ s) {j : ℤ} (hj : j ∉ K X Z) : hR X s j = 0 := by
  exact le_antisymm ((h_upper X hs j).trans_eq (by rw [out_h X Z 1 hj,Nat.cast_zero])) (h_nonneg _ _ _)

theorem out_gR (X Z : Finset ℤ) {s : ℝ} (hs : 1 ≤ s) {j : ℤ} (hj : j ∉ K X Z) : gR X Z s j = 0 := by
  exact le_antisymm ((g_upper X Z hs j).trans_eq (by rw [out_g X Z 1 hj,Nat.cast_zero])) (g_nonneg _ _ _ _)

def residual (X Z : Finset ℤ) (s : ℝ) (j a : ℤ) :=
  (if j-a = 0 then 0 else min (C X (j-a):ℝ) s) + min (R X Z (j+a):ℝ) (2*s)

theorem split_real (X Z : Finset ℤ) (s : ℝ) (j a : ℤ) :
    (C X (j-a):ℝ) + R X Z (j+a) = hR X s (j-a) + gR X Z s (j+a) +
      (if a=j then (X.card:ℝ) else 0) + residual X Z s j a := by
  have he (x t : ℝ) : max (x-t) 0 + min x t = x := by
    rcases le_total x t with hh|hh
    · rw [max_eq_right (by linarith),min_eq_left hh,zero_add]
    · rw [max_eq_left (by linarith),min_eq_right hh,sub_add_cancel]
  unfold hR gR residual
  by_cases hj : a=j
  · subst a
    rw [sub_self,if_pos rfl,if_pos rfl,if_pos rfl,show C X 0 = X.card by
      unfold C; rw [filter_true_of_mem (fun a ha => by simpa using ha)]]
    linarith only [he (R X Z (j+j)) (2*s)]
  · rw [if_neg (sub_ne_zero.mpr (Ne.symm hj)),if_neg hj,if_neg (sub_ne_zero.mpr (Ne.symm hj))]
    linarith only [he (C X (j-a)) s,he (R X Z (j+a)) (2*s)]

theorem pointwise_real {X Z : Finset ℤ} (hc : C X = C Z) (hn : X.Nonempty)
    {s : ℝ} (hs : 1 ≤ s) (j : ℤ) : |valR X Z s j-u X Z j| ≤ 3*s*(W X Z).card / X.card := by
  have hn' : (0:ℝ) < X.card := by exact_mod_cast card_pos.mpr hn
  have hi : -act X Z (fun a => hR X s (j-a)+gR X Z s (j+a)) =
      X.card*u X Z j + act X Z (residual X Z s j) := by
    have h := coeff_identity X Z hc j
    unfold act at *
    simp only [split_real X Z s j,sum_add_distrib,sum_ite_eq'] at h
    unfold u
    rw [mul_sub,mul_ite,mul_ite,mul_zero,mul_one]
    simp only [sum_add_distrib]
    linarith only [h]
  have he : (Z \ X).card = (X \ Z).card := card_sdiff_comm (same_size hc).symm
  have hb := act_bound X Z (residual X Z s j) (3*s) (by
    intro a
    have hs0 : 0 ≤ s := by linarith
    unfold residual
    rw [abs_of_nonneg (add_nonneg (by split <;> positivity) (by positivity))]
    have h1 := min_le_right (C X (j-a):ℝ) s
    have h2 := min_le_right (R X Z (j+a):ℝ) (2*s)
    split <;> linarith)
  rw [he] at hb
  rw [valR,hi,add_div,mul_div_cancel_left₀ _ hn'.ne',add_sub_cancel_left,abs_div,abs_of_pos hn',W_card X Z hc]
  push_cast
  exact div_le_div_of_nonneg_right (hb.trans_eq (by ring)) hn'.le

theorem tails_real {X Z : Finset ℤ} (hc : C X = C Z) {s : ℝ} (hs : 1 ≤ s) :
    (l2 (HR X Z s) + l2 (GR X Z s)) / X.card ≤ sigma X Z := by
  have h1 : l2 (HR X Z s) ≤ l2 (Clip.H X Z 1) := by
    rw [HR,Clip.H,l2_poly,l2_poly]
    apply Real.sqrt_le_sqrt
    refine sum_le_sum fun j _ => ?_
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (h_nonneg _ _ _),Complex.norm_natCast]
    exact pow_le_pow_left₀ (h_nonneg _ _ _) (h_upper _ hs _) _
  have h2 : l2 (GR X Z s) ≤ l2 (D X Z 1) := by
    rw [GR,D,l2_poly,l2_poly]
    apply Real.sqrt_le_sqrt
    refine sum_le_sum fun j _ => ?_
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (g_nonneg _ _ _ _),Complex.norm_natCast]
    exact pow_le_pow_left₀ (g_nonneg _ _ _ _) (g_upper _ _ hs _) _
  exact (div_le_div_of_nonneg_right (add_le_add h1 h2) (by positivity)).trans (tails X Z hc 1 le_rfl)

theorem level_shift (X Z : Finset ℤ) {s : ℝ} (hs : 1 ≤ s) (t : T) {a : ℤ} (ha : a ∈ X ∪ Z) :
    (∑ j ∈ J X Z, ((hR X s (j-a) : ℂ) + gR X Z s (j+a)) * fourier j t) =
      HR X Z s t * fourier a t + GR X Z s t * conj (fourier a t) := by
  have hh := shift_poly (K X Z) (J X Z) (fun d => (hR X s d : ℂ)) a t
    (fun d hd => by simp only [out_hR X Z hs hd,Complex.ofReal_zero])
    (fun d hd => mem_union_right _ (mem_union_left _ (mem_image.mpr ⟨(d,a),mem_product.mpr ⟨hd,ha⟩,rfl⟩)))
  have hg := shift_poly (K X Z) (J X Z) (fun d => (gR X Z s d : ℂ)) (-a) t
    (fun d hd => by simp only [out_gR X Z hs hd,Complex.ofReal_zero])
    (fun d hd => mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨(d,a),mem_product.mpr ⟨hd,ha⟩,sub_eq_add_neg _ _⟩)))
  simp only [sub_neg_eq_add,fourier_neg] at hg
  dsimp only at hh
  simp only [add_mul,sum_add_distrib,hh,hg,HR,GR]

theorem level_sum (X Z A : Finset ℤ) (ha : A ⊆ X ∪ Z) {s : ℝ} (hs : 1 ≤ s) (t : T) :
    (∑ j ∈ J X Z, (∑ a ∈ A, ((hR X s (j-a) : ℂ) + gR X Z s (j+a))) * fourier j t) =
      HR X Z s t * chars A t + GR X Z s t * conj (chars A t) := by
  simp only [sum_mul]
  rw [sum_comm]
  have he := sum_congr (s₁ := A) rfl (fun a h => level_shift X Z hs t (ha h))
  rw [he,sum_add_distrib,← mul_sum,← mul_sum,← map_sum]; rfl

theorem level_formula (X Z : Finset ℤ) {s : ℝ} (hs : 1 ≤ s) (t : T) :
    VR X Z s t = -(HR X Z s t * U X Z t + GR X Z s t * conj (U X Z t)) / (X.card : ℂ) := by
  simp only [VR,poly,valR,act,Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_sub,
    Complex.ofReal_sum,Complex.ofReal_add,Complex.ofReal_natCast,div_mul_eq_mul_div,
    neg_mul,sub_mul,← sum_div,sum_neg_distrib,sum_sub_distrib]
  rw [level_sum X Z X subset_union_left hs,level_sum X Z Z subset_union_right hs,U_chars,map_sub]
  ring

theorem multiplier {X Z : Finset ℤ} (hc : C X = C Z) {s : ℝ} (hs : 1 ≤ s)
    {D : T → ℂ} (hd : Continuous D) :
    l1 (fun x => D x*VR X Z s x) ≤ sigma X Z * l2 (fun t => D t*U X Z t) := by
  have hu : Continuous (U X Z) := continuous_poly _ _
  have hu' : Continuous (fun x => conj (U X Z x)) := continuous_star.comp hu
  have he : l2 (fun t => D t*conj (U X Z t)) = l2 (fun t => D t*U X Z t) := by
    simp only [l2,norm_mul,Complex.norm_conj]
  have hh : Continuous (HR X Z s) := continuous_poly _ _
  have hg : Continuous (GR X Z s) := continuous_poly _ _
  have hf : (fun x => D x*VR X Z s x) = fun x =>
      -(HR X Z s x * (D x * U X Z x) + GR X Z s x * (D x * conj (U X Z x))) / (X.card:ℂ) := by
    funext x
    rw [level_formula X Z hs]
    ring
  rw [hf,l1_div]
  refine (div_le_div_of_nonneg_right ((l1_triangle (hh.mul (hd.mul hu)) (hg.mul (hd.mul hu'))).trans
    (add_le_add (l1_mul hh (hd.mul hu)) (l1_mul hg (hd.mul hu')))) (Nat.cast_nonneg X.card)).trans ?_
  rw [he,← add_mul,mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (tails_real hc hs) (l2_nonneg _)

end PhaseRecovery.Level
#print axioms PhaseRecovery.Level.pointwise_real
#print axioms PhaseRecovery.Level.tails_real
#print axioms PhaseRecovery.Level.level_formula
#print axioms PhaseRecovery.Level.multiplier
