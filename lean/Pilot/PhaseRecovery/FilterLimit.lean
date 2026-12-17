import Pilot.PhaseRecovery.DifferenceFilter
import Pilot.PhaseRecovery.Distance
import Mathlib.Analysis.Asymptotics.Defs

open Finset Filter Asymptotics
noncomputable section
namespace PhaseRecovery.Laurent

theorem Lstar_bound (X : Finset ℤ) : Lstar X ≤ 1 + Real.sqrt (E X) := by
  let m := ((supp X).erase 0).sup (C X)
  have h : m ≤ 1 + Nat.sqrt (E X) := by
    apply Finset.sup_le
    intro i hi
    have hn := (mem_erase.mp hi).1
    have he := Distance.diff_excess_sq X {i} 0 (by simp [Ne.symm hn])
    simp only [sum_singleton,sub_zero] at he
    have h1 : C X i - 1 ≤ Nat.sqrt (E X) := Nat.le_sqrt.mpr (by simpa only [sq] using he)
    omega
  have hs : (Nat.sqrt (E X):ℝ) ≤ Real.sqrt (E X) := by
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast (show (Nat.sqrt (E X))^2 ≤ E X by rw [sq]; exact Nat.sqrt_le _)
  exact le_trans (show Lstar X ≤ 1 + (Nat.sqrt (E X):ℝ) by change (m:ℝ) ≤ _; exact_mod_cast h)
    (add_le_add le_rfl hs)

theorem Lstar_small (X : Finset ℤ) (h d : ℝ) (hh : 1 ≤ h) (hd : 0 < d)
    (hn : 0 < (X.card:ℝ)) (hu : h ≤ d*X.card) (hm : h^3*M X ≤ d^2*(X.card:ℝ)^3) :
    Lstar X*h ≤ 2*d*X.card := by
  have hp : 0 < h := by linarith
  have he : (X.card:ℝ)*E X ≤ M X := by exact_mod_cast nE_le_M X
  have hs : (Real.sqrt (E X)*h)^2 ≤ (d*X.card)^2 := by
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
    apply le_of_mul_le_mul_left _ hn
    have h2 : h^2 ≤ h^3 := pow_le_pow_right₀ hh (by decide)
    linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg h),mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (α := ℝ) (M X)),hm]
  have ha := (sq_le_sq₀ (by positivity : 0 ≤ Real.sqrt (E X)*h) (by positivity : 0 ≤ d*X.card)).mp hs
  linarith only [mul_le_mul_of_nonneg_right (Lstar_bound X) hp.le,hu,ha]

theorem wt_integral (H : Poly) (hh : H ≠ 0) : 1 ≤ wt H ∧ wt H ≤ en H := by
  have h (i : ℤ) (hi : i ∈ H.support) : 1 ≤ |(H i:ℝ)| := by
    rw [← Int.cast_abs]
    have h' := abs_pos.mpr (Finsupp.mem_support_iff.mp hi)
    exact_mod_cast (show 1 ≤ |H i| by omega)
  constructor
  · obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr hh
    exact (h i hi).trans (single_le_sum (f := fun j => |(H j:ℝ)|) (fun _ _ => abs_nonneg _) hi)
  · unfold wt en mass
    refine sum_le_sum fun i hi => ?_
    change |(H i:ℝ)| ≤ (H i:ℝ)^2
    rw [← sq_abs]
    rw [sq]; exact le_mul_of_one_le_right (abs_nonneg _) (h i hi)

theorem power_loss (r : ℝ) (_hr : 0 ≤ r) : 1-3*r ≤ (max (1-r) 0)^3 := by
  rcases le_total r 1 with h|h
  · rw [max_eq_left (by linarith)]
    linarith only [mul_nonneg (sq_nonneg r) (show 0 ≤ 3-r by linarith)]
  · rw [max_eq_right (by linarith)]; norm_num; linarith

theorem scale_loss (n r y : ℝ) (hn : 0 ≤ n) (hr : 0 ≤ r) (hy : n*(1-r) ≤ y) :
    (1-3*r)*n^3 ≤ (max y 0)^3 := by
  refine (mul_le_mul_of_nonneg_right (power_loss r hr) (pow_nonneg hn 3)).trans ?_
  rw [mul_comm _ (n^3),← mul_pow,mul_max_of_nonneg _ _ hn,mul_zero]
  exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max hy le_rfl) _

theorem filter_scale {ι : Type*} (X : Finset ℤ) (H : Poly) (I : Finset ι) (P : ι → Poly)
    (hz : H*binary X = ∏ i ∈ I, P i) (hh : H ≠ 0) (d : ℝ) (hd : 0 < d) (hd1 : d ≤ 1)
    (hn : 0 < (X.card:ℝ)) (hu : wt H ≤ d*X.card)
    (hm : wt H^3*M X ≤ d^2*(X.card:ℝ)^3) :
    (1-34*d)*(X.card:ℝ)^3 ≤ 12^8*wt H^21 * ∏ i ∈ I, omega (P i).support.card := by
  obtain ⟨ha,hb⟩ := wt_integral H hh
  have h0 : 0 < wt H := by linarith
  have hl := Lstar_small X (wt H) d ha hd hn hu hm
  have hL : 0 ≤ Lstar X := Nat.cast_nonneg _
  have h1 : (X.card:ℝ)*wt H*(1-2*d) ≤ (X.card:ℝ)*en H-Lstar X*(wt H^2-en H) := by
    linarith only [mul_le_mul_of_nonneg_right hl h0.le,mul_le_mul_of_nonneg_left hb hn.le,
      mul_nonneg hL (en_nonneg H)]
  have h2 := (scale_loss _ _ _ (by positivity) (by positivity) h1).trans (theorem_B6 X H I P hz)
  apply le_of_mul_le_mul_right _ (pow_pos h0 3)
  have h3 := mul_le_mul_of_nonneg_left hm (show 0 ≤ wt H^3 by positivity)
  have h4 := mul_le_mul_of_nonneg_right (show d^2 ≤ d by nlinarith) (show 0 ≤ (X.card:ℝ)^3*wt H^3 by positivity)
  linarith only [h2,h3,h4]

theorem two_scale (X : Finset ℤ) (d : ℝ) (hd : 0 < d) (hd1 : d ≤ 1/200)
    (hu : 1 ≤ d^2*X.card) (hm : (M X:ℝ) ≤ d^2*(X.card:ℝ)^3)
    (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (1/36-10*d)*(X.card:ℝ)^3 ≤ (keys 9 ((two a b*binary X)^3)).card := by
  let n : ℝ := X.card
  have hn : 0 < n := pos_of_mul_pos_right (show 0 < d^2*n by linarith only [hu]) (sq_nonneg _)
  have hu' : 1 ≤ d*(X.card:ℝ) := hu.trans (mul_le_mul_of_nonneg_right (by nlinarith) hn.le)
  have hL := Lstar_small X 1 d le_rfl hd hn hu' (by simpa using hm)
  let K : ℝ := (keys 9 ((two a b*binary X)^3)).card
  have h0 : 0 ≤ K := Nat.cast_nonneg _
  have hsmall : Real.sqrt (25*n^2+7*M X) ≤ 6*d*Real.sqrt (n^3) := by
    rw [Real.sqrt_le_iff,mul_pow,Real.sq_sqrt (by positivity)]
    refine ⟨by positivity,?_⟩
    have hnx : 1 ≤ d^2*n := hu
    have hm' : (M X:ℝ) ≤ d^2*n^3 := hm
    linarith only [mul_le_mul_of_nonneg_right hnx (sq_nonneg n),hm',sq_nonneg n]
  have hlarge : (1-18*d)*Real.sqrt (n^3) ≤ Real.sqrt ((max (n-3*Lstar X) 0)^3) := by
    have h' : n*(1-6*d) ≤ n-3*Lstar X := by unfold n; linarith only [hL]
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    refine le_trans ?_ (scale_loss n (6*d) _ hn.le (by positivity) h')
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  have h := (two_lower (3*a) (3*b) (by omega) (by omega) X).trans (two_upper a b X)
  rw [mark_eq] at h
  have h' : (1-174*d)*Real.sqrt (n^3) ≤ 6*Real.sqrt K := by
    unfold n K at *
    linarith only [h,hsmall,hlarge]
  have hsq := pow_le_pow_left₀ (mul_nonneg (by linarith : 0 ≤ 1-174*d) (Real.sqrt_nonneg _)) h' 2
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt h0] at hsq
  change (1/36-10*d)*n^3 ≤ K
  linarith only [hsq,mul_nonneg (show 0 ≤ (1-174*d)^2-36*(1/36-10*d) by nlinarith) (show 0 ≤ n^3 by positivity)]

variable {α : Type*} {l : Filter α}

theorem eventual_B5 (X : α → Finset ℤ) (hn : Tendsto (fun i => (X i).card) l atTop)
    (hm : (fun i => (M (X i):ℝ)) =o[l] (fun i => ((X i).card:ℝ)^3)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ a b : ℤ, a ≠ 0 → b ≠ 0 → (1/36-ε)*((X i).card:ℝ)^3 ≤
      (keys 9 ((two a b*binary (X i))^3)).card := by
  let d := min (ε/10) (1/200)
  have hd : 0 < d := lt_min (by positivity) (by norm_num)
  have ht : Tendsto (fun i => ((X i).card:ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hn
  filter_upwards [ht.eventually (eventually_ge_atTop (1/d^2)),hm.bound (pow_pos hd 2)] with i hi hmi
  simp only [Real.norm_eq_abs,abs_pow,Nat.abs_cast] at hmi
  intro a b ha hb
  have hu : 1 ≤ d^2*(X i).card := by rw [mul_comm]; exact (div_le_iff₀ (by positivity)).mp hi
  refine le_trans ?_ (two_scale _ d hd (min_le_right _ _) hu hmi a b ha hb)
  exact mul_le_mul_of_nonneg_right (by linarith only [show d ≤ ε/10 from min_le_left _ _]) (by positivity)

theorem eventual_B6 (X : α → Finset ℤ) (H : α → Poly) (hn : Tendsto (fun i => (X i).card) l atTop)
    (hh : ∀ i, H i ≠ 0) (hu : (fun i => wt (H i)) =o[l] (fun i => ((X i).card:ℝ)))
    (hm : (fun i => wt (H i)^3*M (X i)) =o[l] (fun i => ((X i).card:ℝ)^3))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ (ι : Type) (I : Finset ι) (P : ι → Poly), H i*binary (X i) = ∏ j ∈ I, P j →
      (1-ε)*((X i).card:ℝ)^3/(12^8*wt (H i)^21) ≤ ∏ j ∈ I, omega (P j).support.card := by
  let d := min (ε/34) 1
  have hd : 0 < d := lt_min (by positivity) (by norm_num)
  filter_upwards [hn.eventually (eventually_ge_atTop 1),hu.bound hd,hm.bound (pow_pos hd 2)] with i hi hui hmi
  have hp : 0 < wt (H i) := lt_of_lt_of_le zero_lt_one (wt_integral _ (hh i)).1
  simp only [Real.norm_eq_abs,abs_mul,abs_pow,Nat.abs_cast,abs_of_nonneg hp.le] at hui hmi
  intro ι I P hz
  rw [div_le_iff₀ (by positivity),mul_comm (∏ j ∈ I, omega (P j).support.card)]
  refine le_trans ?_ (filter_scale _ _ I P hz (hh i) d hd (min_le_right _ _) (Nat.cast_pos.mpr hi) hui hmi)
  exact mul_le_mul_of_nonneg_right (by linarith only [show d ≤ ε/34 from min_le_left _ _]) (by positivity)

end PhaseRecovery.Laurent
#print axioms PhaseRecovery.Laurent.eventual_B5
#print axioms PhaseRecovery.Laurent.eventual_B6
