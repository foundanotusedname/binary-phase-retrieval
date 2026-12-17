import Pilot.PhaseRecovery.CutFinite
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace PhaseRecovery.Cut
open Real

theorem power_weak {u x : ℝ} (hu : 1 ≤ u) (hx : 0 ≤ x) {a b : ℕ} (h : a ≤ b) :
    x*u^a ≤ x*u^b := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu h) hx

theorem root_bound {u m j d : ℝ} (hu : 1 ≤ u) (hm : 0 ≤ m) (hj : 0 ≤ j) (hd : 0 ≤ d)
    (hd' : d ≤ m*u) (hJ : j*u^100 ≤ m^3) : root4 (d*j)*u^14 ≤ m := by
  have hu0 : 0 < u := by linarith
  have h4 : root4 (d*j)^4 = d*j := by
    rw [show 4 = 2*2 by decide, pow_mul,root4,Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (by positivity)]
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) hm
  rw [mul_pow,h4,← pow_mul]
  calc
    _ ≤ m*u*j*u^(14*4) := by gcongr
    _ = m*(j*u^57) := by ring
    _ ≤ m*m^3 := mul_le_mul_of_nonneg_left ((power_weak hu hj (by decide : 57 ≤ 100)).trans hJ) hm
    _ = _ := by ring

theorem radical_term {u m j d p s : ℝ} (hu : 1 ≤ u) (hm : 0 < m) (hj : 0 ≤ j) (hd : 0 ≤ d)
    (hp : 0 < p) (_hs : 0 ≤ s) (hd' : d ≤ m*u) (hJ : j*u^100 ≤ m^3)
    (hM : √m ≤ √p*u) (hK : s*√m ≤ u) : (s*root4 (d*j)/√p)*u^12 ≤ 1 := by
  have hu0 : 0 < u := by linarith
  have hm0 := Real.sqrt_pos.2 hm
  have hp0 := Real.sqrt_pos.2 hp
  have h := root_bound hu hm.le hj hd hd' hJ
  rw [div_mul_eq_mul_div,div_le_iff₀ hp0,one_mul]
  apply le_of_mul_le_mul_right _ (show 0 < √m*u^2 by positivity)
  calc
    _ = (s*√m)*(root4 (d*j)*u^14) := by ring
    _ ≤ u*m := mul_le_mul hK h (mul_nonneg (root4_nonneg _) (by positivity)) hu0.le
    _ = √m*(√m*u) := by rw [← mul_assoc,← sq,Real.sq_sqrt hm.le,mul_comm]
    _ ≤ (√p*u)*(√m*u) := by gcongr
    _ = _ := by ring

theorem scale_errors {u m j d p s t : ℝ} (hu : 1 ≤ u) (hm : 0 < m) (hj : 0 ≤ j) (hd : 0 ≤ d)
    (hp : 0 < p) (hs : 0 ≤ s) (ht : 0 ≤ t) (hD : d ≤ m*u) (hJ : j*u^100 ≤ m^3)
    (hP : m ≤ p*u) (hK : s*√m ≤ u) (hT : m*t ≤ u) (hS : u^32 ≤ m) :
    let e := t+s*root4 (m*j)/√p
    let q := s*(√d*t+root4 (d*j)/√p)
    let a := s*√m
    let b := s*(√m+√d*t)
    e*u^12 ≤ 2 ∧ ((a+b)*q)*u^11 ≤ 6 ∧ (a^2/√p+√2*a*e)*u^11 ≤ 5 ∧ 2*m*d*s^4 ≤ 2*u^5 := by
  have hu0 : 0 < u := by linarith
  have hm0 := Real.sqrt_pos.2 hm
  have hp0 := Real.sqrt_pos.2 hp
  have hM : √m ≤ √p*u := by
    apply (sq_le_sq₀ hm0.le (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt hp.le,Real.sq_sqrt hm.le]
    exact hP.trans (mul_le_mul_of_nonneg_left (by nlinarith) hp.le)
  have hL : √d ≤ √m*u := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt hm.le,Real.sq_sqrt hd]
    exact hD.trans (mul_le_mul_of_nonneg_left (by nlinarith) hm.le)
  have hη : t*u^14 ≤ 1 := by
    apply le_of_mul_le_mul_left _ hm
    calc
      _ = (m*t)*u^14 := by ring
      _ ≤ u*u^14 := by gcongr
      _ = u^15 := by ring
      _ ≤ m*1 := by rw [mul_one]; exact (pow_le_pow_right₀ hu (by decide : 15 ≤ 32)).trans hS
  have hF : s*(√d*t)*u^12 ≤ 1 := by
    calc
      _ ≤ s*((√m*u)*t)*u^12 := by gcongr
      _ = s*√m*(t*u^13) := by ring
      _ ≤ u*(t*u^13) := by gcongr
      _ = t*u^14 := by ring
      _ ≤ 1 := hη
  have hE : (t+s*root4 (m*j)/√p)*u^12 ≤ 2 := by
    rw [add_mul]
    linarith only [(power_weak hu ht (by decide : 12 ≤ 14)).trans hη,
      radical_term hu hm hj hm.le hp hs (le_mul_of_one_le_right hm.le hu) hJ hM hK]
  have hQ : s*(√d*t+root4 (d*j)/√p)*u^12 ≤ 2 := by
    rw [mul_add,add_mul,← mul_div_assoc]
    linarith only [hF,radical_term hu hm hj hd hp hs hD hJ hM hK]
  have hb : s*(√m+√d*t) ≤ 2*u := by
    rw [mul_add]
    have h1 := le_mul_of_one_le_right (by positivity : 0 ≤ s*(√d*t)) (one_le_pow₀ hu (n := 12))
    linarith only [hK,hF,h1,hu]
  have ha : (s*√m)^2/√p*u^11 ≤ 1 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hp0,one_mul]
    apply le_of_mul_le_mul_right _ hu0
    calc
      _ ≤ u^2*u^11*u := by gcongr
      _ = u^14 := by ring
      _ ≤ √m := by
        apply (sq_le_sq₀ (by positivity) hm0.le).mp
        rw [← pow_mul,Real.sq_sqrt hm.le]
        exact (pow_le_pow_right₀ hu (by decide : 14*2 ≤ 32)).trans hS
      _ ≤ _ := hM
  refine ⟨hE,?_,?_,?_⟩
  · have h0 : 0 ≤ s*(√d*t+root4 (d*j)/√p) := by unfold root4; positivity
    have h1 := mul_le_mul_of_nonneg_right (add_le_add hK hb) (mul_nonneg h0 (pow_nonneg hu0.le 11))
    linarith only [h1,hQ]
  · have h2 : √2 ≤ 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    have he0 : 0 ≤ t+s*root4 (m*j)/√p := by unfold root4; positivity
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul h2 hK (by positivity) (by norm_num))
      (mul_nonneg he0 (pow_nonneg hu0.le 11))
    linarith only [ha,h1,hE]
  · calc
      _ ≤ 2*m*(m*u)*s^4 := by gcongr
      _ = 2*u*(s*√m)^4 := by
        rw [mul_pow,show (√m)^4 = m^2 by rw [show 4 = 2*2 by decide,pow_mul,Real.sq_sqrt hm.le]]
        ring
      _ ≤ 2*u*u^4 := by gcongr
      _ = _ := by ring

theorem trace_incompatible {u a b c : ℝ} (hu : 1000 ≤ u) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h1 : a*u^11 ≤ 6) (h2 : b*u^11 ≤ 5) (h3 : c ≤ 2*u^5)
    (hl : ∀ r : ℕ, 0 < r → 1/4 ≤ a+2*√r*(b+a)+c/√r) : False := by
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  let r := ⌈u^16⌉₊
  have hr : 0 < r := Nat.ceil_pos.mpr (by positivity)
  have hr0 : 0 < √r := Real.sqrt_pos.2 (by exact_mod_cast hr)
  have hr1 : u^8 ≤ √r := by
    apply (sq_le_sq₀ (by positivity) hr0.le).mp
    rw [← pow_mul,Real.sq_sqrt (by positivity)]
    exact Nat.le_ceil _
  have hr2 : √r ≤ 2*u^8 := by
    apply (sq_le_sq₀ hr0.le (by positivity)).mp
    rw [Real.sq_sqrt (by positivity),mul_pow,← pow_mul]
    have h : (r:ℝ) < u^16+1 := Nat.ceil_lt_add_one (by positivity)
    change (r:ℝ) ≤ 2^2*u^16
    linarith only [h,one_le_pow₀ hu1 (n := 16)]
  have h4 : c/√r*u^3 ≤ 2 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hr0]
    linarith only [mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ u^3),hr1]
  have h5 : (a+2*√r*(b+a))*u^3 ≤ 50 := by
    have h := mul_le_mul_of_nonneg_right hr2 (mul_nonneg (add_nonneg hb ha) (pow_nonneg hu0.le 3))
    linarith only [h,h1,h2,(power_weak hu1 ha (by decide : 3 ≤ 11)).trans h1]
  have h6 : 1000 ≤ u^3 := hu.trans (le_self_pow₀ hu1 (by decide : (3:ℕ) ≠ 0))
  linarith only [h4,h5,h6,mul_le_mul_of_nonneg_right (hl r hr) (by positivity : 0 ≤ u^3)]

open Expansion
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [LinearOrder G] [IsOrderedAddMonoid G]

theorem scale_contradiction {X Z A B : Finset G} (hc : C X = C Z) (hn : X.Nonempty) (ha : A.Nonempty)
    (hw : W X Z = A ∪ B) (hd : Disjoint A B) {u : ℝ} (hu : 1000 ≤ u)
    (hD : ((sums A A).card:ℝ) ≤ (W X Z).card*u) (hJ : J A B*u^100 ≤ ((W X Z).card:ℝ)^3)
    (hP : ((W X Z).card:ℝ) ≤ A.card*u) (hK : K0 X Z ≤ u) (hT : (W X Z).card*eta X Z ≤ u)
    (hS : u^32 ≤ ((W X Z).card:ℝ)) : False := by
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hm : (0:ℝ) < (W X Z).card := lt_of_lt_of_le (by positivity) hS
  have hp : (0:ℝ) < A.card := by exact_mod_cast Finset.card_pos.mpr ha
  obtain ⟨he,h1,h2,h3⟩ := scale_errors hu1 hm (J_nonneg A B) (Nat.cast_nonneg _) hp
    (sigma_nonneg X Z) (eta_nonneg X Z) hD hJ hP hK hT hS
  have he0 : e0 X Z A B < 1/2 := by
    change e0 X Z A B * u^12 ≤ 2 at he
    have h : 1000 ≤ u^12 := hu.trans (le_self_pow₀ hu1 (by decide : (12:ℕ) ≠ 0))
    apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ u^12)
    linarith only [he,h]
  exact trace_incompatible hu (loss_nonneg X Z A B) (main_nonneg X Z A B) h1 h2 h3
    (cut_finite hc hn ha hw hd he0)

end PhaseRecovery.Cut
#print axioms PhaseRecovery.Cut.scale_errors
#print axioms PhaseRecovery.Cut.trace_incompatible
#print axioms PhaseRecovery.Cut.scale_contradiction

