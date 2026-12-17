import Pilot.PhaseRecovery.CutWindow
import Pilot.PhaseRecovery.CutScale
import Pilot.PhaseRecovery.Window
import Mathlib.Algebra.Order.Group.PiLex

open Real Finset
noncomputable section
namespace PhaseRecovery.Cut
open Expansion
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem cut_parameters {X Z : Finset G} (hc : C X = C Z) (hne : X ≠ Z)
    (hmin : ∀ Y, Rep Z Y → (X \ Z).card ≤ (X \ Y).card)
    {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1) (hn : 3 ≤ X.card)
    (hv : 10000 ≤ (X.card:ℝ)^(δ/1000)) (hM : (M X:ℝ) ≤ (X.card:ℝ)^(5/2+δ/1000)) :
    let m : ℝ := (W X Z).card
    let u := m^(δ/100)
    1 ≤ m ∧ 1000 ≤ u ∧ K0 X Z ≤ u ∧ m*eta X Z ≤ u ∧ u^32 ≤ m := by
  have hn' : (3:ℝ) ≤ X.card := by exact_mod_cast hn
  have hn0 : (0:ℝ) < X.card := by linarith
  have he : (X.card:ℝ)*E X ≤ M X := by exact_mod_cast nE_le_M X
  obtain ⟨hf,hq,hz,hz1,heq⟩ := size_scale hn' hδ hd hv
  rw [hf] at hM
  have hs := scale_cube (Real.sqrt_nonneg _) (Real.sq_sqrt hn0.le) hq hM
  have hm : ((W X Z).card:ℝ) = 2*((X \ Z).card:ℝ) := by rw [size_W hc]; push_cast; rfl
  have hup : (X.card:ℝ)^2*(W X Z).card ≤ 16*M X := by
    rw [hm]
    apply Lattice.align_real hn' (by positivity) (by positivity) (by positivity) he hs
    have ha := alignment_two X Z hc _ hmin
    rw [← M_congr hc] at ha
    have hh := (Nat.cast_le (α := ℝ)).mpr ha
    push_cast [Nat.cast_sub (show 1 ≤ X.card by omega),Nat.cast_sub (show 2 ≤ X.card by omega)] at hh
    linarith only [hh]
  have hlo : ((X.card:ℝ)-2*(W X Z).card)^2 ≤ 2*(W X Z).card*(E X:ℝ) := by
    have ht : 4*(X \ Z).card ≤ X.card := by
      have h16 : ((W X Z).card:ℝ) ≤ X.card/16 := by
        apply le_of_mul_le_mul_left _ (sq_pos_of_pos hn0)
        linarith only [hup,hs,Nat.cast_nonneg (α := ℝ) (M X)]
      have h4 : (4:ℝ)*(X \ Z).card ≤ X.card := by linarith only [hm,h16,hn0]
      exact_mod_cast h4
    have h := (Nat.cast_le (α := ℝ)).mpr (local_distance X Z hc hne)
    rw [Nat.cast_pow,Nat.cast_sub ht] at h
    push_cast at h
    rw [hm]
    linarith only [h]
  obtain ⟨hzm,hk,ht⟩ := scale_window hn' (by positivity) (by positivity) he hup hlo hs
    (Real.sqrt_pos.2 hn0) (Real.sq_sqrt hn0.le) hv hz hM
  have hm1 := hz1.trans hzm
  have hscale := heq.trans_le (Real.rpow_le_rpow (by positivity) hzm (by positivity))
  have hu := (le_self_pow₀ (show 1 ≤ (X.card:ℝ)^(δ/1000) by linarith) (by decide : (3:ℕ) ≠ 0)).trans hscale
  refine ⟨hm1,le_trans (by linarith only [hv]) hu,?_,ht.trans hscale,?_⟩
  · unfold K0 sigma hNorm kNorm
    rw [← add_div]
    exact hk.trans hscale
  · rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    exact (Real.rpow_le_rpow_of_exponent_le hm1 (show δ/100*(↑(32:ℕ):ℝ) ≤ 1 by norm_num; linarith)).trans_eq
      (Real.rpow_one _)

theorem mixing [LinearOrder G] [IsOrderedAddMonoid G] {X Z A : Finset G}
    (hc : C X = C Z) (hne : X ≠ Z) (hmin : ∀ Y, Rep Z Y → (X \ Z).card ≤ (X \ Y).card)
    {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1) (hn : 3 ≤ X.card)
    (hv : 10000 ≤ (X.card:ℝ)^(δ/1000)) (hM : (M X:ℝ) ≤ (X.card:ℝ)^(5/2+δ/1000))
    (ha : A ⊆ W X Z) (hp : ((W X Z).card:ℝ)^(1-δ/100) ≤ A.card)
    (hl : ((sums A A).card:ℝ) ≤ ((W X Z).card:ℝ)^(1+δ/100)) :
    ((W X Z).card:ℝ)^(3-δ) < J A (W X Z \ A) := by
  obtain ⟨hm1,hu,hK,hT,hS⟩ := cut_parameters hc hne hmin hδ hd hn hv hM
  have hm : (0:ℝ) < (W X Z).card := lt_of_lt_of_le zero_lt_one hm1
  have ha' : A.Nonempty := card_pos.mp (by
    have h : (0:ℝ) < A.card := lt_of_lt_of_le (by positivity) hp
    exact_mod_cast h)
  rw [Real.rpow_sub hm,Real.rpow_one,div_le_iff₀ (by positivity)] at hp
  rw [Real.rpow_add hm,Real.rpow_one] at hl
  by_contra! hj
  rw [Real.rpow_sub hm,show (3:ℝ) = ↑(3:ℕ) by norm_num,Real.rpow_natCast,le_div_iff₀ (by positivity)] at hj
  have heq : (((W X Z).card:ℝ)^(δ/100))^100 = ((W X Z).card:ℝ)^δ := by
    rw [← Real.rpow_mul_natCast hm.le,show δ/100*(↑(100:ℕ):ℝ) = δ by norm_num]
  exact scale_contradiction hc (card_pos.mp (by omega)) ha' (union_sdiff_of_subset ha).symm
    disjoint_sdiff hu hl (by rw [heq]; exact hj) hp hK hT hS

theorem theorem_16F {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1) :
    ∃ N : ℕ, ∀ (d : ℕ) (X Z A : Finset (Fin d → ℤ)), N ≤ X.card → C X = C Z →
      ¬ Congruent X Z → (∀ Y, Rep Z Y → (X \ Z).card ≤ (X \ Y).card) →
      (M X:ℝ) ≤ (X.card:ℝ)^(5/2+δ/1000) → A ⊆ W X Z →
      ((W X Z).card:ℝ)^(1-δ/100) ≤ A.card →
      ((sums A A).card:ℝ) ≤ ((W X Z).card:ℝ)^(1+δ/100) →
      ((W X Z).card:ℝ)^(3-δ) < ∑ j ∈ supp A, (C A j:ℝ)*C (W X Z \ A) j := by
  obtain ⟨N,hN⟩ := exists_nat_gt ((10000:ℝ)^((δ/1000)⁻¹))
  refine ⟨max 3 N,?_⟩
  intro d X Z A hn hc hne hmin hM ha hp hl
  have hv : 10000 ≤ (X.card:ℝ)^(δ/1000) := by
    have he : (10000:ℝ)^((δ/1000)⁻¹) ≤ X.card := hN.le.trans (by exact_mod_cast (le_max_right 3 N).trans hn)
    have h := Real.rpow_le_rpow (by positivity) he (show 0 ≤ δ/1000 by positivity)
    rwa [← Real.rpow_mul (by norm_num),inv_mul_cancel₀ (by positivity),Real.rpow_one] at h
  have hx : X ≠ Z := by
    rintro rfl
    exact hne ⟨0,Or.inl (by simp)⟩
  exact mixing (G := Lex (Fin d → ℤ)) (X := X) (Z := Z) (A := A) hc hx hmin hδ hd
    ((le_max_left 3 N).trans hn) hv hM ha hp hl

end PhaseRecovery.Cut
#print axioms PhaseRecovery.Cut.cut_parameters
#print axioms PhaseRecovery.Cut.mixing
#print axioms PhaseRecovery.Cut.theorem_16F

