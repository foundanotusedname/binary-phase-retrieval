import Pilot.PhaseRecovery.IntegerSeries

open Filter MeasureTheory AddCircle Finset Real
open scoped Topology
noncomputable section
namespace PhaseRecovery.Laurent

/-- A unit discrepancy is forced by the first two-coefficient test. -/
theorem first_unit {θ t a b : ℝ} {d : ℤ} (hθ : 1 < θ) (hr : θ^3=θ+1)
    (ht : t < θ) (ha : OneBound t a) (hb : OneBound t b) (hn : d ≠ 0)
    (he : a-b = (d:ℝ)) : (d:ℝ)^2 = 1 := by
  have h1 := first_interval hr ht ha
  have h2 := first_interval hr ht hb
  have h : |(d:ℝ)| < 2 := by
    rw [← he,sub_eq_add_neg]
    refine (abs_add_le _ _).trans_lt ?_
    rw [abs_neg]
    nlinarith
  have hx : |d| < 2 := by exact_mod_cast h
  have hy := int_abs_lower hn
  have hh : |(d:ℝ)| = 1 := by exact_mod_cast (show |d| = 1 by omega)
  rw [← sq_abs,hh,one_pow]

/-- In the early-discrepancy case the two tests use the same lower coefficients. -/
theorem early_bound {t a b u v w r d : ℝ} {m : ℤ}
    (ha : FourBound t a u v w) (hb : FourBound t b u v r)
    (hd : d^2=1) (h1 : a-b=d) (h2 : w-r = d*u + (m:ℝ)) (hm : m ≠ 0) :
    13249/10000 ≤ t := by
  have hh : (1:ℝ) ≤ |(m:ℝ)| := by exact_mod_cast int_abs_lower hm
  rcases le_total 0 (m:ℝ) with h|h
  · rw [abs_of_nonneg h] at hh
    exact four_certificate ha hb hd (e := 1) (by norm_num) h1 (by linarith only [hh,h2])
  · rw [abs_of_nonpos h] at hh
    exact four_certificate ha hb hd (e := -1) (by norm_num) h1 (by linarith only [hh,h2])

set_option maxHeartbeats 1000000 in
theorem smyth_regular (θ : ℝ) (hθ : 1 < θ) (hr : θ^3=θ+1) (P : Poly)
    (hn : Nonreciprocal P) (hu : mahler P < 2) {δ : ℝ} (hδ : 0 < δ) :
    θ ≤ √(smoothMass P δ) := by
  by_contra! ht
  obtain ⟨b,Q,hb,hab,hq,hne,hP,hQ,hv⟩ := unit_ends P hn hu
  obtain ⟨k,hk,hj,hhigh,hagree,hgap⟩ := first_discrepancy P Q hP hQ hq hne δ
  let d := P b * (P-Q) (b-k)
  let A := headCoeff P δ b P
  let B := headCoeff P δ b Q
  let t := √(smoothMass P δ)
  have h1 : A k - B k = (d:ℝ) := hgap
  have hA : OneBound t (A k) := first_test P P (fun _ => rfl) hab rfl hP hδ hk
  have hB : OneBound t (B k) := first_test P Q hv hab hq hQ hδ hk
  have hd := first_unit hθ hr ht hA hB (mul_ne_zero hb hj) h1
  obtain ⟨l,m,hl,hlk,hm,h2⟩ := second_discrepancy P Q hab hq hQ hhigh (d := d) rfl hk δ
  rcases hlk.eq_or_lt with he|he
  · subst l
    rw [← two_mul] at h2
    have ha : ThreeBound t (A k) (A (2*k)) := second_test P P (fun _ => rfl) hab rfl hP hδ hk
    have hb' : ThreeBound t (B k) (B (2*k)) := second_test P Q hv hab hq hQ hδ hk
    exact (not_le.mpr ht) (three_certificate hθ hr ha hb' hA hB hd h1 ⟨m,h2⟩)
  · have ha : FourBound t (A k) (B l) (B (k-l)) (A (k+l)) := by
      have he1 : A l = B l := hagree l he
      have he2 : A (k-l) = B (k-l) := hagree (k-l) (by omega)
      rw [← he1,← he2]
      exact four_test P P (fun _ => rfl) hab rfl hP hδ hl he
    have hb' : FourBound t (B k) (B l) (B (k-l)) (B (k+l)) := four_test P Q hv hab hq hQ hδ hl he
    exact (not_le.mpr (ht.trans (plastic_upper hθ hr))) (early_bound ha hb' hd h1 h2 (hm he))

/-- Smyth's sharp bound, with no condition on the signs, ordering, or sizes of the Laurent exponents. -/
theorem smyth_lower (θ : ℝ) (hθ : 1 < θ) (hr : θ^3=θ+1) (P : Poly)
    (hn : Nonreciprocal P) : θ ≤ mahler P := by
  by_cases hu : mahler P < 2
  · have hp : P ≠ 0 := by
      intro he
      subst P
      exact hn ⟨0,Or.inl (by simp [rev])⟩
    have ht := (smoothMass_limit P hp).sqrt
    rw [Real.sqrt_sq ((show (0:ℝ) ≤ 1 by norm_num).trans (one_le_mahler P))] at ht
    exact ge_of_tendsto ht (Eventually.of_forall fun n => smyth_regular θ hθ hr P hn hu (noise_pos n))
  · exact (plastic_upper hθ hr).le.trans (by linarith)

theorem exists_plastic : ∃ θ : ℝ, 1 < θ ∧ θ^3 = θ+1 := by
  let f : ℝ → ℝ := fun x => x^3 - (x+1)
  have hc : Continuous f := by unfold f; fun_prop
  obtain ⟨θ,hmem,he⟩ := intermediate_value_Icc (show (1:ℝ) ≤ 2 by norm_num) hc.continuousOn
    (show (0:ℝ) ∈ Set.Icc (f 1) (f 2) by norm_num [f])
  change θ^3-(θ+1)=0 at he
  have h1 : 1 ≤ θ := hmem.1
  refine ⟨θ,lt_of_le_of_ne h1 ?_,sub_eq_zero.mp he⟩
  intro h
  rw [← h] at he
  norm_num at he

end PhaseRecovery.Laurent
#print axioms PhaseRecovery.Laurent.smyth_regular
#print axioms PhaseRecovery.Laurent.smyth_lower
#print axioms PhaseRecovery.Laurent.exists_plastic
