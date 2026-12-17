import Pilot.PhaseRecovery.TraceEnergy
import Pilot.PhaseRecovery.TailBounds

open MeasureTheory AddCircle Finset
open scoped ComplexConjugate
noncomputable section
namespace PhaseRecovery.Outer
open Torus Littlewood

theorem series_moment {d : ℕ → ℝ} (hd : Summable d) (j : ℤ) :
    moment (fun x => valSeries d (fourier (-1) x)) j =
      if j < 0 then 0 else (d j.toNat : ℂ) := by
  let F := fun (n : ℕ) (x : T) => (d n:ℂ) * fourier (j-(n:ℤ)) x
  have hc (n : ℕ) : Continuous (F n) := continuous_const.mul (fourier _).continuous
  have hs : Summable (fun n => ∫ x, ‖F n x‖) := by
    simpa only [F,norm_mul,Complex.norm_real,char_norm,mul_one,volume_haar,integral_const,
      measureReal_univ_eq_one,one_smul] using hd.norm
  have hsum := hasSum_integral_of_summable_integral_norm (F := F) (fun n => int_cont (hc n)) hs
  have hv (x : T) : valSeries d (fourier (-1) x) * fourier j x = ∑' n, F n x := by
    rw [valSeries,← tsum_mul_right]
    refine tsum_congr fun n => ?_
    simp only [F,sub_eq_add_neg,fourier_add,fourier_neg,Fejer.one_pow,map_pow]
    ring
  rw [moment]
  simp_rw [hv]
  rw [← hsum.tsum_eq]
  simp only [F,integral_const_mul,char_integral,sub_eq_zero,mul_ite,mul_one,mul_zero]
  split
  · rw [tsum_eq_single 0 (by intro n _; rw [if_neg (by omega)]),if_neg (by omega)]
  · rw [tsum_eq_single j.toNat (fun n h => if_neg (by omega)),if_pos (by omega)]

theorem exact_factor (S : Finset ℤ) (a : ℤ → ℝ) {τ : ℝ} (ht : 0 < τ)
    (hs : l1 (poly S (fun j => (a j:ℂ)))/τ ≤ 1/4) :
    let U := poly S (fun j => (a j:ℂ))
    let D := traceFactor U τ
    Continuous D ∧ moment D 0 = 1 ∧ (∀ j < 0, moment D j = 0) ∧
      (∀ s : Finset ℤ, (∀ k ∈ s, 0 < k) → ∑ k ∈ s, (moment D k).re^2 ≤ 2*(l1 U/τ)) ∧
      l2 (fun t => D t*U t)^2 ≤ τ*l1 U ∧
      Summable (fun n : ℕ => (moment D (↑n)).re) ∧
      ∀ z : ℂ, ‖z‖ ≤ 1 → valSeries (fun n : ℕ => (moment D (↑n)).re) z =
        diskFactor (fun t => (logProfile U τ t:ℂ)) z := by
  intro U D
  have hc : Continuous D := trace_cont (logProfile_summable _ _ _)
  obtain ⟨d,hd,h0,hv⟩ := poly_expansion S a τ
  have he : D = fun x => valSeries d (fourier (-1) x) :=
    funext fun x => (hv _ (char_norm (-1) x).le).symm
  have hm : moment D 0 = 1 := by rw [he,series_moment hd]; simp [h0]
  have hm' : (fun n : ℕ => (moment D (↑n)).re) = d := by
    funext n
    rw [he,series_moment hd,if_neg (by omega)]
    simp
  obtain ⟨hb,hu⟩ := trace_energy S a ht hs
  refine ⟨hc,hm,?_,positive_coeff hc hm hb,hu,?_,?_⟩
  · intro j hj
    rw [he,series_moment hd,if_pos hj]
  · rw [hm']; exact hd
  · rw [hm']; exact hv

end PhaseRecovery.Outer

namespace PhaseRecovery.Level
open Torus Clip Littlewood Outer

def cutoff (X Z : Finset ℤ) : ℝ := (W X Z).card/(64*normU X Z*(scale X Z)^2)

def diskSequence (X Z : Finset ℤ) (j : ℤ) : ℝ :=
  (moment (traceFactor (U X Z) (cutoff X Z)) j).re

theorem analytic_factor {X Z : Finset ℤ} (hc : C X = C Z) (hw : (W X Z).Nonempty)
    (hl : 256*(normU X Z)^2*(scale X Z)^2 ≤ (W X Z).card) :
    let D := traceFactor (U X Z) (cutoff X Z)
    Continuous D ∧ moment D 0 = 1 ∧ (∀ j < 0, moment D j = 0) ∧
      (∀ S : Finset ℤ, (∀ k ∈ S, 0 < k) → ∑ k ∈ S, (moment D k).re^2 ≤ coeffCost X Z) ∧
      ∀ s : ℝ, 1 ≤ s → l1 (fun t => D t*VR X Z s t) ≤ 1/8 := by
  intro D
  let τ : ℝ := (W X Z).card/(64*normU X Z*(scale X Z)^2)
  have hm := m_pos hw
  have ha := normU_pos hw
  have hk := scale_pos X Z
  have ht : 0 < τ := by unfold τ; positivity
  have he : normU X Z/τ = 64*normU X Z^2*scale X Z^2/(W X Z).card := by
    unfold τ
    field_simp; ring
  have hs : normU X Z/τ ≤ 1/4 := by rw [he,div_le_iff₀ hm]; linarith only [hl]
  obtain ⟨hd,h0,hv,hb,hd2,_,_⟩ := exact_factor (J X Z) (u X Z) ht hs
  refine ⟨hd,h0,hv,?_,?_⟩
  · intro S hS
    refine (hb S hS).trans_eq ?_
    change 2*(normU X Z/τ) = _
    rw [he,coeffCost]; ring
  · intro s h1
    refine (multiplier hc h1 hd).trans ?_
    have hσ : 0 ≤ sigma X Z := by unfold sigma; positivity
    apply (sq_le_sq₀ (mul_nonneg hσ (l2_nonneg _)) (by norm_num : (0:ℝ) ≤ 1/8)).mp
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_left hd2 (sq_nonneg _)).trans ?_
    change sigma X Z ^ 2 * (τ * normU X Z) ≤ _
    have hx : Real.sqrt (W X Z).card*sigma X Z ≤ scale X Z := by unfold scale; linarith
    have h := pow_le_pow_left₀ (by positivity) hx 2
    rw [mul_pow,Real.sq_sqrt hm.le] at h
    have he' : τ*normU X Z = (W X Z).card/(64*scale X Z^2) := by
      unfold τ; field_simp; ring
    rw [he',← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [h]

theorem disk_pair {X Z : Finset ℤ} (hc : C X = C Z) (hn : X.Nonempty) (hw : (W X Z).Nonempty)
    (hl : 256*(normU X Z)^2*(scale X Z)^2 ≤ (W X Z).card) :
    let d := diskSequence X Z
    (∀ S : Finset ℤ, (∀ k ∈ S, 0 < k) → ∑ k ∈ S, d k^2 ≤ coeffCost X Z) ∧
      ∀ s : ℝ, admissible X Z s → ∀ a ∈ W X Z,
        1/2 ≤ tailPair X Z a (fun k => a-k) d s ∧ 1/2 ≤ tailPair X Z a (fun k => k-a) d s := by
  intro d
  let D := traceFactor (U X Z) (cutoff X Z)
  obtain ⟨hd,h0,hv,hb,hh⟩ := analytic_factor hc hw hl
  have he : d 0 = 1 := by simp [d,diskSequence,h0]
  have hz : ∀ j < 0, d j = 0 := fun j hj => by simp [d,diskSequence,hv j hj]
  refine ⟨hb,?_⟩
  intro s hs a ha
  constructor
  · apply endpoint_lower hc hn hs ha d _ (by intro k; omega) he hz
    have hh' : l1 (fun t => conj (D t)*VR X Z s t) ≤ 1/8 := by
      simpa only [l1,norm_mul,Complex.norm_conj] using hh s hs.1
    have h := (mean_bound (-a)).trans hh'
    rw [VR,product_coeff (show Continuous (fun t => conj (D t)) from continuous_star.comp hd)] at h
    simp only [moment_conj,neg_sub] at h
    exact h
  · apply endpoint_lower hc hn hs ha d _ (by intro k; omega) he hz
    have h := (mean_bound (-a)).trans (hh s hs.1)
    rw [VR,product_coeff hd] at h
    exact h

theorem analytic_A3 {X Z : Finset ℤ} (hc : C X = C Z) (hn : X.Nonempty) (hw : (W X Z).Nonempty)
    (hl : 256*(normU X Z)^2*(scale X Z)^2 ≤ (W X Z).card) :
    let d := diskSequence X Z
    Summable (fun j : {k : ℤ // 0 < k} => d j.val ^ 2) ∧
      (∑' j : {k : ℤ // 0 < k}, d j.val ^ 2) ≤ coeffCost X Z ∧
      ∀ s : ℝ, admissible X Z s →
        let a := (W X Z).min' hw
        let b := (W X Z).max' hw
        1/2 ≤ tailPair X Z a (fun k => a-k) d s ∧ 1/2 ≤ tailPair X Z b (fun k => k-b) d s ∧
        ∀ f ∈ ({(fun k => a-k),(fun k => k-b)} : Set (ℤ → ℤ)),
          needEnergy X Z ≤ tailEnergy X Z f s ∧ needCard X Z s ≤ (tailSupp X Z f s).card := by
  intro d
  obtain ⟨hd,hp⟩ := disk_pair hc hn hw hl
  have hs (S : Finset {k : ℤ // 0 < k}) : ∑ j ∈ S, d j.val ^ 2 ≤ coeffCost X Z := by
    have h := hd (S.image Subtype.val) (by
      intro k hk; obtain ⟨j,_,rfl⟩ := mem_image.mp hk; exact j.property)
    rwa [sum_image Subtype.val_injective.injOn] at h
  have hsum := summable_of_sum_le (fun j => sq_nonneg _) hs
  refine ⟨hsum,hsum.tsum_le_of_sum_le hs,?_⟩
  intro s hv a b
  have ha : a ∈ W X Z := min'_mem _ _
  have hb : b ∈ W X Z := max'_mem _ _
  have h1 := (hp s hv a ha).1
  have h2 := (hp s hv b hb).2
  refine ⟨h1,h2,?_⟩
  intro f hf
  rcases hf with h|h
  · subst f
    have he := energy_side ha (fun _ _ h => sub_right_injective h) hd h1
    exact ⟨he,card_side hc hn hw (fun j hj => sub_nonpos.mpr (min'_le _ _ hj)) hv.1 he⟩
  · change f = (fun k => k-b) at h
    subst f
    have he := energy_side hb (fun _ _ h => sub_left_injective h) hd h2
    exact ⟨he,card_side hc hn hw (fun j hj => sub_nonpos.mpr (le_max' _ _ hj)) hv.1 he⟩

end PhaseRecovery.Level
#print axioms PhaseRecovery.Outer.series_moment
#print axioms PhaseRecovery.Outer.exact_factor
#print axioms PhaseRecovery.Level.disk_pair
#print axioms PhaseRecovery.Level.analytic_A3
