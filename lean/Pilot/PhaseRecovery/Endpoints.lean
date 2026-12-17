import Pilot.PhaseRecovery.RealLevel

open MeasureTheory AddCircle Finset
open scoped ComplexConjugate
noncomputable section
namespace PhaseRecovery.Level
open Torus Clip Littlewood Outer

def coeffCost (X Z : Finset ℤ) : ℝ := 128*(normU X Z)^2*(scale X Z)^2/(W X Z).card

def admissible (X Z : Finset ℤ) (s : ℝ) := 1 ≤ s ∧ s ≤ (X.card:ℝ)/(12*(W X Z).card)

def side (X Z : Finset ℤ) (f : ℤ → ℤ) := (J X Z).filter fun k => 0 < f k

def tailPair (X Z : Finset ℤ) (a : ℤ) (f : ℤ → ℤ) (d : ℤ → ℝ) (s : ℝ) :=
  -u X Z a * ∑ k ∈ side X Z f, valR X Z s k * d (f k)

theorem scale_ge (X Z : Finset ℤ) : 1 ≤ scale X Z := by
  unfold scale sigma
  exact le_add_of_nonneg_right (by positivity)

theorem normU_ge {X Z : Finset ℤ} (hw : (W X Z).Nonempty) : 1 ≤ normU X Z := by
  obtain ⟨a,ha⟩ := hw
  have h := mean_bound (D := U X Z) (-a)
  rw [moment,U,coeff,if_pos (W_sub X Z ha),Complex.ofReal_re,Expansion.abs_u (X := X) (Z := Z) ha] at h
  exact h

theorem normU_pos {X Z : Finset ℤ} (hw : (W X Z).Nonempty) : 0 < normU X Z :=
  zero_lt_one.trans_le (normU_ge hw)

theorem scale_pos (X Z : Finset ℤ) : 0 < scale X Z := zero_lt_one.trans_le (scale_ge _ _)

theorem m_pos {X Z : Finset ℤ} (hw : (W X Z).Nonempty) : (0:ℝ) < (W X Z).card := by
  exact_mod_cast card_pos.mpr hw

theorem admissible_error {X Z : Finset ℤ} (hw : (W X Z).Nonempty) (hn : X.Nonempty) {s : ℝ}
    (hs : admissible X Z s) : 3*s*(W X Z).card / (X.card:ℝ) ≤ 1/4 := by
  have hm := m_pos hw
  have hp : (0:ℝ) < X.card := by exact_mod_cast card_pos.mpr hn
  rw [div_le_iff₀ hp]
  linarith only [(le_div_iff₀ (by positivity)).mp hs.2]

theorem common_factor {X Z : Finset ℤ} (hc : C X = C Z) (hw : (W X Z).Nonempty)
    (hl : 256*(normU X Z)^2*(scale X Z)^2 ≤ (W X Z).card) :
    ∃ D : T → ℂ, Continuous D ∧ moment D 0 = 1 ∧ (∀ j < 0, moment D j = 0) ∧
      (∀ S : Finset ℤ, (∀ k ∈ S, 0 < k) → ∑ k ∈ S, (moment D k).re^2 ≤ coeffCost X Z) ∧
      ∀ s : ℝ, 1 ≤ s → l1 (fun t => D t*VR X Z s t) ≤ 1/8 := by
  let τ : ℝ := (W X Z).card/(64*normU X Z*(scale X Z)^2)
  have hm := m_pos hw
  have ha := normU_pos hw
  have hk := scale_pos X Z
  have ht : 0 < τ := by unfold τ; positivity
  have he : normU X Z/τ = 64*normU X Z^2*scale X Z^2/(W X Z).card := by
    unfold τ
    field_simp; ring
  have hs : normU X Z/τ ≤ 1/4 := by rw [he,div_le_iff₀ hm]; linarith only [hl]
  obtain ⟨D,hd,h0,hv,hb,hd2⟩ := factor (U := U X Z) (continuous_poly _ _) ht ha hs
  refine ⟨D,hd,h0,hv,?_,?_⟩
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

theorem endpoint_identity (S : Finset ℤ) {a : ℤ} (ha : a ∈ S) (v d : ℤ → ℝ)
    (f : ℤ → ℤ) (hf : ∀ k, f k = 0 ↔ k = a) (h0 : d 0 = 1) (hv : ∀ j < 0, d j = 0) :
    (∑ k ∈ S, v k*d (f k)) = v a + ∑ k ∈ S.filter (fun k => 0 < f k), v k*d (f k) := by
  have he : v a = ∑ k ∈ S, if k = a then v k else 0 := by rw [sum_ite_eq',if_pos ha]
  rw [sum_filter,he,← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rcases lt_trichotomy (f k) 0 with h|h|h
  · rw [hv _ h,if_neg (fun he => h.ne ((hf k).mpr he)),if_neg (not_lt.mpr h.le)]; ring
  · rw [if_pos ((hf k).mp h),if_neg (not_lt.mpr h.le),h,h0]; ring
  · rw [if_neg (fun he => h.ne' ((hf k).mpr he)),if_pos h,zero_add]

theorem endpoint_lower {X Z : Finset ℤ} (hc : C X = C Z) (hn : X.Nonempty)
    {s : ℝ} (hs : admissible X Z s) {a : ℤ} (ha : a ∈ W X Z) (d : ℤ → ℝ)
    (f : ℤ → ℤ) (hf : ∀ k, f k = 0 ↔ k = a) (h0 : d 0 = 1) (hv : ∀ j < 0, d j = 0)
    (hb : |∑ k ∈ J X Z, valR X Z s k*d (f k)| ≤ 1/8) : 1/2 ≤ tailPair X Z a f d s := by
  have h1 := (pointwise_real hc hn hs.1 a).trans (admissible_error ⟨a,ha⟩ hn hs)
  rw [endpoint_identity _ (W_sub X Z ha) _ _ _ hf h0 hv] at hb
  have hu : |u X Z a| = 1 := Expansion.abs_u (X := X) (Z := Z) ha
  unfold tailPair side
  rcases eq_or_eq_neg_of_abs_eq hu with h|h <;>
    rw [h] at h1 ⊢ <;> linarith only [(abs_le.mp h1).1,(abs_le.mp h1).2,(abs_le.mp hb).1,(abs_le.mp hb).2]

theorem common_pair {X Z : Finset ℤ} (hc : C X = C Z) (hn : X.Nonempty) (hw : (W X Z).Nonempty)
    (hl : 256*(normU X Z)^2*(scale X Z)^2 ≤ (W X Z).card) :
    ∃ d : ℤ → ℝ, (∀ S : Finset ℤ, (∀ k ∈ S, 0 < k) → ∑ k ∈ S, d k^2 ≤ coeffCost X Z) ∧
      ∀ s : ℝ, admissible X Z s → ∀ a ∈ W X Z,
        1/2 ≤ tailPair X Z a (fun k => a-k) d s ∧ 1/2 ≤ tailPair X Z a (fun k => k-a) d s := by
  obtain ⟨D,hd,h0,hv,hb,hh⟩ := common_factor hc hw hl
  let d := fun j => (moment D j).re
  have he : d 0 = 1 := by simp [d,h0]
  have hz : ∀ j < 0, d j = 0 := fun j hj => by simp [d,hv j hj]
  refine ⟨d,hb,?_⟩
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

end PhaseRecovery.Level
#print axioms PhaseRecovery.Level.common_factor
#print axioms PhaseRecovery.Level.common_pair

