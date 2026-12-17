import Pilot.PhaseRecovery.DirectEnergy
import Mathlib.Analysis.SpecificLimits.Basic

open Filter
namespace PhaseRecovery.Direct
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

private theorem factor_error {r s m ε : ℝ} (hr : 3 ≤ r) (hs : 3 ≤ s)
    (he : diag3 r * diag3 s ≤ m + 6*(r*s)^3) (hb : 31 ≤ ε*s) :
    (44/3-ε)*(r*s)^3 ≤ m := by
  have hr0 : 0 ≤ r := by linarith
  have ht := mul_le_mul_of_nonneg_right hb (show 0 ≤ r^3*s^2 by positivity)
  nlinarith only [ht,finite_44 hr hs he]

theorem lower_44 {U V : Finset G} (h : Unique U V) (hne : ¬ Congruent (plus U V) (minus U V))
    {ε : ℝ} (hε : 0 < ε) (hn : (31/ε)^2 ≤ ((plus U V).card:ℝ)) :
    44/3-ε ≤ (M (plus U V):ℝ) / ((plus U V).card:ℝ)^3 := by
  obtain ⟨hu,hv⟩ := sizes_ge_three hne
  have hr : (3:ℝ) ≤ U.card := by exact_mod_cast hu
  have hs : (3:ℝ) ≤ V.card := by exact_mod_cast hv
  have he := product_lower h hne
  rw [(size h).1,Nat.cast_mul] at hn ⊢
  have hc : 31/ε ≤ (U.card:ℝ) ∨ 31/ε ≤ (V.card:ℝ) := by
    by_contra! hlt
    exact (not_lt.mpr hn) (by rw [sq]; exact (mul_le_mul_of_nonneg_right hlt.1.le (Nat.cast_nonneg V.card)).trans_lt (mul_lt_mul_of_pos_left hlt.2 (by positivity)))
  have hr0 : (0:ℝ) < U.card := by linarith
  have hs0 : (0:ℝ) < V.card := by linarith
  apply (le_div_iff₀ (by positivity)).mpr
  rcases hc with hc|hc
  · rw [mul_comm (U.card:ℝ) (V.card:ℝ)]
    rw [mul_comm (diag3 _),mul_comm (U.card:ℝ) (V.card:ℝ)] at he
    exact factor_error hs hr he (by rw [mul_comm]; exact (div_le_iff₀ hε).mp hc)
  · exact factor_error hr hs he (by rw [mul_comm]; exact (div_le_iff₀ hε).mp hc)

theorem lower_30 {U V : Finset G} (h : Unique U V) (hne : ¬ Congruent (plus U V) (minus U V))
    {ε : ℝ} (hε : 0 < ε) (hu : 108/ε ≤ (U.card:ℝ)) (hv : 108/ε ≤ (V.card:ℝ)) :
    30-ε ≤ (M (plus U V):ℝ) / ((plus U V).card:ℝ)^3 := by
  obtain ⟨hu',hv'⟩ := sizes_ge_three hne
  have hr : (3:ℝ) ≤ U.card := by exact_mod_cast hu'
  have hs : (3:ℝ) ≤ V.card := by exact_mod_cast hv'
  have hr0 : (0:ℝ) < U.card := by linarith
  have hs0 : (0:ℝ) < V.card := by linarith
  have h₁ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).mp hu)
    (show 0 ≤ (U.card:ℝ)^2*(V.card:ℝ)^3 by positivity)
  have h₂ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).mp hv)
    (show 0 ≤ (U.card:ℝ)^3*(V.card:ℝ)^2 by positivity)
  rw [(size h).1,Nat.cast_mul]
  apply (le_div_iff₀ (by positivity)).mpr
  nlinarith only [finite_30 hr hs (product_lower h hne),h₁,h₂]

variable {ι : Type*} {l : Filter ι}

theorem eventual_44 (U V : ι → Finset G) (h : ∀ i, Unique (U i) (V i))
    (hne : ∀ i, ¬ Congruent (plus (U i) (V i)) (minus (U i) (V i)))
    (hn : Tendsto (fun i => (plus (U i) (V i)).card) l atTop) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l,
      44/3-ε ≤ (M (plus (U i) (V i)):ℝ) / ((plus (U i) (V i)).card:ℝ)^3 := by
  intro ε hε
  have hh := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hn
  filter_upwards [hh.eventually (eventually_ge_atTop ((31/ε)^2))] with i hi
  exact lower_44 (h i) (hne i) hε hi

theorem eventual_30 (U V : ι → Finset G) (h : ∀ i, Unique (U i) (V i))
    (hne : ∀ i, ¬ Congruent (plus (U i) (V i)) (minus (U i) (V i)))
    (hu : Tendsto (fun i => (U i).card) l atTop) (hv : Tendsto (fun i => (V i).card) l atTop) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l,
      30-ε ≤ (M (plus (U i) (V i)):ℝ) / ((plus (U i) (V i)).card:ℝ)^3 := by
  intro ε hε
  have h₁ := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hu
  have h₂ := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hv
  filter_upwards [h₁.eventually (eventually_ge_atTop (108/ε)),h₂.eventually (eventually_ge_atTop (108/ε))] with i hi hj
  exact lower_30 (h i) (hne i) hε hi hj
end PhaseRecovery.Direct
#print axioms PhaseRecovery.Direct.eventual_44
#print axioms PhaseRecovery.Direct.eventual_30

