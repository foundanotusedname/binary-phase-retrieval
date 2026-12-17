import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Pilot.PhaseRecovery.CyclicExponent
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter Topology
noncomputable section
namespace PhaseRecovery.Switch

def normalizedPoly (u : ℝ) := (127-108*u-96*u^2+81*u^3-4*u^4)/(2+u)^(5/2:ℝ)

theorem norm_algebra (s m n : ℝ) (hs : 0 < s) (hc : n = 2*s^2+s)
    (he : m + 108*s^4+96*s^3+4*s = 127*s^5+81*s^2) :
    m/n^(5/2:ℝ) = normalizedPoly s⁻¹ := by
  have hcard : n = (2+s⁻¹)*s^2 := by rw [hc]; field_simp; ring
  have hp : (s^2)^((5:ℝ)/2) = s^5 := by
    rw [← Real.rpow_natCast_mul hs.le,show (↑(2:ℕ):ℝ)*(5/2:ℝ) = ↑(5:ℕ) by norm_num,Real.rpow_natCast]
  have hn : m/s^5 = 127-108*s⁻¹-96*(s⁻¹)^2+81*(s⁻¹)^3-4*(s⁻¹)^4 := by
    rw [show m = 127*s^5+81*s^2-108*s^4-96*s^3-4*s by linarith only [he]]
    field_simp
    ring
  rw [normalizedPoly,hcard,Real.mul_rpow (by positivity) (sq_nonneg s),hp,mul_comm _ (s^5),← div_div,hn]

theorem norm_specialize (s m n : ℕ) (hs : 0 < s) (hc : n = 2*s^2+s)
    (hm : m+108*s^4+96*s^3+4*s = 127*s^5+81*s^2) :
    (m:ℝ)/(n:ℝ)^(5/2:ℝ) = normalizedPoly (s:ℝ)⁻¹ := by
  exact norm_algebra _ _ _ (Nat.cast_pos.mpr hs) (by exact_mod_cast hc) (by exact_mod_cast hm)

theorem normalized_cont : ContinuousAt normalizedPoly 0 := by
  unfold normalizedPoly
  apply ContinuousAt.div
  · fun_prop
  · have h : ContinuousAt (fun u : ℝ => 2 + u) 0 := continuousAt_const.add continuousAt_id
    exact h.rpow_const (Or.inl (by norm_num))
  · positivity

theorem cyclic_limit : Tendsto (fun k : ℕ => normalizedPoly (↑k:ℝ)⁻¹) atTop (𝓝 (127/(2:ℝ)^(5/2:ℝ))) := by
  have hi : Tendsto (fun k : ℕ => (↑k:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h0 : normalizedPoly 0 = 127/(2:ℝ)^(5/2:ℝ) := by simp [normalizedPoly]
  rw [← h0]
  exact normalized_cont.tendsto.comp hi

theorem norm_formula (s : ℕ) [NeZero s] (hs : 2 ≤ s) :
    (M (cyclicX s):ℝ) / ((cyclicX s).card:ℝ)^(5/2:ℝ) = normalizedPoly (↑s:ℝ)⁻¹ := by
  have he := cyclic_exact s hs
  exact norm_specialize s (M (cyclicX s)) (cyclicX s).card (by omega) he.1 he.2.2.2.2

theorem cyclic_real_limit (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ s : ℕ, ∀ [NeZero s], N ≤ s →
    |(M (cyclicX s):ℝ) / ((cyclicX s).card:ℝ)^(5/2:ℝ) - 127/(2:ℝ)^(5/2:ℝ)| < ε := by
  obtain ⟨n,hn⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp cyclic_limit ε hε)
  refine ⟨max 2 n,?_⟩
  intro s inst hs
  rw [norm_formula s (le_trans (le_max_left _ _) hs),← Real.dist_eq]
  exact hn _ (le_trans (le_max_right _ _) hs)

end PhaseRecovery.Switch
#print axioms PhaseRecovery.Switch.cyclic_real_limit
