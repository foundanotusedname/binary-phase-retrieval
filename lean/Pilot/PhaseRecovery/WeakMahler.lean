import Pilot.PhaseRecovery.Probe
import Pilot.PhaseRecovery.SparseLimit

open Filter MeasureTheory Finset AddCircle Real
open scoped Topology
noncomputable section
namespace PhaseRecovery.Laurent

theorem gap_scalar (x c B : ℝ) (hx : 1/2 ≤ |x|) (hc : |c| = 1)
    (h : ∀ r : ℝ, c^2+(x+r*c)^2 ≤ (1+r^2)*B) : 41/25 ≤ B := by
  have he : c^2 = 1 := by rw [← sq_abs,hc,one_pow]
  have hs : 1/2 ≤ x ∨ x ≤ -(1/2) := by
    rcases le_total 0 x with h0|h0
    · rw [abs_of_nonneg h0] at hx
      exact Or.inl hx
    · rw [abs_of_nonpos h0] at hx
      exact Or.inr (by linarith)
  rcases hs with ha|ha
  · have ht := h (4/5*c)
    have hcc : c*c = 1 := by rw [← sq,he]
    simp only [mul_assoc,hcc,mul_pow,he] at ht
    nlinarith [sq_nonneg (x-1/2)]
  · have ht := h (-(4/5)*c)
    have hcc : c*c = 1 := by rw [← sq,he]
    simp only [mul_assoc,hcc,mul_pow,he] at ht
    nlinarith [sq_nonneg (x+1/2)]

theorem smooth_gap (P : Poly) (hn : Nonreciprocal P) (hu : mahler P < 2)
    {δ : ℝ} (hδ : 0 < δ) : 41/25 ≤ smoothMass P δ := by
  obtain ⟨b,hQ,hb,habs,hc,hne,hP,hQb,hv⟩ := unit_ends P hn hu
  obtain ⟨j,hj,hd⟩ := integer_gap P hQ hne hc hP hQb
  obtain ⟨he,hne'⟩ := hd δ
  have h1 : (1:ℝ) ≤ |directional P δ P j - directional P δ hQ j| := by
    rw [he]
    exact_mod_cast int_abs_lower (sub_ne_zero.mpr hne')
  have hb' : b ∈ hQ.support := Finsupp.mem_support_iff.mpr (by rw [hc]; exact hb)
  have hp : |(P b:ℝ)| = 1 := by exact_mod_cast habs
  by_cases hh : 1/2 ≤ |directional P δ P j|
  · exact gap_scalar _ _ _ hh hp (probe_two P P (fun _ => rfl) hδ hj (Finsupp.mem_support_iff.mpr hb) hP)
  · have hh' : 1/2 ≤ |directional P δ hQ j| := by
      have h2 := abs_add_le (directional P δ P j) (-directional P δ hQ j)
      rw [abs_neg,← sub_eq_add_neg] at h2
      linarith only [hh,h1,h2]
    exact gap_scalar _ (hQ b:ℝ) _ hh' (by rw [hc]; exact hp) (probe_two P hQ hv hδ hj hb' hQb)

theorem weak_mahler_sq (P : Poly) (hn : Nonreciprocal P) : (41:ℝ)/25 ≤ mahler P ^ 2 := by
  by_cases hu : mahler P < 2
  · have hp : P ≠ 0 := by
      intro h
      apply hn
      subst P
      exact ⟨0,Or.inl (by simp [rev])⟩
    exact ge_of_tendsto (smoothMass_limit P hp) (Eventually.of_forall fun n => smooth_gap P hn hu (noise_pos n))
  · nlinarith

theorem weak_mahler (P : Poly) (hn : Nonreciprocal P) : (32:ℝ)/25 ≤ mahler P := by
  nlinarith [one_le_mahler P,weak_mahler_sq P hn]

theorem omega_four (v : ℕ) (h : v ≤ 4) : omega v ≤ (101:ℝ)/25 := by
  have hv : (v:ℝ) ≤ 4 := by exact_mod_cast h
  have ht : tripleCount v ≤ tripleCount 4 := by unfold tripleCount; gcongr
  unfold omega charge
  norm_num [tripleCount] at ht
  unfold tripleCount
  linarith only [ht,hv]

def fourExponent : ℝ := Real.log (101/25) / (2*Real.log (32/25))

set_option maxRecDepth 4096 in
theorem fourExponent_lt : fourExponent < 173/60 := by
  have hn : (101/25:ℝ)^30 < (32/25:ℝ)^173 := by norm_num
  have hh := Real.log_lt_log (by norm_num : (0:ℝ)<(101/25:ℝ)^30) hn
  rw [Real.log_pow,Real.log_pow] at hh
  push_cast at hh
  rw [fourExponent,div_lt_iff₀ (mul_pos (by norm_num) (Real.log_pos (by norm_num : (1:ℝ) < 32/25)))]
  linarith only [hh]

theorem sparse_four {ι : Type*} (X : Finset ℤ) (hx : X.Nonempty) (I : Finset ι) (P : ι → Poly)
    (hz : binary X = ∏ i ∈ I, P i) (hp : ∀ i ∈ I, Nonreciprocal (P i))
    (hs : ∀ i ∈ I, (P i).support.card ≤ 4) :
    (X.card:ℝ)^((3:ℝ)+(3-fourExponent)/7) -
      (6*(X.card:ℝ)^3 - 9*(X.card:ℝ)^2 + 4*X.card) ≤ M X := by
  have hi := smyth_count (32/25) (by norm_num) weak_mahler X hx I P hz hp
  apply moment_solve X hx
  refine (theorem_B4_product _ I P hz).trans ?_
  refine le_trans ?_ (sparse_pow (32/25) (by norm_num) (101/25) (by norm_num) _ _ (card_pos.mpr hx) hi)
  rw [← prod_const (s := I)]
  exact prod_le_prod (fun i _ => omega_nonneg _) fun i h => omega_four _ (hs i h)

theorem sparse_four_eventual :
    ∃ N : ℝ, ∀ (X : Finset ℤ), N ≤ (X.card:ℝ) → ∀ (ι : Type) (I : Finset ι) (P : ι → Poly),
      binary X = ∏ i ∈ I, P i → (∀ i ∈ I, Nonreciprocal (P i)) →
      (∀ i ∈ I, (P i).support.card ≤ 4) → (1/2:ℝ)*(X.card:ℝ)^((3:ℝ)+1/60) ≤ M X := by
  obtain ⟨B,hB⟩ := eventually_atTop.1 ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/60)).eventually
    (eventually_ge_atTop 12))
  refine ⟨max 1 B,?_⟩
  intro X hn ι I P hz hp hs
  obtain ⟨h1,h2⟩ := max_le_iff.mp hn
  have hx : X.Nonempty := card_pos.mp (by exact_mod_cast h1)
  exact sparse_growth _ _ _ fourExponent_lt h1 (hB _ h2) (sparse_four X hx I P hz hp hs)

end PhaseRecovery.Laurent
#print axioms PhaseRecovery.Laurent.weak_mahler_sq
#print axioms PhaseRecovery.Laurent.sparse_four_eventual
