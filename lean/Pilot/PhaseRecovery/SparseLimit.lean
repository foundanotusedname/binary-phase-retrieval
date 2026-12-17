import Pilot.PhaseRecovery.Sparse
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Finset Filter
noncomputable section
namespace PhaseRecovery.Laurent

theorem beta_gap (θ : ℝ) (hθ : 1 < θ) (hr : θ^3 = θ+1) : betaZero θ + 2*(1/20:ℝ) < 3 := by
  have h : betaZero θ ≤ bZero θ := div_le_div_of_nonneg_right
    (Real.log_le_log (by norm_num) (by norm_num)) (mul_pos (by norm_num) (Real.log_pos hθ)).le
  linarith only [h,bZero_lt θ hθ hr]

theorem mod_error (θ ε n : ℝ) (hθ : 1 < θ) (hr : θ^3 = θ+1) (hε : 0 < ε) (hn : 1 ≤ n)
    (hu : 306*(2+60/Real.log θ)/ε ≤ n^((1:ℝ)/20)) :
    306*(n^2+n^(betaZero θ)*(1+6*(Real.log n/(2*Real.log θ)))) ≤ ε*n^3 := by
  let u := n^((1:ℝ)/20)
  have h0 : 0 < n := by linarith
  have h1 : 1 ≤ u := Real.one_le_rpow hn (by norm_num)
  have h2 : u ≤ n := by
    calc
      _ ≤ n ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
      _ = _ := Real.rpow_one _
  have hp : 0 < u := by linarith
  have hlog := Real.log_le_sub_one_of_pos hp
  have hlog' : Real.log u = 1/20 * Real.log n := Real.log_rpow h0 _
  have hL : 0 < Real.log θ := Real.log_pos hθ
  have ha : 1+6*(Real.log n/(2*Real.log θ)) ≤ (1+60/Real.log θ)*u := by
    have hdiv : 6*(Real.log n/(2*Real.log θ)) ≤ 60/Real.log θ*u := by
      rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) hL]
      have hlogn : 6*Real.log n ≤ 120*u := by linarith only [hlog,hlog']
      linarith only [mul_le_mul_of_nonneg_right hlogn hL.le]
    rw [add_mul,one_mul]
    exact add_le_add h1 hdiv
  have hb : n^(betaZero θ)*u^2 ≤ n^3 := by
    unfold u
    rw [← Real.rpow_mul_natCast h0.le,← Real.rpow_add h0]
    calc
      _ ≤ n^(3:ℝ) := Real.rpow_le_rpow_of_exponent_le hn (by push_cast; linarith only [beta_gap θ hθ hr])
      _ = _ := by simpa using Real.rpow_natCast n 3
  have hd : n^2*u ≤ n^3 := by simpa only [← pow_succ] using mul_le_mul_of_nonneg_left h2 (sq_nonneg n)
  have he : 306*(2+60/Real.log θ) ≤ u*ε := (div_le_iff₀ hε).mp hu
  apply le_of_mul_le_mul_right _ hp
  have hv := mul_le_mul_of_nonneg_right he (show 0 ≤ n^3 by positivity)
  have hw := mul_le_mul_of_nonneg_left hb (show 0 ≤ 1+60/Real.log θ by positivity)
  have hy := mul_le_mul_of_nonneg_left ha (show 0 ≤ n^(betaZero θ)*u by positivity)
  linarith only [hv,hw,hy,hd]

theorem sparse_growth (b n M : ℝ) (hb : b < 173/60) (hn : 1 ≤ n)
    (hu : 12 ≤ n^((1:ℝ)/60)) (hm : n^((3:ℝ)+(3-b)/7)-(6*n^3-9*n^2+4*n) ≤ M) :
    (1/2:ℝ)*n^((3:ℝ)+1/60) ≤ M := by
  have h0 : 0 < n := by linarith
  have ha := Real.rpow_le_rpow_of_exponent_le hn (show (3:ℝ)+1/60 ≤ 3+(3-b)/7 by linarith)
  have he : n^((3:ℝ)+1/60) = n^3*n^((1:ℝ)/60) := by
    rw [Real.rpow_add h0,show n^(3:ℝ) = n^3 by simpa using Real.rpow_natCast n 3]
  have h2 : n ≤ n^2 := by nlinarith
  linarith only [ha,hm,he,mul_le_mul_of_nonneg_left hu (show 0 ≤ n^3 by positivity),h2,hn]

theorem cor_smyth_eventual (θ : ℝ) (hθ : 1 < θ) (hr : θ^3 = θ+1)
    (smyth : ∀ P : Poly, Nonreciprocal P → θ ≤ mahler P) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℝ, ∀ (X : Finset ℤ), N ≤ (X.card:ℝ) → ∀ (ι : Type) (I : Finset ι) (P : ι → Poly),
      binary X = ∏ i ∈ I, P i → (∀ i ∈ I, Nonreciprocal (P i)) →
      ((∀ i ∈ I, (keys 3 (P i)).card ≤ 5) → (12-ε)*(X.card:ℝ)^3 ≤ M X) ∧
      ((∀ i ∈ I, (P i).support.card ≤ 5) → (1/2:ℝ)*(X.card:ℝ)^((3:ℝ)+1/60) ≤ M X) := by
  obtain ⟨A,hA⟩ := eventually_atTop.1 ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/20)).eventually
    (eventually_ge_atTop (306*(2+60/Real.log θ)/ε)))
  obtain ⟨B,hB⟩ := eventually_atTop.1 ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/60)).eventually
    (eventually_ge_atTop 12))
  refine ⟨max 1 (max A B),?_⟩
  intro X hn ι I P hz hP
  obtain ⟨h1,h2⟩ := max_le_iff.mp hn
  obtain ⟨ha,hb⟩ := max_le_iff.mp h2
  have hx : X.Nonempty := card_pos.mp (by exact_mod_cast h1)
  constructor
  · intro hs
    have he := mod_error θ ε X.card hθ hr hε h1 (hA _ ha)
    have hf := cor_smyth_mod θ hθ smyth X hx I P hz hP hs
    linarith only [he,hf]
  · intro hs
    obtain ⟨hl,hm⟩ := cor_smyth_sparse θ hθ hr smyth X hx I P hz hP hs
    exact sparse_growth _ _ _ hl h1 (hB _ hb) hm

end PhaseRecovery.Laurent
#print axioms PhaseRecovery.Laurent.cor_smyth_eventual
