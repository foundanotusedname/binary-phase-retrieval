import Pilot.PhaseRecovery.WeakMahler

open Finset Filter
noncomputable section
namespace PhaseRecovery.Laurent

theorem mod_four {ι : Type*} 
    (X : Finset ℤ) (hx : X.Nonempty) (I : Finset ι) (P : ι → Poly)
    (hz : binary X = ∏ i ∈ I, P i) (hp : ∀ i ∈ I, Nonreciprocal (P i))
    (hs : ∀ i ∈ I, (keys 3 (P i)).card ≤ 4) :
    12*(X.card:ℝ)^3-306*((X.card:ℝ)^2+(X.card:ℝ)^(fourExponent)*
      (1+6*(Real.log X.card/(2*Real.log (32/25))))) ≤ M X := by
  have hi := smyth_count (32/25) (by norm_num) weak_mahler X hx I P hz hp
  have h5 (i) (h : i ∈ I) : mass (mark 3) (P i) ≤ 101/25 := by
    rw [mark_eq]
    have h4 : ((keys 3 (P i)).card:ℝ) ≤ 4 := by exact_mod_cast hs i h
    linarith
  have hprod : (∏ i ∈ I, mass (mark 3) (P i)) ≤ (X.card:ℝ)^(fourExponent) := by
    refine le_trans ?_ (sparse_pow (32/25) (by norm_num) (101/25) (by norm_num) _ _ (card_pos.mpr hx) hi)
    rw [← prod_const (s := I)]
    exact prod_le_prod (fun i _ => mass_nonneg (mark_nonneg _) _) h5
  have hsum : (∑ i ∈ I, ((mass (mark 3) (P i))^2+3*mass (mark 3) (P i)-4)) ≤ (I.card:ℝ)*36 := by
    rw [← nsmul_eq_mul,← sum_const (s := I)]
    refine sum_le_sum fun i hi' => ?_
    nlinarith only [h5 i hi',pow_le_pow_left₀ (mass_nonneg (mark_nonneg 3) (P i)) (h5 i hi') 2]
  have hN : count9 I P ≤ (X.card:ℝ)^(fourExponent)*(1+6*(Real.log X.card/(2*Real.log (32/25)))) := by
    have h0 := (Nat.cast_nonneg (α := ℝ) I.card).trans hi
    unfold count9
    refine le_trans (mul_le_mul_of_nonneg_left (show _ ≤ 1+6*(Real.log X.card/(2*Real.log (32/25))) from by linarith only [hsum,hi]) (prod_nonneg fun _ _ => mass_nonneg (mark_nonneg _) _)) ?_
    exact mul_le_mul_of_nonneg_right hprod (by linarith only [h0])
  have h1 : tripleEnergy X + 9*X.card^2 = M X + 6*X.card^3 + 4*X.card := by
    rw [← tripleEnergy_partition,add_assoc,permutation_count]; ring
  have h2 : (tripleEnergy X:ℝ)+9*(X.card:ℝ)^2 = (M X:ℝ)+6*(X.card:ℝ)^3+4*X.card := by exact_mod_cast h1
  have hcard : (1:ℝ) ≤ X.card := by exact_mod_cast card_pos.mpr hx
  nlinarith only [(theorem_B3 X I P hz hx).2.2,hN,h2,hcard,sq_nonneg ((X.card:ℝ)-1)]

theorem mod_four_error (ε n : ℝ) (hε : 0 < ε) (hn : 1 ≤ n)
    (hu : 306*(2+60/Real.log (32/25))/ε ≤ n^((1:ℝ)/20)) :
    306*(n^2+n^(fourExponent)*(1+6*(Real.log n/(2*Real.log (32/25))))) ≤ ε*n^3 := by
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
  have hL : 0 < Real.log (32/25) := Real.log_pos (by norm_num)
  have ha : 1+6*(Real.log n/(2*Real.log (32/25))) ≤ (1+60/Real.log (32/25))*u := by
    have hdiv : 6*(Real.log n/(2*Real.log (32/25))) ≤ 60/Real.log (32/25)*u := by
      rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) hL]
      have hlogn : 6*Real.log n ≤ 120*u := by linarith only [hlog,hlog']
      linarith only [mul_le_mul_of_nonneg_right hlogn hL.le]
    rw [add_mul,one_mul]
    exact add_le_add h1 hdiv
  have hb : n^(fourExponent)*u^2 ≤ n^3 := by
    unfold u
    rw [← Real.rpow_mul_natCast h0.le,← Real.rpow_add h0]
    calc
      _ ≤ n^(3:ℝ) := Real.rpow_le_rpow_of_exponent_le hn (by push_cast; linarith only [fourExponent_lt])
      _ = _ := by simpa using Real.rpow_natCast n 3
  have hd : n^2*u ≤ n^3 := by simpa only [← pow_succ] using mul_le_mul_of_nonneg_left h2 (sq_nonneg n)
  have he : 306*(2+60/Real.log (32/25)) ≤ u*ε := (div_le_iff₀ hε).mp hu
  apply le_of_mul_le_mul_right _ hp
  have hv := mul_le_mul_of_nonneg_right he (show 0 ≤ n^3 by positivity)
  have hw := mul_le_mul_of_nonneg_left hb (show 0 ≤ 1+60/Real.log (32/25) by positivity)
  have hy := mul_le_mul_of_nonneg_left ha (show 0 ≤ n^(fourExponent)*u by positivity)
  linarith only [hv,hw,hy,hd]

theorem mod_four_eventual (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℝ, ∀ (X : Finset ℤ), N ≤ (X.card:ℝ) → ∀ (ι : Type) (I : Finset ι) (P : ι → Poly),
      binary X = ∏ i ∈ I, P i → (∀ i ∈ I, Nonreciprocal (P i)) →
      (∀ i ∈ I, (keys 3 (P i)).card ≤ 4) → (12-ε)*(X.card:ℝ)^3 ≤ M X := by
  obtain ⟨A,hA⟩ := eventually_atTop.1 ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/20)).eventually
    (eventually_ge_atTop (306*(2+60/Real.log (32/25))/ε)))
  refine ⟨max 1 A,?_⟩
  intro X hn ι I P hz hp hs
  obtain ⟨h1,h2⟩ := max_le_iff.mp hn
  have hx : X.Nonempty := card_pos.mp (by exact_mod_cast h1)
  have he := mod_four_error ε X.card hε h1 (hA _ h2)
  have hf := mod_four X hx I P hz hp hs
  linarith only [he,hf]

end PhaseRecovery.Laurent
#print axioms PhaseRecovery.Laurent.mod_four_eventual
