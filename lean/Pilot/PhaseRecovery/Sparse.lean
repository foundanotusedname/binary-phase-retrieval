import Pilot.PhaseRecovery.Mahler
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Finset
noncomputable section
namespace PhaseRecovery.Laurent

def bZero (θ : ℝ) := Real.log (5*735/729) / (2*Real.log θ)
def betaZero (θ : ℝ) := Real.log 5 / (2*Real.log θ)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
theorem bZero_lt (θ : ℝ) (hθ : 1 < θ) (hroot : θ^3 = θ+1) : bZero θ < 173/60 := by
  have hx : (13247:ℝ)/10000 < θ := by
    by_contra! h
    have he := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ θ^2+(13247/10000)*θ+(13247/10000)^2-1 by nlinarith)
    linarith only [he,hroot]
  have hn : (5*735/729:ℝ)^30 < (13247/10000:ℝ)^173 := by norm_num
  have hr := Real.log_lt_log (by positivity) (hn.trans_le (pow_le_pow_left₀ (by norm_num) hx.le 173))
  rw [Real.log_pow,Real.log_pow] at hr
  push_cast at hr
  unfold bZero
  rw [div_lt_iff₀ (mul_pos (by norm_num) (Real.log_pos hθ))]
  linarith only [hr]

theorem sparse_pow (θ : ℝ) (hθ : 1 < θ) (v : ℝ) (hv : 1 ≤ v) (n l : ℕ) (hn : 0 < n)
    (hl : (l:ℝ) ≤ Real.log n/(2*Real.log θ)) :
    v^l ≤ (n:ℝ)^(Real.log v/(2*Real.log θ)) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hv' : 0 < v := by linarith
  rw [← Real.log_le_log_iff (pow_pos hv' l) (Real.rpow_pos_of_pos hn' _),Real.log_pow,Real.log_rpow hn']
  calc
    _ ≤ Real.log n/(2*Real.log θ)*Real.log v := mul_le_mul_of_nonneg_right hl (Real.log_nonneg hv)
    _ = _ := by ring

theorem omega_five (v : ℕ) (h : v ≤ 5) : omega v ≤ 5*735/729 := by
  have hv : (v:ℝ) ≤ 5 := by exact_mod_cast h
  have ht : tripleCount v ≤ tripleCount 5 := by unfold tripleCount; gcongr
  unfold omega charge
  norm_num [tripleCount] at ht
  unfold tripleCount
  linarith only [ht,hv]

theorem smyth_sparse {ι : Type*} (θ : ℝ) (hθ : 1 < θ)
    (smyth : ∀ P : Poly, Nonreciprocal P → θ ≤ mahler P)
    (X : Finset ℤ) (hx : X.Nonempty) (I : Finset ι) (P : ι → Poly)
    (hz : binary X = ∏ i ∈ I, P i) (hp : ∀ i ∈ I, Nonreciprocal (P i))
    (hs : ∀ i ∈ I, (P i).support.card ≤ 5) :
    negSix (binary X) ≤ (X.card:ℝ)^(bZero θ) := by
  have hi := smyth_count θ hθ smyth X hx I P hz hp
  refine (theorem_B4_product _ I P hz).trans ?_
  refine le_trans ?_ (sparse_pow θ hθ (5*735/729) (by norm_num) _ _ (card_pos.mpr hx) hi)
  rw [← prod_const (s := I)]
  exact prod_le_prod (fun i _ => omega_nonneg _) fun i h => omega_five _ (hs i h)

theorem moment_solve (X : Finset ℤ) (hx : X.Nonempty) (b : ℝ)
    (h : negSix (binary X) ≤ (X.card:ℝ)^b) :
    (X.card:ℝ)^((3:ℝ)+(3-b)/7) - (6*(X.card:ℝ)^3 - 9*(X.card:ℝ)^2 + 4*X.card) ≤ M X := by
  have hn : (0:ℝ) < X.card := Nat.cast_pos.mpr (card_pos.mpr hx)
  have hm := NegativeMoment.negative_sixth X
  rw [← negSix_binary] at hm
  have ht := hm.trans (mul_le_mul_of_nonneg_left h (by positivity))
  have he : ((X.card:ℝ)^((3:ℝ)+(3-b)/7))^7 * (X.card:ℝ)^b = (X.card:ℝ)^24 := by
    rw [← Real.rpow_mul_natCast hn.le,← Real.rpow_add hn]
    rw [show ((3:ℝ)+(3-b)/7)*↑(7:ℕ)+b = (24:ℕ) by push_cast; ring, Real.rpow_natCast]
  have hb : (X.card:ℝ)^((3:ℝ)+(3-b)/7) ≤ tripleEnergy X := by
    by_contra! hlt
    have hpow := pow_lt_pow_left₀ hlt (Nat.cast_nonneg _) (by decide : 7 ≠ 0)
    exact (not_lt_of_ge ht) ((mul_lt_mul_of_pos_right hpow (Real.rpow_pos_of_pos hn b)).trans_eq he)
  have h1 : tripleEnergy X + 9*X.card^2 = M X + 6*X.card^3 + 4*X.card := by
    rw [← tripleEnergy_partition,add_assoc,permutation_count]; ring
  have h2 : (tripleEnergy X:ℝ)+9*(X.card:ℝ)^2 = (M X:ℝ)+6*(X.card:ℝ)^3+4*X.card := by exact_mod_cast h1
  linarith only [hb,h2]

theorem cor_smyth_sparse {ι : Type*} (θ : ℝ) (hθ : 1 < θ) (hroot : θ^3 = θ+1)
    (smyth : ∀ P : Poly, Nonreciprocal P → θ ≤ mahler P)
    (X : Finset ℤ) (hx : X.Nonempty) (I : Finset ι) (P : ι → Poly)
    (hz : binary X = ∏ i ∈ I, P i) (hp : ∀ i ∈ I, Nonreciprocal (P i))
    (hs : ∀ i ∈ I, (P i).support.card ≤ 5) :
    bZero θ < 173/60 ∧ (X.card:ℝ)^((3:ℝ)+(3-bZero θ)/7) -
      (6*(X.card:ℝ)^3 - 9*(X.card:ℝ)^2 + 4*X.card) ≤ M X :=
  ⟨bZero_lt θ hθ hroot,moment_solve X hx _ (smyth_sparse θ hθ smyth X hx I P hz hp hs)⟩

theorem cor_smyth_mod {ι : Type*} (θ : ℝ) (hθ : 1 < θ)
    (smyth : ∀ P : Poly, Nonreciprocal P → θ ≤ mahler P)
    (X : Finset ℤ) (hx : X.Nonempty) (I : Finset ι) (P : ι → Poly)
    (hz : binary X = ∏ i ∈ I, P i) (hp : ∀ i ∈ I, Nonreciprocal (P i))
    (hs : ∀ i ∈ I, (keys 3 (P i)).card ≤ 5) :
    12*(X.card:ℝ)^3-306*((X.card:ℝ)^2+(X.card:ℝ)^(betaZero θ)*
      (1+6*(Real.log X.card/(2*Real.log θ)))) ≤ M X := by
  have hi := smyth_count θ hθ smyth X hx I P hz hp
  have h5 (i) (h : i ∈ I) : mass (mark 3) (P i) ≤ 5 := by rw [mark_eq]; exact_mod_cast hs i h
  have hprod : (∏ i ∈ I, mass (mark 3) (P i)) ≤ (X.card:ℝ)^(betaZero θ) := by
    refine le_trans ?_ (sparse_pow θ hθ 5 (by norm_num) _ _ (card_pos.mpr hx) hi)
    rw [← prod_const (s := I)]
    exact prod_le_prod (fun i _ => mass_nonneg (mark_nonneg _) _) h5
  have hsum : (∑ i ∈ I, ((mass (mark 3) (P i))^2+3*mass (mark 3) (P i)-4)) ≤ (I.card:ℝ)*36 := by
    rw [← nsmul_eq_mul,← sum_const (s := I)]
    refine sum_le_sum fun i hi' => ?_
    nlinarith only [h5 i hi',pow_le_pow_left₀ (mass_nonneg (mark_nonneg 3) (P i)) (h5 i hi') 2]
  have hN : count9 I P ≤ (X.card:ℝ)^(betaZero θ)*(1+6*(Real.log X.card/(2*Real.log θ))) := by
    have h0 := (Nat.cast_nonneg (α := ℝ) I.card).trans hi
    unfold count9
    refine le_trans (mul_le_mul_of_nonneg_left (show _ ≤ 1+6*(Real.log X.card/(2*Real.log θ)) from by linarith only [hsum,hi]) (prod_nonneg fun _ _ => mass_nonneg (mark_nonneg _) _)) ?_
    exact mul_le_mul_of_nonneg_right hprod (by linarith only [h0])
  have h1 : tripleEnergy X + 9*X.card^2 = M X + 6*X.card^3 + 4*X.card := by
    rw [← tripleEnergy_partition,add_assoc,permutation_count]; ring
  have h2 : (tripleEnergy X:ℝ)+9*(X.card:ℝ)^2 = (M X:ℝ)+6*(X.card:ℝ)^3+4*X.card := by exact_mod_cast h1
  have hcard : (1:ℝ) ≤ X.card := by exact_mod_cast card_pos.mpr hx
  nlinarith only [(theorem_B3 X I P hz hx).2.2,hN,h2,hcard,sq_nonneg ((X.card:ℝ)-1)]

end PhaseRecovery.Laurent
#print axioms PhaseRecovery.Laurent.cor_smyth_sparse
#print axioms PhaseRecovery.Laurent.cor_smyth_mod
