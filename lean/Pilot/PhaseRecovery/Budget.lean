import Pilot.PhaseRecovery.Enumerate
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Pilot.PhaseRecovery.Lattice

open Real Filter
namespace PhaseRecovery.LinearPool
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem slack_le (X : Finset G) (hn : 3 ≤ X.card) :
    X.card^2 * poolSlack X ≤ 6*M X := by
  have h₁ : X.card^2 ≤ 2*(X.card*(X.card-1)) := by
    have hh : X.card ≤ 2*(X.card-1) := by omega
    nlinarith only [Nat.mul_le_mul_left X.card hh]
  have h₂ : X.card*(X.card-1) * poolSlack X ≤ 2*H X+E X := Nat.mul_div_le _ _
  have h₃ := (Nat.le_mul_of_pos_left (E X) (by omega : 0 < X.card)).trans (nE_le_M X)
  have h₄ : H X ≤ M X := min_le_left _ _
  nlinarith only [Nat.mul_le_mul_right (poolSlack X) h₁,h₂,h₃,h₄]

theorem pool_scale (X : Finset G) (hn : 3 ≤ X.card) {z : ℝ}
    (hz : 0 ≤ z) (hsmall : 1000*z ≤ X.card) (hm : (M X:ℝ) ≤ (X.card:ℝ)^2*z) :
    (E X:ℝ) ≤ X.card*z ∧ (poolSlack X:ℝ) ≤ 6*z ∧
    (cap X.card (poolSlack X) (E X):ℝ) ≤ 50*z := by
  have hn' : (3:ℝ) ≤ X.card := by exact_mod_cast hn
  have hn0 : (0:ℝ) < X.card := by linarith
  have he : (E X:ℝ) ≤ X.card*z := by
    apply le_of_mul_le_mul_left _ hn0
    have h : (X.card:ℝ)*E X ≤ M X := by exact_mod_cast nE_le_M X
    nlinarith only [h,hm]
  have hk : (poolSlack X:ℝ) ≤ 6*z := by
    apply le_of_mul_le_mul_left _ (pow_pos hn0 2)
    have h : (X.card:ℝ)^2 * poolSlack X ≤ 6*M X := by exact_mod_cast slack_le X hn
    nlinarith only [h,hm]
  refine ⟨he,hk,?_⟩
  let k := poolSlack X
  let r := (2*X.card*k+k^2+E X)/(X.card-1)
  have h : (X.card-1:ℕ)*r ≤ 2*X.card*k+k^2+E X := Nat.mul_div_le _ _
  have hr : ((X.card-1:ℕ):ℝ)*r ≤ 2*(X.card:ℝ)*k+(k:ℝ)^2+E X := by exact_mod_cast h
  rw [Nat.cast_sub (by omega : 1 ≤ X.card),Nat.cast_one] at hr
  have hk' : (k:ℝ) ≤ X.card := by change (k:ℝ) ≤ 6*z at hk; linarith
  have hq : (k:ℝ)^2 ≤ (X.card:ℝ)*k := by nlinarith [mul_le_mul_of_nonneg_right hk' (Nat.cast_nonneg (α := ℝ) k)]
  have hr' : (r:ℝ) ≤ 44*z := by
    apply le_of_mul_le_mul_left _ (show 0 < (X.card:ℝ)-1 by linarith)
    change (k:ℝ) ≤ 6*z at hk
    nlinarith only [hr,hq,he,mul_le_mul_of_nonneg_left hk hn0.le,mul_le_mul_of_nonneg_right hn' hz,hz]
  change ((k+r:ℕ):ℝ) ≤ 50*z
  rw [Nat.cast_add]
  exact (add_le_add hk hr').trans_eq (by ring)

theorem budget_scale {n w e : ℕ} {z : ℝ} (hn : 3 ≤ n) (hz : 0 ≤ z)
    (hl : (n:ℝ) ≤ z^2) (ht : (1000*z)^7 < (n:ℝ)^4)
    (he : (e:ℝ) ≤ n*z) (hw : (w:ℝ) ≤ 50*z) :
    (budget n w e:ℝ) * n ≤ 201600*z^2 := by
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (1:ℝ) ≤ n := by linarith
  have hsmall : 1000*z < (n:ℝ) := by
    by_contra! h
    exact (lt_irrefl _) (ht.trans_le ((pow_le_pow_right₀ h1 (by decide : 4 ≤ 7)).trans
      (pow_le_pow_left₀ (Nat.cast_nonneg n) h 7)))
  have t₁ : 8*w ≤ n := by
    have h : 8*(w:ℝ) ≤ n := by linarith
    exact_mod_cast h
  have t₂ : 256*w^4*(e+2*w^3) < n^4 := by
    have he' : (e:ℝ) ≤ z^3 := he.trans (by nlinarith [mul_le_mul_of_nonneg_right hl hz])
    have h : 256*(w:ℝ)^4*(e+2*(w:ℝ)^3) < (n:ℝ)^4 := by
      calc
        _ ≤ 256*(50*z)^4*(z^3 + 2*(50*z)^3) := by gcongr
        _ ≤ (1000*z)^7 := by nlinarith only [pow_nonneg hz 7]
        _ < _ := ht
    exact_mod_cast h
  have hb : n^2 * budget n w e ≤ 80*w^2+32*w*e := by
    rw [budget,if_pos ⟨t₁,t₂⟩]
    exact (Nat.mul_le_mul_left _ (min_le_right _ _)).trans (Nat.mul_div_le _ _)
  have hb' : (n:ℝ)^2 * budget n w e ≤ 80*(w:ℝ)^2+32*(w:ℝ)*e := by exact_mod_cast hb
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < n by linarith)
  calc
    _ = (n:ℝ)^2 * budget n w e := by ring
    _ ≤ _ := hb'
    _ ≤ 80*(50*z)^2+32*(50*z)*(n*z) := by gcongr
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right h1 (sq_nonneg z)]

end PhaseRecovery.LinearPool
#print axioms PhaseRecovery.LinearPool.budget_scale

