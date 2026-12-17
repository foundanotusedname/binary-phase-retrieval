import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

open Real
noncomputable section
namespace PhaseRecovery.Cut

theorem size_scale {n δ : ℝ} (hn : 3 ≤ n) (hδ : 0 < δ) (hd : δ ≤ 1)
    (hv : 10000 ≤ n^(δ/1000)) :
    let v := n^(δ/1000)
    let q := √n
    let z := n^(3/10:ℝ)
    n^(5/2+δ/1000) = n^2*q*v ∧ 10000*v ≤ q ∧ 8*z*v ≤ q ∧
    1 ≤ z ∧ v^3 = z^(δ/100) := by
  have hn0 : 0 < n := by linarith
  have hn1 : 1 ≤ n := by linarith
  have hv0 : 0 < n^(δ/1000) := by positivity
  dsimp only
  rw [Real.sqrt_eq_rpow]
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [← Real.rpow_natCast n 2,← Real.rpow_add hn0,← Real.rpow_add hn0]
    congr 1; norm_num
  · refine (mul_le_mul_of_nonneg_right hv hv0.le).trans ?_
    rw [← Real.rpow_add hn0]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  · refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show 8 ≤ n^(δ/1000) by linarith) (by positivity)) hv0.le).trans ?_
    rw [← Real.rpow_add hn0,← Real.rpow_add hn0]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  · exact Real.one_le_rpow hn1 (by norm_num)
  · rw [← Real.rpow_mul_natCast hn0.le,← Real.rpow_mul hn0.le]
    congr 1; push_cast; ring

theorem scale_cube {n q v a : ℝ} (hnq : 0 ≤ q) (hq : q^2 = n) (hv : 10000*v ≤ q)
    (ha : a ≤ n^2*q*v) : 10000*a ≤ n^3 := by
  calc
    _ ≤ 10000*(n^2*q*v) := by linarith
    _ = n^2*q*(10000*v) := by ring
    _ ≤ n^2*q*q := by gcongr
    _ = n^3 := by rw [mul_assoc,← sq,hq]; ring

theorem scale_window {n m e a q v z : ℝ} (hn : 3 ≤ n) (hm : 0 ≤ m) (he : 0 ≤ e)
    (hne : n*e ≤ a) (hup : n^2*m ≤ 16*a) (hlo : (n-2*m)^2 ≤ 2*m*e)
    (hsmall : 10000*a ≤ n^3) (hq : 0 < q) (hq2 : q^2 = n) (hv : 10000 ≤ v)
    (hz : 8*z*v ≤ q) (ha : a ≤ n^2*q*v) :
    z ≤ m ∧ ((√e+√(e+n*m))/n)*√m ≤ v^3 ∧ m*(3*m/n) ≤ v^3 := by
  have hn0 : 0 < n := by linarith
  have hv0 : 0 < v := by linarith
  have hm16 : m ≤ n/16 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hn0)
    linarith only [hup,hsmall,pow_nonneg hn0.le 3]
  have hlow : n^2 ≤ 8*m*e := by
    nlinarith only [hlo,sq_nonneg (n/2-2*m),mul_nonneg hn0.le (show 0 ≤ n/2-2*m by linarith)]
  have h3 : n^3 ≤ 8*m*a := by
    linarith only [mul_le_mul_of_nonneg_left hlow hn0.le,mul_le_mul_of_nonneg_left hne hm]
  have hz' : z ≤ m := by
    apply le_of_mul_le_mul_right _ (show 0 < 8*(n^2*q*v) by positivity)
    calc
      _ = n^2*q*(8*z*v) := by ring
      _ ≤ n^2*q*q := by gcongr
      _ = n^3 := by rw [mul_assoc,← sq,hq2]; ring
      _ ≤ 8*m*a := h3
      _ ≤ 8*m*(n^2*q*v) := by gcongr
      _ = _ := by ring
  have hσ : n^3 * ((√e + √(e+n*m))/n)^2 ≤ 36*a := by
    have hb : (√e + √(e+n*m))^2 ≤ 4*e+2*n*m := by
      nlinarith only [sq_nonneg (√e-√(e+n*m)),Real.sq_sqrt he, Real.sq_sqrt (by positivity : 0 ≤ e+n*m)]
    have heq : n^3 * ((√e + √(e+n*m))/n)^2 = n*(√e+√(e+n*m))^2 := by field_simp; ring
    rw [heq]
    linarith only [mul_le_mul_of_nonneg_left hb hn0.le,hne,hup]
  have hm' : m ≤ 16*q*v := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hn0)
    linarith only [hup,ha]
  have hσ' : ((√e + √(e+n*m))/n)*√m ≤ 24*v := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt hm]
    apply le_of_mul_le_mul_left _ (pow_pos hn0 3)
    calc
      _ = n^3 * ((√e + √(e+n*m))/n)^2 * m := by ring
      _ ≤ 36*(n^2*q*v)*(16*q*v) := mul_le_mul (hσ.trans (by linarith only [ha])) hm' hm (by positivity)
      _ = 576*n^2*q^2*v^2 := by ring
      _ = _ := by rw [hq2]; ring
  have ht : m*(3*m/n) ≤ 768*v^2 := by
    rw [← mul_div_assoc,div_le_iff₀ hn0]
    calc
      _ ≤ 16*q*v*(3*(16*q*v)) := by gcongr
      _ = 768*v^2*q^2 := by ring
      _ = _ := by rw [hq2]
  refine ⟨hz',hσ'.trans ?_,ht.trans ?_⟩
  · nlinarith only [mul_le_mul_of_nonneg_right (show 24 ≤ v^2 by nlinarith) hv0.le]
  · linarith only [mul_le_mul_of_nonneg_right hv (sq_nonneg v),sq_nonneg v]

end PhaseRecovery.Cut
#print axioms PhaseRecovery.Cut.size_scale
#print axioms PhaseRecovery.Cut.scale_window
