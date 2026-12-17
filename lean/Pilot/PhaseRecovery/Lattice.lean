import Pilot.PhaseRecovery.Window
import Pilot.PhaseRecovery.EncodingTransfer

noncomputable section
namespace PhaseRecovery.Lattice
open Real

theorem numerical {n m e a : ℝ} (hn : 3 ≤ n) (hm : 0 ≤ m) (he : 0 ≤ e) (ha : 0 ≤ a)
    (hne : n*e ≤ a) (hs : 100000000*a^2 ≤ n^5*log n)
    (hup : n^2*m ≤ 16*a) (hm16 : m ≤ n/16) :
    let σ := (√e + √(e+n*m))/n
    let η := 3*m/n
    m*σ^2 + η*(√m + m*σ) ≤ log n / 200 := by
  intro σ η
  have hn0 : 0 < n := by linarith
  have hl := (log_aux hn).1
  have hσ : n^3 * σ^2 ≤ 36*a := by
    have hb : (√e + √(e+n*m))^2 ≤ 4*e+2*n*m := by
      nlinarith only [sq_nonneg (√e-√(e+n*m)),Real.sq_sqrt he, Real.sq_sqrt (by positivity : 0 ≤ e+n*m)]
    have heq : n^3 * σ^2 = n*(√e+√(e+n*m))^2 := by
      unfold σ
      field_simp
      ring
    rw [heq]
    linarith only [mul_le_mul_of_nonneg_left hb hn0.le,hne,hup]
  have hA : 100000 * (m*σ^2) ≤ log n := by
    apply le_of_mul_le_mul_left _ (pow_pos hn0 5)
    have h := mul_le_mul hup hσ (by positivity) (by positivity)
    linarith only [h,hs,sq_nonneg a]
  have hr : 500000 * (η*√m)^2 ≤ log n := by
    apply le_of_mul_le_mul_left _ (pow_pos hn0 5)
    have heq : n^5 * (500000 * (η*√m)^2) = 4500000*n^3*m^3 := by
      unfold η
      rw [mul_pow (3*m/n),Real.sq_sqrt hm]
      field_simp
      ring
    rw [heq]
    have hh := mul_le_mul_of_nonneg_left hm16 (show 0 ≤ n^3*m^2 by positivity)
    have hx := pow_le_pow_left₀ (show 0 ≤ n^2*m by positivity) hup 2
    linarith only [hh,hx,hs,sq_nonneg a]
  have hr1 : η * √m ≤ log n / 400 := by
    have hp : 0 ≤ η := by unfold η; positivity
    apply (sq_le_sq₀ (by positivity : 0 ≤ η*√m) (by linarith : 0 ≤ log n / 400)).mp
    nlinarith only [hr,mul_le_mul_of_nonneg_left hl (show 0 ≤ log n by linarith),hl]
  have hcross : 2*(η*m*σ) ≤ (η*√m)^2 + m*σ^2 := by
    have hh := sq_nonneg (η*√m - √m*σ)
    rw [sub_sq,mul_pow (√m),show 2*(η*√m)*(√m*σ) = 2*η*(√m)^2*σ by ring,
      Real.sq_sqrt hm] at hh
    linarith only [hh]
  linarith only [hcross,hr1,hr,hA,hl]

theorem log_contradiction {n m : ℝ} (hn : 3 ≤ n) (hm : 0 ≤ m) (hw : n ≤ m^4)
    (hc : log (m+1) / (4*log 64) ≤ log n / 200) : False := by
  have hl := (log_aux hn).1
  have h64 : 0 < log 64 := log_pos (by norm_num)
  have hu : log 64 ≤ 6 := by
    rw [show (64:ℝ) = 2^6 by norm_num,Real.log_pow]
    norm_num
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  have hx := Real.log_le_log (show 0 < n by linarith)
    (hw.trans (pow_le_pow_left₀ hm (show m ≤ m+1 by linarith) 4))
  rw [Real.log_pow] at hx
  norm_num at hx
  have hy := (div_le_iff₀ (show 0 < 4*log 64 by positivity)).mp hc
  linarith only [hx,hy,hl,mul_le_mul_of_nonneg_left hu (show 0 ≤ log n by linarith)]

open Clip Torus

theorem line (X Z : Finset ℤ) (hc : C X = C Z)
    (hle : (M X : ℝ) ≤ (1/10000:ℝ)*(X.card:ℝ)^(5/2:ℝ)*√(log X.card)) : Congruent X Z := by
  by_cases hn : X.card ≤ 2
  · exact small_congruent X Z hc hn
  have hn3 : 3 ≤ X.card := by omega
  have hn' : (3:ℝ) ≤ X.card := by exact_mod_cast hn3
  have hs : 100000000*(M X : ℝ)^2 ≤ (X.card:ℝ)^5*log X.card := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg _) hle 2
    rw [mul_pow,mul_pow,five_halves_sq,Real.sq_sqrt (by linarith [(log_aux hn').1])] at h
    linarith only [h]
  have hne : (X.card:ℝ)*E X ≤ M X := by exact_mod_cast nE_le_M X
  obtain ⟨Y,hy,_,hal⟩ := three_anchor_alignment X Z hc
  have hxy := hc.trans (rep_C hy).symm
  have hm : ((W X Y).card:ℝ) = 2*((X \ Y).card:ℝ) := by rw [W_card X Y hxy]; push_cast; rfl
  have hup : (X.card:ℝ)^2*(W X Y).card ≤ 16*M X := by
    rw [hm]
    apply align_real hn' (by positivity) (by positivity) (by positivity) hne (small_cube hn' (by positivity) hs)
    have hh : (X \ Y).card * (X.card*(X.card-1)*(X.card-2)) ≤
        (X.card-2)*(2*M X+E X) + (X \ Y).card * M X := by
      rwa [Nat.mul_sub,Nat.sub_le_iff_le_add] at hal
    have ha := (Nat.cast_le (α := ℝ)).mpr hh
    push_cast [Nat.cast_sub (show 1 ≤ X.card by omega),Nat.cast_sub (show 2 ≤ X.card by omega)] at ha
    linarith only [ha]
  by_contra hnc
  have hneq : X ≠ Y := fun e => hnc (e.symm ▸ hy : Congruent X Z)
  have hm16 : ((W X Y).card:ℝ) ≤ X.card/16 := by
    apply le_of_mul_le_mul_left _ (show 0 < (X.card:ℝ)^2 from sq_pos_of_pos (by linarith))
    linarith only [hup,small_cube hn' (by positivity) hs,Nat.cast_nonneg (α := ℝ) (M X)]
  have hd : ((X.card:ℝ)-2*(W X Y).card)^2 ≤ 2*(W X Y).card*(E X:ℝ) := by
    have ht : 4*(X \ Y).card ≤ X.card := by
      have hh : (4:ℝ)*(X \ Y).card ≤ X.card := by linarith
      exact_mod_cast hh
    have h := (Nat.cast_le (α := ℝ)).mpr (local_distance X Y hxy hneq)
    rw [Nat.cast_pow,Nat.cast_sub ht] at h
    push_cast at h
    rw [hm]
    linarith only [h]
  have hw := (window_real hn' (by positivity) (by positivity) (by positivity) hne hs hup hd).2
  apply log_contradiction hn' (by positivity) hw
  exact (Littlewood.nested_bound _).trans ((clip_16A X Y hxy (Finset.card_pos.mp (by omega))).trans
    (numerical hn' (by positivity) (by positivity) (by positivity) hne hs hup hm16))

end PhaseRecovery.Lattice
namespace PhaseRecovery

theorem theorem_16A {d : ℕ} (hd : 0 < d) (X Z : Finset (Fin d → ℤ))
    (hc : C X = C Z) (hne : ¬ Congruent X Z) :
    (1/10000:ℝ) * (X.card:ℝ)^(5/2:ℝ) * Real.sqrt (Real.log X.card) < M X := by
  apply lt_of_not_ge
  intro hm
  apply hne
  exact (Encoding.dimension_iff hd (fun n _ a => (a:ℝ) ≤ (1/10000:ℝ)*(n:ℝ)^(5/2:ℝ)*Real.sqrt (Real.log n))).mpr
    (fun A B h he => Lattice.line A B he h) X Z hm hc

end PhaseRecovery
#print axioms PhaseRecovery.theorem_16A
