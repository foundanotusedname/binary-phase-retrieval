import Pilot.PhaseRecovery.Block
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open MeasureTheory AddCircle Finset
noncomputable section
namespace PhaseRecovery.Littlewood
open Torus Clip

theorem initial_segment (W : Finset ℤ) (n : ℕ) (hn : n ≤ W.card) :
    ∃ B : Finset ℤ, B ⊆ W ∧ B.card = n ∧ ∀ k ∈ W, k ∉ B → ∀ b ∈ B, b < k := by
  induction n generalizing W with
  | zero => exact ⟨∅,empty_subset _,card_empty,by simp⟩
  | succ n ih =>
    have hw := card_pos.mp (show 0 < W.card by omega)
    let a := W.min' hw
    have ha : a ∈ W := min'_mem W hw
    have he : n ≤ (W.erase a).card := by rw [card_erase_of_mem ha]; omega
    obtain ⟨B,hb,hc,hs⟩ := ih (W.erase a) he
    have hna : a ∉ B := fun h => (mem_erase.mp (hb h)).1 rfl
    refine ⟨insert a B,insert_subset ha (hb.trans (erase_subset _ _)),by simp [hna,hc],?_⟩
    intro k hk hnk b hbb
    have hne : k ≠ a := fun h => hnk (mem_insert.mpr (Or.inl h))
    rcases mem_insert.mp hbb with rfl|hbb
    · exact lt_of_le_of_ne (min'_le _ _ hk) hne.symm
    exact hs k (mem_erase.mpr ⟨hne,hk⟩) (fun h => hnk (mem_insert_of_mem h)) b hbb

theorem damp (r x : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1) (hr : x ≤ r) :
    x ≤ 2 * (1 - Real.exp (-r)) := by
  have ht := Real.add_one_le_exp r
  rw [Real.exp_neg,← one_div]
  have h1 : 2 ≤ (2-x)*Real.exp r := by
    nlinarith [mul_le_mul_of_nonneg_left (show 1+x ≤ Real.exp r by linarith)
      (show 0 ≤ 2-x by linarith),mul_nonneg hx (sub_nonneg.mpr hx1)]
  have h2 := (div_le_iff₀ (Real.exp_pos r)).mpr h1
  rw [mul_sub,mul_one,← mul_div_assoc,mul_one]
  linarith

theorem sqrt_size {B : Finset ℤ} {k : ℕ} (h : B.card = 64^k) :
    Real.sqrt B.card = (8:ℝ)^k := by
  rw [h,Nat.cast_pow,show (↑(64:ℕ) : ℝ) = 8^2 by norm_num,← pow_mul,mul_comm,pow_mul,Real.sqrt_sq (by positivity)]

theorem avg_size {B : Finset ℤ} {k : ℕ} (h : B.card = 64^k) :
    l2 (avg B) * (8:ℝ)^k = 1 := by
  have hp : (0:ℝ) < B.card := by rw [h]; positivity
  rw [avg_l2,← sqrt_size h,div_mul_eq_mul_div,← sq,Real.sq_sqrt hp.le,div_self hp.ne']

theorem test (W : Finset ℤ) (n k : ℕ) (hw : ∀ j : ℕ, k ≤ j → j < k+n → 64^j ≤ W.card) :
    ∃ D F : T → ℂ, Lower D ∧ Continuous F ∧ (∀ t, 0 ≤ (D t).re) ∧
      l2 D * (8:ℝ)^k ≤ 3 ∧ (∀ t, ‖F t‖ ≤ 2*(1-Real.exp (-(D t).re))) ∧
      (n:ℝ)/2 ≤ (pair F W).re := by
  induction n generalizing k with
  | zero =>
    refine ⟨_,_,Lower.const 0,continuous_const (y := (0:ℂ)),fun _ => le_rfl,?_ ,?_,?_⟩ <;>
      simp [l2,pair]
  | succ n ih =>
    obtain ⟨D,F,hd,hf,hr,hs,hb,hpair⟩ := ih (k+1) (fun j hj hj' => hw j (by omega) (by omega))
    rw [pow_succ,← mul_assoc] at hs
    obtain ⟨B,hbw,hsize,hord⟩ := initial_segment W (64^k) (hw k le_rfl (by omega))
    have hpos : B.Nonempty := card_pos.mp (by rw [hsize]; positivity)
    have hgain := block_gain hpos hbw hbw hord hd hr (by rw [sqrt_size hsize]; linarith)
    have hav := avg_size hsize
    have hapos : 0 < l2 (avg B) := pos_of_mul_pos_left (by rw [hav]; norm_num : 0 < l2 (avg B)*(8:ℝ)^k) (by positivity)
    obtain ⟨H,hh,hmajor,hsmall⟩ := majorant (avg_cont B) hapos
    have hc : Continuous (fun t => avg B t * Complex.exp (-D t)) := (avg_cont _).mul hd.cont.neg.cexp
    refine ⟨_,_,hh.add hd,hf.add hc,?_,?_,?_,?_⟩
    · intro t
      exact add_nonneg ((norm_nonneg _).trans (hmajor t)) (hr t)
    · refine (mul_le_mul_of_nonneg_right (l2_triangle hh.cont hd.cont) (by positivity : 0 ≤ (8:ℝ)^k)).trans ?_
      rw [add_mul]
      linarith [mul_le_mul_of_nonneg_right hsmall (by positivity : 0 ≤ (8:ℝ)^k)]
    · intro t
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul,Complex.norm_exp,Complex.neg_re,Complex.add_re,neg_add,Real.exp_add]
      have he := damp _ _ (norm_nonneg _) (avg_le B t) (hmajor t)
      nlinarith only [hb t,mul_le_mul_of_nonneg_right he (Real.exp_pos (-(D t).re)).le]
    · rw [pair_add hf hc,Complex.add_re,Nat.cast_succ]
      linarith only [hpair,hgain]

theorem nested_bound (W : Finset ℤ) :
    Real.log ((W.card:ℝ)+1) / (4*Real.log 64) ≤ l1 (chars W) := by
  have hp : ∃ j : ℕ, W.card < 64^j := pow_unbounded_of_one_lt W.card (by norm_num : (1:ℕ)<64)
  let n := Nat.find hp
  have hn : W.card+1 ≤ 64^n := Nat.find_spec hp
  obtain ⟨D,F,_,hf,_,_,hb,hq⟩ := test W n 0 (fun j _ hj =>
    le_of_not_gt (Nat.find_min hp (show j < n by omega)))
  have hnorm (t : T) : ‖F t‖ ≤ 2 := (hb t).trans (by linarith [Real.exp_pos (-(D t).re)])
  have hl := hq.trans (pair_test hf hnorm W)
  have hc : (W.card : ℝ)+1 ≤ (64:ℝ)^n := by exact_mod_cast hn
  have he := Real.log_le_log (by positivity) hc
  rw [Real.log_pow] at he
  have h64 : 0 < Real.log 64 := Real.log_pos (by norm_num)
  apply (div_le_iff₀ (by positivity : (0:ℝ)<4*Real.log 64)).mpr
  linarith only [he,mul_le_mul_of_nonneg_right hl h64.le]

theorem littlewood (W : Finset ℤ) :
    Real.log ((W.card:ℝ)+1) / (8*Real.log 64) ≤ l1 (chars W) := by
  have h64 : 0 < Real.log 64 := Real.log_pos (by norm_num)
  refine le_trans ?_ (nested_bound W)
  exact div_le_div_of_nonneg_left (Real.log_nonneg (by simp)) (by positivity) (by linarith)

end PhaseRecovery.Littlewood
#print axioms PhaseRecovery.Littlewood.nested_bound
#print axioms PhaseRecovery.Littlewood.littlewood
