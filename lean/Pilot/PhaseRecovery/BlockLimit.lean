import Pilot.PhaseRecovery.PairFormula
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter Topology
namespace PhaseRecovery.Blocks

noncomputable def ratio (p k : ℕ) := (M (exampleSet false p k) : ℝ) / ((exampleSet false p k).card : ℝ)^3

theorem ratio_limit (p n a b c : ℕ) (hn : 0 < n) (hcard : 3*p+14=n)
    (h : ∀ k : ℕ, 1 ≤ k → M (exampleSet false p k) + b*k^2 = a*k^3 + c*k) :
    Tendsto (ratio p) atTop (𝓝 ((a:ℝ)/(n:ℝ)^3)) := by
  have hi : Tendsto (fun s : ℕ => (s:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hh : Tendsto (fun k : ℕ => ((a:ℝ) - b*(k:ℝ)⁻¹ + c*((k:ℝ)⁻¹)^2)/(n:ℝ)^3)
      atTop (𝓝 (((a:ℝ)-b*0+c*(0:ℝ)^2)/(n:ℝ)^3)) :=
    ((tendsto_const_nhds.sub (tendsto_const_nhds.mul hi)).add
      (tendsto_const_nhds.mul (hi.pow 2))).div_const _
  simp only [mul_zero,sub_zero,zero_pow (by decide : 2 ≠ 0),add_zero] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hke : (k:ℝ) ≠ 0 := by positivity
  have hn' : (n:ℝ) ≠ 0 := by positivity
  have hm : (M (exampleSet false p k):ℝ) + b*(k:ℝ)^2 = a*(k:ℝ)^3 + c*(k:ℝ) := by exact_mod_cast h k hk
  have hc : (exampleSet false p k).card = n*k := by
    rw [exampleSet,assemble_card,kind_sum p k (fun i => (low false i).card),← hcard]
    simp [card_low]
    ring
  unfold ratio
  rw [hc,Nat.cast_mul]
  rw [show (M (exampleSet false p k):ℝ) = a*(k:ℝ)^3+c*(k:ℝ)-b*(k:ℝ)^2 by linarith only [hm]]
  field_simp
  ring

theorem limit_50 : Tendsto (ratio 12) atTop (𝓝 (405369/31250)) := by
  have h := ratio_limit 12 50 1621476 252954 11208 (by decide) rfl M_50
  norm_num at h ⊢
  exact h

theorem limit_47 : Tendsto (ratio 11) atTop (𝓝 (1346544/103823)) := by
  have h := ratio_limit 11 47 1346544 226890 10848 (by decide) rfl M_47
  norm_num at h ⊢
  exact h

theorem cubic_obstruction (α c : ℝ) (hα : 3 < α) (hc : 0 < c) (N : ℕ) :
    ∃ X Y : Finset ℤ, N ≤ X.card ∧ C X = C Y ∧ ¬ Congruent X Y ∧ (M X:ℝ) < c*(X.card:ℝ)^α := by
  have hn : Tendsto (fun k : ℕ => (50:ℝ)*(k:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 50)
  have ht := (tendsto_rpow_atTop (sub_pos.mpr hα)).comp hn
  obtain ⟨k,hk,hN,hh,hr⟩ := ((eventually_ge_atTop 1).and ((eventually_ge_atTop N).and
    ((ht.eventually (eventually_gt_atTop (14/c))).and (limit_50.eventually
    (gt_mem_nhds (by norm_num : (405369/31250:ℝ)<14)))))).exists
  obtain ⟨he,hne,hs,_⟩ := examples 12 k (by decide) hk
  let X := exampleSet false 12 k
  have hsize : X.card = 50*k := hs false
  refine ⟨X,exampleSet true 12 k,by omega,he,hne,?_⟩
  have hpos : (0:ℝ) < X.card := by rw [hsize]; positivity
  have hu : 14/c < (X.card:ℝ)^(α-3) := by rw [hsize,Nat.cast_mul,Nat.cast_ofNat]; exact hh
  have hl : (M X:ℝ) / (X.card:ℝ)^3 < 14 := hr
  refine ((div_lt_iff₀ (by positivity : (0:ℝ) < (X.card:ℝ)^3)).mp hl).trans ?_
  have h1 := mul_lt_mul_of_pos_right ((div_lt_iff₀ hc).mp hu) (pow_pos hpos 3)
  refine h1.trans_eq ?_
  rw [mul_comm _ c,mul_assoc,← Real.rpow_natCast,← Real.rpow_add hpos]
  norm_num

end PhaseRecovery.Blocks
#print axioms PhaseRecovery.Blocks.limit_50
#print axioms PhaseRecovery.Blocks.limit_47
#print axioms PhaseRecovery.Blocks.cubic_obstruction


