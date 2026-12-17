import Pilot.PhaseRecovery.Sharp
import Mathlib.Analysis.SpecificLimits.Basic

open Filter Topology
namespace PhaseRecovery.Direct

noncomputable def ratio44 (s : ℕ) : ℝ :=
  (396*(s:ℝ)^3 - 756*(s:ℝ)^2 + 360*s) / (3*(s:ℝ))^3

noncomputable def ratio30 (s : ℕ) : ℝ :=
  (30*(s:ℝ)^6 - 108*(s:ℝ)^5 + 138*(s:ℝ)^4 - 72*(s:ℝ)^3 + 12*(s:ℝ)^2) / ((s:ℝ)*s)^3

theorem sharp_44 : Tendsto ratio44 atTop (𝓝 (44/3)) ∧
    ∀ s : ℕ, 3 ≤ s → ∃ U V : Finset ℤ, Unique U V ∧
      ¬ Congruent (plus U V) (minus U V) ∧ C (plus U V) = C (minus U V) ∧
      (plus U V).card = 3*s ∧ (M (plus U V):ℝ) / ((plus U V).card:ℝ)^3 = ratio44 s := by
  constructor
  · have hi : Tendsto (fun s : ℕ => (s:ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hh : Tendsto (fun s : ℕ => (44/3:ℝ) - 28*(s:ℝ)⁻¹ + (40/3)*((s:ℝ)⁻¹)^2)
        atTop (𝓝 (44/3 - 28*0 + (40/3)*(0:ℝ)^2)) :=
      (tendsto_const_nhds.sub (tendsto_const_nhds.mul hi)).add (tendsto_const_nhds.mul (hi.pow 2))
    norm_num at hh
    refine hh.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with s hs
    have hn : (s:ℝ) ≠ 0 := by positivity
    unfold ratio44
    field_simp
    ring
  · intro s hs
    obtain ⟨U,V,h,hne,hc,hn,he⟩ := attain_44 s hs
    refine ⟨U,V,h,hne,hc,hn,?_⟩
    rw [he,hn,Nat.cast_mul,Nat.cast_ofNat,ratio44]

theorem sharp_30 : Tendsto ratio30 atTop (𝓝 30) ∧
    ∀ s : ℕ, 3 ≤ s → ∃ U V : Finset ℤ, U.card = s ∧ V.card = s ∧ Unique U V ∧
      ¬ Congruent (plus U V) (minus U V) ∧ C (plus U V) = C (minus U V) ∧
      (plus U V).card = s*s ∧ (M (plus U V):ℝ) / ((plus U V).card:ℝ)^3 = ratio30 s := by
  constructor
  · have hi : Tendsto (fun s : ℕ => (s:ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hh : Tendsto (fun s : ℕ => (30:ℝ) - 108*(s:ℝ)⁻¹ + 138*((s:ℝ)⁻¹)^2 -
        72*((s:ℝ)⁻¹)^3 + 12*((s:ℝ)⁻¹)^4)
        atTop (𝓝 (30-108*0+138*(0:ℝ)^2-72*0^3+12*0^4)) :=
      (((tendsto_const_nhds.sub (tendsto_const_nhds.mul hi)).add (tendsto_const_nhds.mul (hi.pow 2))).sub
        (tendsto_const_nhds.mul (hi.pow 3))).add (tendsto_const_nhds.mul (hi.pow 4))
    norm_num at hh
    refine hh.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with s hs
    have hn : (s:ℝ) ≠ 0 := by positivity
    unfold ratio30
    field_simp
    ring
  · intro s hs
    obtain ⟨U,V,hu,hv,h,hne,hc,hn,he⟩ := attain_30 s hs
    refine ⟨U,V,hu,hv,h,hne,hc,hn,?_⟩
    rw [he,hn,Nat.cast_mul,ratio30]

end PhaseRecovery.Direct
#print axioms PhaseRecovery.Direct.sharp_44
#print axioms PhaseRecovery.Direct.sharp_30

