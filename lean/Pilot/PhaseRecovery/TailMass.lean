import Pilot.PhaseRecovery.TailBounds
import Pilot.PhaseRecovery.WindowCount

open Finset
noncomputable section
namespace PhaseRecovery.Level
open Clip

theorem full_sum (S J : Finset ℤ) (f : ℤ → ℝ) (hf : ∀ i, 0 ≤ f i) (hz : ∀ i ∉ J, f i = 0)
    (a : ℤ) : ∑ k ∈ S, f (k-a) ≤ ∑ i ∈ J, f i := by
  let B := S.image (fun i => i-a)
  have he : ∑ k ∈ S, f (k-a) = ∑ k ∈ B ∩ J, f k := by
    rw [sum_subset (show B ∩ J ⊆ B from inter_subset_left) (by
      intro k hk h
      exact hz k (fun hJ => h (mem_inter.mpr ⟨hk,hJ⟩)))]
    exact (sum_image (show Function.Injective (fun i => i-a) from fun _ _ h => sub_left_injective h).injOn).symm
  rw [he]
  exact sum_le_sum_of_subset_of_nonneg inter_subset_right (fun i _ _ => hf i)

theorem abs_mass (X Z : Finset ℤ) {s : ℝ} (hs : 1 ≤ s) (S : Finset ℤ) :
    ∑ k ∈ S, |valR X Z s k| ≤ (W X Z).card * mass X Z s / X.card := by
  have h (k : ℤ) : |act X Z (fun a => hR X s (k-a)+gR X Z s (k+a))| ≤
      ∑ a ∈ W X Z, (hR X s (k-a)+gR X Z s (k+a)) := by
    rw [Expansion.act_W]
    refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun a ha => ?_)
    rw [abs_mul,Expansion.abs_u ha,mul_one,abs_of_nonneg (add_nonneg (h_nonneg _ _ _) (g_nonneg _ _ _ _))]
  have h1 (a : ℤ) : ∑ k ∈ S, (hR X s (k-a)+gR X Z s (k+a)) ≤ mass X Z s := by
    have g := full_sum S (K X Z) (gR X Z s) (g_nonneg _ _ _) (fun _ h => out_gR _ _ hs h) (-a)
    simp only [sub_neg_eq_add] at g
    rw [mass,sum_add_distrib,sum_add_distrib]
    exact add_le_add (full_sum _ _ _ (h_nonneg _ _) (fun _ h => out_hR _ _ hs h) _) g
  simp only [valR,abs_div,abs_neg,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) X.card),← sum_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine (sum_le_sum (s := S) (fun k _ => h k)).trans ?_
  rw [sum_comm]
  simpa using sum_le_sum (s := W X Z) (fun a _ => h1 a)

def weight (X Z : Finset ℤ) : ℝ := 3*((W X Z).card:ℝ)^2/(X.card:ℝ)^2

theorem weight_nonneg (X Z : Finset ℤ) : 0 ≤ weight X Z := by unfold weight; positivity

theorem weight_pos {X Z : Finset ℤ} (hn : X.Nonempty) (hw : (W X Z).Nonempty) : 0 < weight X Z := by
  have h := m_pos hw
  have hx : (0:ℝ) < X.card := by exact_mod_cast card_pos.mpr hn
  unfold weight; positivity

theorem tail_cross {X Z : Finset ℤ} (hc : C X = C Z) (hn : X.Nonempty) {s t : ℝ} (hs : 1 ≤ s)
    (ht : 1 ≤ t) {f : ℤ → ℤ} (ho : ∀ j ∈ W X Z, f j ≤ 0) :
    ∑ j ∈ side X Z f, valR X Z s j*valR X Z t j ≤ weight X Z * s * mass X Z t := by
  have hs0 : 0 ≤ s := by linarith
  have h (j : ℤ) (hj : j ∈ side X Z f) : valR X Z s j*valR X Z t j ≤
      (3*s*(W X Z).card/X.card)*|valR X Z t j| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (tail_abs hc hn hs (fun h => (not_le.mpr (mem_filter.mp hj).2)
      (ho j h))) (abs_nonneg _)
  refine (sum_le_sum h).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (abs_mass X Z ht _) (by positivity)).trans_eq ?_
  unfold weight; ring

theorem target_pos {X Z : Finset ℤ} (hn : X.Nonempty) (hw : (W X Z).Nonempty) : 0 < target X Z := by
  have hm := m_pos hw
  have ha := normU_pos hw
  have hk := scale_pos X Z
  have hp : (0:ℝ) < X.card := by exact_mod_cast card_pos.mpr hn
  unfold target; positivity

theorem target_eq {X Z : Finset ℤ} (hn : X.Nonempty) (hw : (W X Z).Nonempty) :
    weight X Z * (2*target X Z) = needEnergy X Z := by
  have hm := m_pos hw
  have ha := normU_pos hw
  have hk := scale_pos X Z
  have hp : (0:ℝ) < X.card := by exact_mod_cast card_pos.mpr hn
  unfold weight target needEnergy
  field_simp; ring

theorem mass_lower {X Z : Finset ℤ} (hc : C X = C Z) (hn : X.Nonempty) (hw : (W X Z).Nonempty)
    (hl : 256*(normU X Z)^2*(scale X Z)^2 ≤ (W X Z).card) {s : ℝ} (hs : admissible X Z s) :
    2*target X Z ≤ s*mass X Z s := by
  let a := (W X Z).min' hw
  obtain ⟨d,hd,hp⟩ := common_pair hc hn hw hl
  have ha : a ∈ W X Z := min'_mem _ _
  have he := energy_side ha (fun _ _ h => sub_right_injective h) hd (hp s hs _ ha).1
  have hh := tail_cross hc hn hs.1 hs.1 (f := fun j => a-j) (fun j hj => sub_nonpos.mpr (min'_le _ _ hj))
  apply le_of_mul_le_mul_left _ (weight_pos hn hw)
  rw [target_eq hn hw,← mul_assoc]
  refine he.trans ?_
  simpa only [tailEnergy,sq] using hh

theorem theorem_A4_window {X Z : Finset ℤ} (hc : C X = C Z) (hn : X.Nonempty) (hw : (W X Z).Nonempty)
    (hl : 256*(normU X Z)^2*(scale X Z)^2 ≤ (W X Z).card) {s : ℝ} (hs : admissible X Z s)
    {q : ℝ} (hq : max 2 (2*budget X Z/target X Z) ≤ q) :
    target X Z ≤ s*mass X Z s ∧ target X Z/(4*q*s^2) ≤
      ((diffWindow X Z s q).card:ℝ)+(sumWindow X Z s q).card := by
  have h := mass_lower hc hn hw hl hs
  have ht := target_pos hn hw
  obtain ⟨hq1,hq2⟩ := max_le_iff.mp hq
  have hq0 : 0 < q := by linarith
  have hs0 : 0 < s := by linarith [hs.1]
  refine ⟨by linarith only [ht,h],?_⟩
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hq0
  have h1 := (div_le_iff₀ ht).mp hq2
  have h2 := mul_le_mul_of_nonneg_left h hq0.le
  linarith only [h1,h2,window_bound hc hs.1 hq1,mul_pos hq0 ht]

end PhaseRecovery.Level
#print axioms PhaseRecovery.Level.abs_mass
#print axioms PhaseRecovery.Level.tail_cross
#print axioms PhaseRecovery.Level.mass_lower
#print axioms PhaseRecovery.Level.theorem_A4_window
