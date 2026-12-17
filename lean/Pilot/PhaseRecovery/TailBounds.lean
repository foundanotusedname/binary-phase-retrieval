import Pilot.PhaseRecovery.Endpoints
import Mathlib.Topology.Algebra.InfiniteSum.Real

open Finset
noncomputable section
namespace PhaseRecovery.Level
open Clip

def tailEnergy (X Z : Finset ℤ) (f : ℤ → ℤ) (s : ℝ) := ∑ j ∈ side X Z f, (valR X Z s j)^2

def tailSupp (X Z : Finset ℤ) (f : ℤ → ℤ) (s : ℝ) := (side X Z f).filter fun j => valR X Z s j ≠ 0

def needEnergy (X Z : Finset ℤ) : ℝ := (W X Z).card / (512*normU X Z^2*scale X Z^2)

def needCard (X Z : Finset ℤ) (s : ℝ) : ℝ :=
  (X.card:ℝ)^2 / (4608*normU X Z^2*scale X Z^2*(W X Z).card*s^2)

theorem val_out (X Z : Finset ℤ) {s : ℝ} (hs : 1 ≤ s) {j : ℤ} (hj : j ∉ J X Z) :
    valR X Z s j = 0 := by
  have he (a : ℤ) (ha : a ∈ X ∪ Z) : hR X s (j-a)+gR X Z s (j+a) = 0 := by
    have h1 : j-a ∉ K X Z := fun h => hj (mem_union_right _ (mem_union_left _
      (mem_image.mpr ⟨(j-a,a),mem_product.mpr ⟨h,ha⟩,sub_add_cancel _ _⟩)))
    have h2 : j+a ∉ K X Z := fun h => hj (mem_union_right _ (mem_union_right _
      (mem_image.mpr ⟨(j+a,a),mem_product.mpr ⟨h,ha⟩,add_sub_cancel_right _ _⟩)))
    rw [out_hR X Z hs h1,out_gR X Z hs h2,zero_add]
  rw [valR,act,sum_eq_zero (fun a ha => he a (mem_union_left _ ha)),
    sum_eq_zero (fun a ha => he a (mem_union_right _ ha))]; simp

theorem tail_mem (X Z : Finset ℤ) (f : ℤ → ℤ) {s : ℝ} (hs : 1 ≤ s) (j : ℤ) :
    j ∈ tailSupp X Z f s ↔ 0 < f j ∧ valR X Z s j ≠ 0 := by
  simp only [tailSupp,side,mem_filter]
  exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨Classical.byContradiction fun hj => h.2 (val_out X Z hs hj),h.1⟩,h.2⟩⟩

theorem cost_pos {X Z : Finset ℤ} (hw : (W X Z).Nonempty) : 0 < coeffCost X Z := by
  have hm := m_pos hw
  have ha := normU_pos hw
  have hk := scale_pos X Z
  unfold coeffCost; positivity

theorem cost_need {X Z : Finset ℤ} (hw : (W X Z).Nonempty) :
    needEnergy X Z*coeffCost X Z = 1/4 := by
  have hm := m_pos hw
  have ha := normU_pos hw
  have hk := scale_pos X Z
  unfold needEnergy coeffCost
  field_simp; ring

theorem side_cost {X Z : Finset ℤ} {d : ℤ → ℝ}
    (hc : ∀ S : Finset ℤ, (∀ k ∈ S, 0 < k) → ∑ k ∈ S, d k^2 ≤ coeffCost X Z)
    (f : ℤ → ℤ) (hi : Function.Injective f) :
    ∑ k ∈ side X Z f, d (f k)^2 ≤ coeffCost X Z := by
  have h := hc ((side X Z f).image f) (by
    intro k hk
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hk
    exact (mem_filter.mp hj).2)
  rwa [sum_image hi.injOn] at h

theorem pairing_sq {X Z : Finset ℤ} {a : ℤ} (ha : a ∈ W X Z) (f : ℤ → ℤ)
    (d y : ℤ → ℝ) (hd : ∑ k ∈ side X Z f, d (f k)^2 ≤ coeffCost X Z) :
    (-u X Z a * ∑ k ∈ side X Z f, y k*d (f k))^2 ≤
      (∑ k ∈ side X Z f, (y k)^2)*coeffCost X Z := by
  rw [mul_pow,neg_sq,← sq_abs (u X Z a),Expansion.abs_u (X := X) (Z := Z) ha,one_pow,one_mul]
  exact (sum_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_mul_of_nonneg_left hd
    (sum_nonneg fun _ _ => sq_nonneg _))

theorem energy_side {X Z : Finset ℤ} {a : ℤ} (ha : a ∈ W X Z) {f : ℤ → ℤ}
    (hi : Function.Injective f) {v : ℤ → ℝ} {s : ℝ}
    (hc : ∀ S : Finset ℤ, (∀ k ∈ S, 0 < k) → ∑ k ∈ S, v k^2 ≤ coeffCost X Z)
    (hp : 1/2 ≤ tailPair X Z a f v s) : needEnergy X Z ≤ tailEnergy X Z f s := by
  have hw : (W X Z).Nonempty := ⟨a,ha⟩
  apply le_of_mul_le_mul_right _ (cost_pos hw)
  rw [cost_need hw]
  refine le_trans ?_ (pairing_sq ha f v (valR X Z s) (side_cost hc _ hi))
  exact le_trans (by norm_num : (1:ℝ)/4 ≤ (1/2)^2) (pow_le_pow_left₀ (by norm_num) hp 2)

theorem tail_abs {X Z : Finset ℤ} (hc : C X = C Z) (hn : X.Nonempty) {s : ℝ} (hs : 1 ≤ s)
    {j : ℤ} (hj : j ∉ W X Z) : |valR X Z s j| ≤ 3*s*(W X Z).card/X.card := by
  have h := pointwise_real hc hn hs j
  rwa [Expansion.outside_u (X := X) (Z := Z) hj,sub_zero] at h

theorem card_side {X Z : Finset ℤ} (hc : C X = C Z) (hn : X.Nonempty) (hw : (W X Z).Nonempty)
    {f : ℤ → ℤ} (ho : ∀ j ∈ W X Z, f j ≤ 0) {s : ℝ} (hs : 1 ≤ s)
    (he : needEnergy X Z ≤ tailEnergy X Z f s) : needCard X Z s ≤ (tailSupp X Z f s).card := by
  have hm := m_pos hw
  have ha := normU_pos hw
  have hk := scale_pos X Z
  have hp : (0:ℝ) < X.card := by exact_mod_cast card_pos.mpr hn
  have hs0 : 0 < s := by linarith
  have h : tailEnergy X Z f s ≤ (tailSupp X Z f s).card * (3*s*(W X Z).card/X.card)^2 := by
    have hsub : tailSupp X Z f s ⊆ side X Z f := filter_subset _ _
    rw [tailEnergy,← sum_subset hsub (by
      intro j hj hj'
      have hz : valR X Z s j = 0 := by by_contra h; exact hj' (mem_filter.mpr ⟨hj,h⟩)
      rw [hz]; norm_num)]
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun j hj => sq_le_sq.mpr ?_
    have hj' : 0 < f j := ((tail_mem _ _ _ hs j).mp hj).1
    exact (tail_abs hc hn hs (fun hw => (not_le.mpr hj') (ho j hw))).trans (le_abs_self _)
  apply le_of_mul_le_mul_right _ (show 0 < (3*s*(W X Z).card/X.card)^2 by positivity)
  refine le_trans ?_ (he.trans h)
  apply le_of_eq
  unfold needCard needEnergy
  field_simp; ring

theorem theorem_A3 {X Z : Finset ℤ} (hc : C X = C Z) (hn : X.Nonempty) (hw : (W X Z).Nonempty)
    (hl : 256*(normU X Z)^2*(scale X Z)^2 ≤ (W X Z).card) :
    ∃ d : ℤ → ℝ, Summable (fun j : {k : ℤ // 0 < k} => d j.val ^ 2) ∧
      (∑' j : {k : ℤ // 0 < k}, d j.val ^ 2) ≤ coeffCost X Z ∧
      ∀ s : ℝ, admissible X Z s →
        let a := (W X Z).min' hw
        let b := (W X Z).max' hw
        1/2 ≤ tailPair X Z a (fun k => a-k) d s ∧ 1/2 ≤ tailPair X Z b (fun k => k-b) d s ∧
        ∀ f ∈ ({(fun k => a-k),(fun k => k-b)} : Set (ℤ → ℤ)),
          needEnergy X Z ≤ tailEnergy X Z f s ∧ needCard X Z s ≤ (tailSupp X Z f s).card := by
  obtain ⟨d,hd,hp⟩ := common_pair hc hn hw hl
  have hs (S : Finset {k : ℤ // 0 < k}) : ∑ j ∈ S, d j.val ^ 2 ≤ coeffCost X Z := by
    have h := hd (S.image Subtype.val) (by
      intro k hk; obtain ⟨j,_,rfl⟩ := mem_image.mp hk; exact j.property)
    rwa [sum_image Subtype.val_injective.injOn] at h
  have hsum := summable_of_sum_le (fun j => sq_nonneg _) hs
  refine ⟨d,hsum,hsum.tsum_le_of_sum_le hs,?_⟩
  intro s hv a b
  have ha : a ∈ W X Z := min'_mem _ _
  have hb : b ∈ W X Z := max'_mem _ _
  have h1 := (hp s hv a ha).1
  have h2 := (hp s hv b hb).2
  refine ⟨h1,h2,?_⟩
  intro f hf
  rcases hf with h|h
  · subst f
    have he := energy_side ha (fun _ _ h => sub_right_injective h) hd h1
    exact ⟨he,card_side hc hn hw (fun j hj => sub_nonpos.mpr (min'_le _ _ hj)) hv.1 he⟩
  · change f = (fun k => k-b) at h
    subst f
    have he := energy_side hb (fun _ _ h => sub_left_injective h) hd h2
    exact ⟨he,card_side hc hn hw (fun j hj => sub_nonpos.mpr (le_max' _ _ hj)) hv.1 he⟩

end PhaseRecovery.Level
#print axioms PhaseRecovery.Level.val_out
#print axioms PhaseRecovery.Level.theorem_A3

