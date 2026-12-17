import Pilot.PhaseRecovery.RealLevel

open Finset
noncomputable section
namespace PhaseRecovery.Level
open Clip

def bill (X Z : Finset ℤ) (j : ℤ) : ℝ :=
  2*(C X j:ℝ)*hR X 1 j + (R X Z j:ℝ)*gR X Z 1 j

def diffWindow (X Z : Finset ℤ) (s q : ℝ) := (K X Z).filter fun j =>
  j ≠ 0 ∧ s < (C X j:ℝ) ∧ (C X j:ℝ) ≤ q*s

def sumWindow (X Z : Finset ℤ) (s q : ℝ) := (K X Z).filter fun j =>
  2*s < (R X Z j:ℝ) ∧ (R X Z j:ℝ) ≤ 2*q*s

theorem diff_zero {X : Finset ℤ} {j : ℤ} (hj : j ∉ supp X) : C X j = 0 := by
  by_contra hn
  obtain ⟨a,ha⟩ := card_pos.mp (Nat.pos_of_ne_zero hn)
  obtain ⟨ha,hb⟩ := mem_filter.mp ha
  exact hj (mem_image.mpr ⟨(a,a+j),mem_product.mpr ⟨ha,hb⟩,by simp⟩)

theorem sum_zero {X Z : Finset ℤ} {j : ℤ} (hj : j ∉ Expansion.sums X Z) : R X Z j = 0 := by
  by_contra hn
  obtain ⟨a,ha⟩ := card_pos.mp (Nat.pos_of_ne_zero hn)
  exact hj (mem_image.mpr ⟨(a,j-a),mem_product.mpr (mem_filter.mp ha),by simp⟩)

theorem mem_diffWindow (X Z : Finset ℤ) {s : ℝ} (hs : 1 ≤ s) (q : ℝ) (j : ℤ) :
    j ∈ diffWindow X Z s q ↔ j ≠ 0 ∧ s < (C X j:ℝ) ∧ (C X j:ℝ) ≤ q*s := by
  rw [diffWindow,mem_filter]
  refine and_iff_right_of_imp fun h => mem_union_left _ ?_
  by_contra he
  have hh := h.2.1
  rw [diff_zero he,Nat.cast_zero] at hh
  linarith

theorem mem_sumWindow (X Z : Finset ℤ) {s : ℝ} (hs : 1 ≤ s) (q : ℝ) (j : ℤ) :
    j ∈ sumWindow X Z s q ↔ 2*s < (R X Z j:ℝ) ∧ (R X Z j:ℝ) ≤ 2*q*s := by
  rw [sumWindow,mem_filter]
  refine and_iff_right_of_imp fun h => mem_union_right _ ?_
  by_contra he
  have hh := h.1
  rw [sum_zero (X := X) (Z := Z) he,Nat.cast_zero] at hh
  linarith

theorem total_bill {X Z : Finset ℤ} (hc : C X = C Z) : ∑ j ∈ K X Z, bill X Z j ≤ budget X Z := by
  have hd : (∑ j ∈ K X Z, C X j * h X 1 j) = E X := by
    rw [E_table]
    exact (sum_subset (show supp X ⊆ K X Z from subset_union_left) (fun j _ hj => by
      rw [diff_zero hj,zero_mul])).symm
  have hg : (∑ j ∈ K X Z, R X Z j * g X Z 1 j) ≤ E X + X.card * (W X Z).card := by
    have h1 := mixed_sum_cost X Z hc
    rw [Expansion.by_sum X Z (fun j => R X Z j - 2),card_sdiff_comm (same_size hc).symm,← two_mul,
      ← W_card X Z hc] at h1
    rw [← sum_subset (show Expansion.sums X Z ⊆ K X Z from subset_union_right)
      (fun j _ hj => by rw [sum_zero (X := X) (Z := Z) hj,zero_mul])]
    simpa only [g,mul_one] using h1
  have hu : ∑ j ∈ K X Z, bill X Z j ≤
      ∑ j ∈ K X Z, (2*((C X j:ℝ)*h X 1 j) + (R X Z j:ℝ)*g X Z 1 j) := by
    refine sum_le_sum fun j _ => ?_
    rw [bill,← mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left (h_upper X le_rfl j) (by positivity))
      (mul_le_mul_of_nonneg_left (g_upper X Z le_rfl j) (by positivity))
  rw [sum_add_distrib,← mul_sum] at hu
  have hh : (∑ j ∈ K X Z, (C X j:ℝ)*h X 1 j) = E X := by exact_mod_cast hd
  have hr : (∑ j ∈ K X Z, (R X Z j:ℝ)*g X Z 1 j) ≤ (E X:ℝ) + X.card*(W X Z).card := by
    exact_mod_cast hg
  unfold budget
  linarith only [hu,hh,hr]

theorem scalar_window {r s b q : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hb : b ≤ s) (hq : 2 ≤ q) :
    q*s*max (r-s) 0 ≤ (if s < r ∧ r ≤ q*s then q^2*s^2 else 0) + 2*r*max (r-b) 0 := by
  have ht : 0 ≤ 2*r*max (r-b) 0 := mul_nonneg (by positivity) (le_max_right _ _)
  have hq0 : 0 ≤ q := by linarith
  by_cases h : s < r
  · rw [max_eq_left (sub_nonneg.mpr h.le),max_eq_left (by linarith : 0 ≤ r-b)]
    by_cases hh : r ≤ q*s
    · rw [if_pos ⟨h,hh⟩]
      have h1 := mul_le_mul_of_nonneg_left (show r-s ≤ q*s by linarith) (show 0 ≤ q*s by positivity)
      nlinarith only [h1,mul_nonneg hr (by linarith : 0 ≤ r-b)]
    · rw [if_neg (fun h => hh h.2)]
      have h1 := mul_le_mul (show q*s ≤ 2*r by linarith) (show r-s ≤ r-b by linarith)
        (sub_nonneg.mpr h.le) (by positivity)
      simpa only [zero_add] using h1
  · rw [max_eq_right (by linarith),if_neg (fun hh => h hh.1),mul_zero,zero_add]; exact ht

theorem window_entry (X Z : Finset ℤ) {s q : ℝ} (hs : 1 ≤ s) (hq : 2 ≤ q) (j : ℤ) :
    q*s*(hR X s j+gR X Z s j) ≤ bill X Z j +
      (if j ≠ 0 ∧ s < (C X j:ℝ) ∧ (C X j:ℝ) ≤ q*s then 2*q^2*s^2 else 0) +
      (if 2*s < (R X Z j:ℝ) ∧ (R X Z j:ℝ) ≤ 2*q*s then 2*q^2*s^2 else 0) := by
  have hh : q*s*hR X s j ≤ 2*(C X j:ℝ)*hR X 1 j +
      (if j ≠ 0 ∧ s < (C X j:ℝ) ∧ (C X j:ℝ) ≤ q*s then 2*q^2*s^2 else 0) := by
    by_cases hj : j=0
    · simp [hR,hj]
    simp only [hR,if_neg hj,hj,ne_eq,not_false_eq_true,true_and]
    have h := scalar_window (Nat.cast_nonneg (α := ℝ) (C X j)) (by linarith) hs hq
    split_ifs at h ⊢ <;> nlinarith only [h,sq_nonneg (q*s)]
  have hg := scalar_window (Nat.cast_nonneg (α := ℝ) (R X Z j))
    (by linarith : 0 ≤ 2*s) (by linarith : 2*1 ≤ 2*s) hq
  rw [show q*(2*s) = 2*q*s by ring] at hg
  unfold bill gR at *
  split_ifs at hh hg ⊢ <;> linarith only [hh,hg]

theorem window_bound {X Z : Finset ℤ} (hc : C X = C Z) {s q : ℝ} (hs : 1 ≤ s) (hq : 2 ≤ q) :
    q*s*mass X Z s ≤ budget X Z +
      ((diffWindow X Z s q).card + (sumWindow X Z s q).card:ℝ)*(2*q^2*s^2) := by
  have h := sum_le_sum (s := K X Z) (fun j _ => window_entry X Z hs hq j)
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul,← mul_sum] at h
  rw [mass,diffWindow,sumWindow,add_mul,← add_assoc]
  exact h.trans (add_le_add (add_le_add (total_bill hc) le_rfl) le_rfl)

theorem scalar_step {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    s * max (r-s) 0 ≤ 2*r*(max (r-s) 0 - max (r-2*s) 0) := by
  rcases le_total r s with h|h
  · rw [max_eq_right (by linarith : r-s ≤ 0),max_eq_right (by linarith : r-2*s ≤ 0)]; ring_nf; exact le_rfl
  rw [max_eq_left (by linarith : 0 ≤ r-s)]
  rcases le_total r (2*s) with hh|hh
  · rw [max_eq_right (by linarith : r-2*s ≤ 0),sub_zero]
    exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  rw [max_eq_left (by linarith : 0 ≤ r-2*s)]
  nlinarith [mul_nonneg hr hs]

def remaining (X Z : Finset ℤ) (s : ℝ) := ∑ j ∈ K X Z,
  (2*(C X j:ℝ)*hR X s j + (R X Z j:ℝ)*gR X Z s j)

theorem remaining_nonneg (X Z : Finset ℤ) (s : ℝ) : 0 ≤ remaining X Z s :=
  sum_nonneg fun _ _ => add_nonneg (mul_nonneg (by positivity) (h_nonneg _ _ _))
    (mul_nonneg (by positivity) (g_nonneg _ _ _ _))

theorem mass_step (X Z : Finset ℤ) {s : ℝ} (hs : 0 ≤ s) :
    s*mass X Z s ≤ remaining X Z s - remaining X Z (2*s) := by
  rw [mass,remaining,remaining,mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun j _ => ?_
  have h1 : s*hR X s j ≤ 2*(C X j:ℝ)*(hR X s j - hR X (2*s) j) := by
    by_cases hj : j=0
    · simp [hR,hj]
    simpa [hR,hj] using scalar_step (Nat.cast_nonneg (α := ℝ) (C X j)) hs
  have h2 := scalar_step (Nat.cast_nonneg (α := ℝ) (R X Z j)) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hs)
  unfold gR
  linarith only [h1,h2]

theorem dyadic_mass {X Z : Finset ℤ} (hc : C X = C Z) (L : ℕ) :
    (∑ i ∈ range L, (2:ℝ)^i*mass X Z (2^i)) ≤ budget X Z := by
  have hh := sum_le_sum (s := range L) (fun i _ => mass_step X Z (s := 2^i) (by positivity))
  simp only [← pow_succ'] at hh
  have h : (∑ i ∈ range L, (remaining X Z (2^i) - remaining X Z (2^(i+1)))) =
      remaining X Z 1 - remaining X Z (2^L) := by
    clear hh
    induction L with
    | zero => simp
    | succ l ih => rw [sum_range_succ,ih]; ring
  rw [h] at hh
  exact hh.trans ((sub_le_self _ (remaining_nonneg _ _ _)).trans (total_bill hc))

end PhaseRecovery.Level
#print axioms PhaseRecovery.Level.total_bill
#print axioms PhaseRecovery.Level.window_bound
#print axioms PhaseRecovery.Level.dyadic_mass

