import Pilot.PhaseRecovery.MixedSum
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

open Finset
noncomputable section
namespace PhaseRecovery
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem R_comm (X Z : Finset G) (j : G) : R X Z j = R Z X j := by
  rw [← R_as_filter,← R_as_filter]
  refine card_bij' (fun p _ => p.swap) (fun p _ => p.swap) ?_ ?_ (by intros; rfl) (by intros; rfl)
  · rintro ⟨a,b⟩ hp
    simpa [mem_filter,mem_product,add_comm,and_comm] using hp
  · rintro ⟨a,b⟩ hp
    simpa [mem_filter,mem_product,add_comm,and_comm] using hp

theorem mixed_sum_row_rev (X Z : Finset G) (j : G) :
    (∑ x ∈ X, R X Z (j+x)) = ∑ z ∈ Z, C X (j-z) := by
  simp only [R_comm X Z,mixed_sum_row]
  refine sum_congr rfl fun z _ => ?_
  have h : C X (z-j) = C X (-(z-j)) := Switch.mixed_neg X X _
  rwa [neg_sub] at h

namespace Clip

def act (X Z : Finset G) (f : G → ℝ) : ℝ := (∑ x ∈ X, f x) - ∑ z ∈ Z, f z

def u (X Z : Finset G) (j : G) : ℝ :=
  (if j ∈ X then 1 else 0) - (if j ∈ Z then 1 else 0)

def h (X : Finset G) (s : ℕ) (d : G) : ℕ := if d = 0 then 0 else C X d - s

def g (X Z : Finset G) (s : ℕ) (j : G) : ℕ := R X Z j - 2*s

def v (X Z : Finset G) (s : ℕ) (j : G) : ℝ :=
  -act X Z (fun a => (h X s (j-a) : ℝ) + g X Z s (j+a)) / X.card

theorem coeff_identity (X Z : Finset G) (hc : C X = C Z) (j : G) :
    act X Z (fun a => (C X (j-a) : ℝ) + R X Z (j+a)) = 0 := by
  have hx := mixed_sum_row_rev X Z j
  have hz := mixed_sum_row_rev Z X j
  simp only [R_comm Z X,← hc] at hz
  unfold act
  rw [sum_add_distrib,sum_add_distrib,sub_eq_zero]
  exact_mod_cast (by rw [hx,hz,add_comm] :
    (∑ a ∈ X, C X (j-a)) + (∑ a ∈ X, R X Z (j+a)) =
    (∑ a ∈ Z, C X (j-a)) + (∑ a ∈ Z, R X Z (j+a)))

omit [AddCommGroup G] in theorem act_cancel (X Z : Finset G) (f : G → ℝ) :
    act X Z f = (∑ a ∈ X \ Z, f a) - ∑ a ∈ Z \ X, f a := by
  have split (A B : Finset G) : (∑ a ∈ A ∩ B, f a) + (∑ a ∈ A \ B, f a) = ∑ a ∈ A, f a := by
    have he := sum_filter_add_sum_filter_not A (fun a => a ∈ B) f
    rw [show A.filter (fun a => a ∈ B) = A ∩ B by ext; simp,
        show A.filter (fun a => ¬a ∈ B) = A \ B by ext; simp] at he
    exact he
  unfold act
  rw [← split X Z,← split Z X,inter_comm Z X]
  ring

omit [AddCommGroup G] in theorem act_bound (X Z : Finset G) (f : G → ℝ) (b : ℝ) (hf : ∀ a, |f a| ≤ b) :
    |act X Z f| ≤ (((X \ Z).card : ℝ) + (Z \ X).card)*b := by
  have e (A : Finset G) : |∑ a ∈ A, f a| ≤ A.card*b := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simpa using sum_le_sum (s := A) (fun a _ => hf a)
  rw [act_cancel,add_mul]
  exact (abs_sub _ _).trans (add_le_add (e _) (e _))

def rest (X Z : Finset G) (s : ℕ) (j a : G) : ℕ :=
  (if j-a=0 then 0 else min (C X (j-a)) s) + min (R X Z (j+a)) (2*s)

theorem split_one (X Z : Finset G) (s : ℕ) (j a : G) :
    (C X (j-a) : ℝ) + R X Z (j+a) = ((h X s (j-a) : ℝ) + g X Z s (j+a)) +
      (if a=j then (X.card : ℝ) else 0) + rest X Z s j a := by
  have e : C X (j-a) + R X Z (j+a) = h X s (j-a) + g X Z s (j+a) +
      (if a=j then X.card else 0) + rest X Z s j a := by
    unfold h g rest
    by_cases he : a=j
    · subst a
      rw [sub_self,if_pos rfl,if_pos rfl,if_pos rfl,show C X 0 = X.card by unfold C; rw [filter_true_of_mem (by intro a ha; simpa using ha)]]
      omega
    · rw [if_neg (sub_ne_zero.mpr (Ne.symm he)),if_neg he,if_neg (sub_ne_zero.mpr (Ne.symm he))]
      omega
  exact_mod_cast e

theorem act_decompose (X Z : Finset G) (hc : C X = C Z) (s : ℕ) (j : G) :
    -act X Z (fun a => (h X s (j-a) : ℝ) + g X Z s (j+a)) =
      X.card * u X Z j + act X Z (fun a => rest X Z s j a) := by
  have hi := coeff_identity X Z hc j
  unfold act at *
  simp only [split_one X Z s j,sum_add_distrib,sum_ite_eq'] at hi
  unfold u
  rw [mul_sub,mul_ite,mul_ite,mul_zero,mul_one]
  simp only [sum_add_distrib]
  linarith

theorem pointwise (X Z : Finset G) (hc : C X = C Z) (hn : X.Nonempty) (s : ℕ) (j : G) :
    |v X Z s j - u X Z j| ≤ 3*(s : ℝ)*(2*(X \ Z).card) / X.card := by
  have hn' : (0:ℝ) < X.card := by exact_mod_cast card_pos.mpr hn
  have he : (Z \ X).card = (X \ Z).card := card_sdiff_comm (same_size hc).symm
  have hb := act_bound X Z (fun a => (rest X Z s j a : ℝ)) (3*s) (by
    intro a
    rw [abs_of_nonneg (by positivity)]
    have e : rest X Z s j a ≤ 3*s := by unfold rest; split <;> omega
    change (rest X Z s j a : ℝ) ≤ 3*(s : ℝ)
    exact_mod_cast e)
  rw [he] at hb
  unfold v
  rw [act_decompose X Z hc,add_div,mul_div_cancel_left₀ _ hn'.ne',add_sub_cancel_left,
    abs_div,abs_of_pos hn']
  apply div_le_div_of_nonneg_right _ hn'.le
  exact hb.trans_eq (by ring)

end Clip
end PhaseRecovery
#print axioms PhaseRecovery.Clip.pointwise
