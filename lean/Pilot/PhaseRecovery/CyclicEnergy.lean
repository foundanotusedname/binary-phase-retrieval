import Pilot.PhaseRecovery.MixedLayers

open Finset
namespace PhaseRecovery.Switch

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem pair_row (A : Finset G) (x a : G) :
    (∑ y ∈ A, ∑ b ∈ A, if a+b=x+y then 1 else (0:ℕ)) = C A (a-x) := by
  rw [sum_comm,C,card_filter]
  refine sum_congr rfl fun b _ => ?_
  have h (y : G) : a+b=x+y ↔ b+(a-x)=y := by
    rw [show b+(a-x) = (a+b)-x by abel,sub_eq_iff_eq_add,add_comm y x]
  simp only [h,sum_ite_eq]

theorem pair_energy (A : Finset G) :
    (∑ x ∈ A, ∑ y ∈ A, ∑ a ∈ A, ∑ b ∈ A, if a+b=x+y then 1 else (0:ℕ)) + A.card =
      E A + 2*A.card^2 := by
  have hr (x : G) (hx : x ∈ A) :
      (∑ y ∈ A, ∑ a ∈ A, ∑ b ∈ A, if a+b=x+y then 1 else (0:ℕ)) + 1 =
      (∑ a ∈ A, if x=a then 0 else C A (a-x)-1) + 2*A.card := by
    rw [sum_comm]
    have h (a : G) (ha : a ∈ A) :
        (∑ y ∈ A, ∑ b ∈ A, if a+b=x+y then 1 else (0:ℕ)) + (if x=a then 1 else 0) =
        (if x=a then 0 else C A (a-x)-1) + 1 + (if x=a then A.card else 0) := by
      rw [pair_row]
      by_cases he : x=a
      · subst a
        have h0 : C A 0 = A.card := by unfold C; rw [filter_true_of_mem (fun y hy => by simpa using hy)]
        simp only [sub_self,h0,if_true]; omega
      · have hh := diff_mem_iff.mp (pair_diff hx ha)
        simp only [if_neg he]; omega
    have hs := sum_congr (s₁ := A) rfl h
    rw [sum_add_distrib,sum_ite_eq,if_pos hx,sum_add_distrib,sum_add_distrib,sum_ite_eq,
      if_pos hx,← card_eq_sum_ones] at hs
    omega
  have hs := sum_congr (s₁ := A) rfl hr
  rw [sum_add_distrib,← card_eq_sum_ones,sum_add_distrib,sum_const,Nat.nsmul_eq_mul] at hs
  rw [hs,E]
  ring

variable (s : ℕ) [NeZero s]

theorem reduced_pair (hs : 2 ≤ s) :
    pairMass s (X s) = 2*plain s 2 0 + s^3 + 4*(fixed s 1 1 + 2*s*s^2) := by
  rw [pair_decomposition s hs,no_fiber s hs 2 0 (by decide),no_fiber s hs 0 2 (by decide),
    no_fiber s hs 1 1 (by decide),with_fiber s hs 0 0 1 (by decide),
    with_fiber s hs 1 0 0 (by decide),with_fiber s hs 0 1 0 (by decide),
    fixed_symm s 0 2,fixed_pos,plain_symm s 0 1,plain_one,plain_zero]
  ring

theorem reduced_triple (hs : 2 ≤ s) :
    tripleEnergy (X s) = 2*plain s 3 0 + s^5 +
      9*(2*fixed s 2 1 + 2*s*plain s 2 0 + 2*s^3*s^2) + 36*s*plain s 1 1 := by
  rw [triple_decomposition s hs,no_fiber s hs 3 0 (by decide),no_fiber s hs 0 3 (by decide),
    with_fiber s hs 0 0 2 (by decide),no_fiber s hs 2 1 (by decide),no_fiber s hs 1 2 (by decide),
    with_fiber s hs 2 0 0 (by decide),with_fiber s hs 0 2 0 (by decide),
    with_fiber s hs 1 0 1 (by decide),with_fiber s hs 0 1 1 (by decide),with_fiber s hs 1 1 0 (by decide),
    fixed_symm s 0 3,fixed_pos,fixed_symm s 1 2,plain_symm s 0 2,plain_symm s 0 1,plain_zero,plain_one]
  ring

theorem exact_E (hs : 2 ≤ s) : E (X s) + 6*s^2 = 5*s^3+s := by
  have h := pair_energy (X s)
  change pairMass s (X s) + _ = _ at h
  rw [reduced_pair s hs,card_X s hs,fixed11] at h
  have h₂ := plain_two s
  have h₁ := congrArg (fun k => s^2*k) (Nat.sub_add_cancel (show 1 ≤ s by omega))
  ring_nf at h h₁ h₂ ⊢
  omega

theorem exact_M (hs : 2 ≤ s) :
    M (X s) + 108*s^4 + 96*s^3 + 4*s = 127*s^5 + 81*s^2 := by
  have hp := tripleEnergy_partition (X s)
  have hq := permutation_count (X s)
  rw [reduced_triple s hs,fixed21,plain11] at hp
  rw [card_X s hs] at hq
  have h₂ := plain_two s
  have h₃ := plain_three s
  have h₄ := congrArg (fun k => s*k) h₂
  have h₅ := congrArg (fun k => s^2*k) h₂
  have hpos : 1 ≤ s^2 := by nlinarith
  have h₆ := congrArg (fun k => s^3*k) (Nat.sub_add_cancel hpos)
  have h₇ := congrArg (fun k => s^2*k*(4*s^2-4)) (Nat.sub_add_cancel (show 1 ≤ s by omega))
  have h₈ := congrArg (fun k => s^2*k) (Nat.sub_add_cancel (show 4 ≤ 4*s^2 by omega))
  have h₉ := congrArg (fun k => s^3*k) (Nat.sub_add_cancel (show 4 ≤ 4*s^2 by omega))
  ring_nf at hp hq h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ ⊢
  omega

theorem cyclic_exact (hs : 2 ≤ s) :
    (cyclicX s).card = 2*s^2+s ∧ C (cyclicX s) = C (cyclicY s) ∧
    ¬ Congruent (cyclicY s) (cyclicX s) ∧
    E (cyclicX s) + 6*s^2 = 5*s^3+s ∧
    M (cyclicX s) + 108*s^4 + 96*s^3 + 4*s = 127*s^5 + 81*s^2 := by
  obtain ⟨hcard,hC,hD,hE,hM⟩ := cyclic_switch s hs
  exact ⟨hcard,hC,hD,by rw [hE]; exact exact_E s hs,by rw [hM]; exact exact_M s hs⟩

end PhaseRecovery.Switch
#print axioms PhaseRecovery.Switch.cyclic_exact
