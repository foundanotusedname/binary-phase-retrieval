import Pilot.PhaseRecovery.Mixed
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

open Finset
namespace PhaseRecovery.Blocks

def low (b : Bool) (i : Fin 3) : Finset ℤ :=
  if b then
    if i = 0 then {0,1,5} else if i = 1 then {0,1,7,9,13} else {0,1,3,6}
  else
    if i = 0 then {0,4,5} else if i = 1 then {0,4,6,12,13} else {0,3,5,6}

theorem range_low (b : Bool) (i : Fin 3) (a : ℤ) (h : a ∈ low b i) : 0 ≤ a ∧ a ≤ 13 := by
  cases b <;> fin_cases i <;> simp [low] at h <;> omega

theorem card_low (b : Bool) (i : Fin 3) :
    (low b i).card = if i = 0 then 3 else if i = 1 then 5 else 4 := by
  cases b <;> fin_cases i <;> decide

theorem outside (b : Bool) (i j : Fin 3) (d : ℤ) (h : d < -13 ∨ 13 < d) :
    mixed (low b i) (low b j) d = 0 := by
  by_contra hne
  obtain ⟨a,ha⟩ := card_pos.mp (Nat.pos_of_ne_zero hne : 0 < ((low b i).filter fun x => x+d ∈ low b j).card)
  obtain ⟨hx,hy⟩ := mem_filter.mp ha
  have h₁ := range_low _ _ _ hx
  have h₂ := range_low _ _ _ hy
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem cross_table (i j : Fin 3) (d : ℤ) :
    mixed (low false i) (low false j) d = mixed (low true i) (low true j) d := by
  by_cases h : d < -13 ∨ 13 < d
  · rw [outside _ _ _ _ h,outside _ _ _ _ h]
  push_neg at h
  obtain ⟨hl,hr⟩ := h
  fin_cases i <;> fin_cases j <;> interval_cases d <;> decide

end PhaseRecovery.Blocks
#print axioms PhaseRecovery.Blocks.cross_table
