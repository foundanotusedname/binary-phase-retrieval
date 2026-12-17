import Pilot.PhaseRecovery.PairSlice
import Pilot.PhaseRecovery.TripleFormula

open Finset
namespace PhaseRecovery.Blocks

theorem pair_00 : value2 0 0 = 15 := by decide +kernel
theorem pair_01 : value2 0 1 = 19 := by decide +kernel
theorem pair_02 : value2 0 2 = 16 := by decide +kernel
theorem pair_10 : value2 1 0 = 19 := by decide +kernel
theorem pair_11 : value2 1 1 = 49 := by decide +kernel
theorem pair_12 : value2 1 2 = 28 := by decide +kernel
theorem pair_20 : value2 2 0 = 16 := by decide +kernel
theorem pair_21 : value2 2 1 = 28 := by decide +kernel
theorem pair_22 : value2 2 2 = 32 := by decide +kernel

theorem raw_pair (p k : ℕ) :
    energy2 (exampleSet false p k) + weighted p k (fun a => value2 a a) =
      2*weighted p k (fun a => weighted p k (fun b => value2 a b)) := by
  have h := full_pair (total p k) (kind p k)
  have ht : (∑ i ∈ range (total p k), ∑ j ∈ range (total p k),
      value2 (kind p k i) (kind p k j)) = weighted p k (fun a => weighted p k (fun b => value2 a b)) := by
    rw [← sum_kind]
    exact sum_congr rfl fun i _ => sum_kind p k (value2 (kind p k i))
  rw [ht,sum_kind p k (fun a => value2 a a)] at h
  exact h

theorem E_50 (k : ℕ) (hk : 1 ≤ k) :
    E (exampleSet false 12 k) + 260*k = 2592*k^2 := by
  have h := raw_pair 12 k
  simp only [weighted,pair_00,pair_01,pair_02,pair_10,pair_11,pair_12,pair_20,pair_21,pair_22] at h
  have he := E_partition (exampleSet false 12 k)
  rw [(examples 12 k (by decide) hk).2.2.1 false] at he
  linarith only [h,he]

theorem E_47 (k : ℕ) (hk : 1 ≤ k) :
    E (exampleSet false 11 k) + 248*k = 2268*k^2 := by
  have h := raw_pair 11 k
  simp only [weighted,pair_00,pair_01,pair_02,pair_10,pair_11,pair_12,pair_20,pair_21,pair_22] at h
  have he := E_partition (exampleSet false 11 k)
  rw [(examples 11 k (by decide) hk).2.2.1 false] at he
  linarith only [h,he]

end PhaseRecovery.Blocks
#print axioms PhaseRecovery.Blocks.E_50
#print axioms PhaseRecovery.Blocks.E_47
