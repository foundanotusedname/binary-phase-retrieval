import Pilot.PhaseRecovery.BlockWeights

open Finset
namespace PhaseRecovery.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

theorem value_000 : cellValue 0 0 0 = 93 := by decide +kernel
theorem value_001 : cellValue 0 0 1 = 123 := by decide +kernel
theorem value_002 : cellValue 0 0 2 = 106 := by decide +kernel
theorem value_010 : cellValue 0 1 0 = 123 := by decide +kernel
theorem value_011 : cellValue 0 1 1 = 261 := by decide +kernel
theorem value_012 : cellValue 0 1 2 = 178 := by decide +kernel
theorem value_020 : cellValue 0 2 0 = 106 := by decide +kernel
theorem value_021 : cellValue 0 2 1 = 178 := by decide +kernel
theorem value_022 : cellValue 0 2 2 = 174 := by decide +kernel
theorem value_100 : cellValue 1 0 0 = 123 := by decide +kernel
theorem value_101 : cellValue 1 0 1 = 261 := by decide +kernel
theorem value_102 : cellValue 1 0 2 = 178 := by decide +kernel
theorem value_110 : cellValue 1 1 0 = 261 := by decide +kernel
theorem value_111 : cellValue 1 1 1 = 695 := by decide +kernel
theorem value_112 : cellValue 1 1 2 = 426 := by decide +kernel
theorem value_120 : cellValue 1 2 0 = 178 := by decide +kernel
theorem value_121 : cellValue 1 2 1 = 426 := by decide +kernel
theorem value_122 : cellValue 1 2 2 = 330 := by decide +kernel
theorem value_200 : cellValue 2 0 0 = 106 := by decide +kernel
theorem value_201 : cellValue 2 0 1 = 178 := by decide +kernel
theorem value_202 : cellValue 2 0 2 = 174 := by decide +kernel
theorem value_210 : cellValue 2 1 0 = 178 := by decide +kernel
theorem value_211 : cellValue 2 1 1 = 426 := by decide +kernel
theorem value_212 : cellValue 2 1 2 = 330 := by decide +kernel
theorem value_220 : cellValue 2 2 0 = 174 := by decide +kernel
theorem value_221 : cellValue 2 2 1 = 330 := by decide +kernel
theorem value_222 : cellValue 2 2 2 = 346 := by decide +kernel

end PhaseRecovery.Blocks
#print axioms PhaseRecovery.Blocks.value_111

