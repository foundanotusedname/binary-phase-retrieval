import Pilot.PhaseRecovery.Energy
import Pilot.PhaseRecovery.Anchors
import Pilot.PhaseRecovery.Distance
import Pilot.PhaseRecovery.Alignment
import Pilot.PhaseRecovery.Uniqueness
import Pilot.PhaseRecovery.GoodPool
import Pilot.PhaseRecovery.Verify
import Pilot.PhaseRecovery.Screen
import Pilot.PhaseRecovery.Recovery
import Pilot.PhaseRecovery.Encoding
import Pilot.PhaseRecovery.EncodingTransfer
import Pilot.PhaseRecovery.NegativeMoment
import Pilot.PhaseRecovery.Mixed

#print axioms PhaseRecovery.nE_le_M
#print axioms PhaseRecovery.ghost_bound
#print axioms PhaseRecovery.card_edge_fiber
#print axioms PhaseRecovery.sum_over_differences
#print axioms PhaseRecovery.E_table
#print axioms PhaseRecovery.tripleEnergy_table
#print axioms PhaseRecovery.permutation_count
#print axioms PhaseRecovery.tripleEnergy_partition
#print axioms PhaseRecovery.M_table
#print axioms PhaseRecovery.E_congr
#print axioms PhaseRecovery.M_congr
#print axioms PhaseRecovery.diff_mem_iff
#print axioms PhaseRecovery.pool_iff
#print axioms PhaseRecovery.pair_diff
#print axioms PhaseRecovery.pool_contains
#print axioms PhaseRecovery.three_anchor_bound
#print axioms PhaseRecovery.row_constant
#print axioms PhaseRecovery.sumDistinct_two
#print axioms PhaseRecovery.sumDistinct_swap
#print axioms PhaseRecovery.sumDistinct_rotate
#print axioms PhaseRecovery.sumEdges_const
#print axioms PhaseRecovery.excess_sum
#print axioms PhaseRecovery.sumDistinct_rows
#print axioms PhaseRecovery.edge_by_diff
#print axioms PhaseRecovery.same_supp
#print axioms PhaseRecovery.same_size
#print axioms PhaseRecovery.compare_fibers
#print axioms PhaseRecovery.compare_edges
#print axioms PhaseRecovery.Distance.diff_excess_sq
#print axioms PhaseRecovery.Distance.sum_excess_sq
#print axioms PhaseRecovery.Distance.common_le
#print axioms PhaseRecovery.Distance.point_bound
#print axioms PhaseRecovery.local_distance
#print axioms PhaseRecovery.C_shift
#print axioms PhaseRecovery.C_reflect
#print axioms PhaseRecovery.rep_C
#print axioms PhaseRecovery.third_or_ghost
#print axioms PhaseRecovery.covered_excess
#print axioms PhaseRecovery.row_bound
#print axioms PhaseRecovery.alignment_raw
#print axioms PhaseRecovery.minimum_rep
#print axioms PhaseRecovery.excess_sum_M
#print axioms PhaseRecovery.alignment_two
#print axioms PhaseRecovery.threshold_contradiction
#print axioms PhaseRecovery.small_congruent
#print axioms PhaseRecovery.three_anchor_alignment
#print axioms PhaseRecovery.uniqueness_15A
#print axioms PhaseRecovery.pool_normalize
#print axioms PhaseRecovery.good_anchors
#print axioms PhaseRecovery.one_pass_bound
#print axioms PhaseRecovery.good_candidate
#print axioms PhaseRecovery.verify_iff
#print axioms PhaseRecovery.small_output
#print axioms PhaseRecovery.candidate_size
#print axioms PhaseRecovery.table_size
#print axioms PhaseRecovery.fake_neighbors
#print axioms PhaseRecovery.true_neighbors
#print axioms PhaseRecovery.screen_eq
#print axioms PhaseRecovery.trials_card
#print axioms PhaseRecovery.recover_sound
#print axioms PhaseRecovery.recover_complete
#print axioms PhaseRecovery.recovery_15A
#print axioms PhaseRecovery.Encoding.code_succ
#print axioms PhaseRecovery.Encoding.code_kernel
#print axioms PhaseRecovery.Encoding.code_sum_zero
#print axioms PhaseRecovery.Encoding.radius_pos
#print axioms PhaseRecovery.Encoding.box_radius
#print axioms PhaseRecovery.Encoding.code_inj_sums
#print axioms PhaseRecovery.Encoding.map_pair_eq
#print axioms PhaseRecovery.Encoding.map_inj
#print axioms PhaseRecovery.Encoding.code_card
#print axioms PhaseRecovery.Encoding.axis_injective
#print axioms PhaseRecovery.Encoding.map_C
#print axioms PhaseRecovery.Encoding.map_E
#print axioms PhaseRecovery.Encoding.map_triple_eq
#print axioms PhaseRecovery.Encoding.map_M
#print axioms PhaseRecovery.Encoding.map_C_iff
#print axioms PhaseRecovery.Encoding.map_congruent_iff
#print axioms PhaseRecovery.Encoding.code_transfer
#print axioms PhaseRecovery.Encoding.dimension_iff
#print axioms PhaseRecovery.Encoding.map_supp
#print axioms PhaseRecovery.Encoding.anchored_subset
#print axioms PhaseRecovery.Encoding.decode_solution
#print axioms PhaseRecovery.Encoding.decode_code
#print axioms PhaseRecovery.Encoding.decode_axis
#print axioms PhaseRecovery.Encoding.map_table
#print axioms PhaseRecovery.Encoding.code_table
#print axioms PhaseRecovery.NegativeMoment.mem_keys
#print axioms PhaseRecovery.NegativeMoment.sum_coeff
#print axioms PhaseRecovery.NegativeMoment.sum_coeff_sq
#print axioms PhaseRecovery.NegativeMoment.moment_bound
#print axioms PhaseRecovery.NegativeMoment.negative_sixth
#print axioms PhaseRecovery.mixed_edges
#print axioms PhaseRecovery.mixed_mass
#print axioms PhaseRecovery.repeated_cost
#print axioms PhaseRecovery.mixed_split
#print axioms PhaseRecovery.mixed_repeated_arithmetic
#print axioms PhaseRecovery.mixed_repeated_bound
#print axioms PhaseRecovery.B8_count
