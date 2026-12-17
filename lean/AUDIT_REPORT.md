# Proof index for the preprint of 17 December 2026

The 25 entries below follow the [paper](../main.pdf). Declaration names omit the common `PhaseRecovery` prefix. Each link opens the declaration at its first line. The [entry file](Pilot/PhaseRecovery.lean) requests 1,619 axiom reports, including auxiliary results. The expanded lists link to the supporting lemmas for each result. Some declarations serve more than one result.

The manuscript incorporates the stronger formal statements for Lemma 5.3, Theorem 9.2, Lemma 10.1 and Theorem 10.2. Section 12 and the [scope notes](README.md#scope-of-verification) distinguish the formal algorithmic guarantees for 1.2, 1.3 and 5.1 from the binary cost arguments in the paper. The [audited sources](https://github.com/foundanotusedname/binary-phase-retrieval/tree/271ba6c400ef09f78078c2351f35bc3248c0eb99/lean) include the independent proof of the required Mahler measure bound. [Build and check the proofs](README.md) or inspect [the recorded output](axioms.txt).

### Theorem 1.1  Uniform recovery and the cyclic exponent

`thm:15`

- [`uniqueness_15A`](Pilot/PhaseRecovery/Uniqueness.lean#L101)
- [`recovery_15A`](Pilot/PhaseRecovery/Recovery.lean#L38)
- [`Scan.recovery_cost`](Pilot/PhaseRecovery/Scan.lean#L194)
- [`Tape.binary_15A`](Pilot/PhaseRecovery/TapeSingle.lean#L49)
- [`Switch.cyclic_exact`](Pilot/PhaseRecovery/CyclicEnergy.lean#L89)
- [`Switch.cyclic_real_limit`](Pilot/PhaseRecovery/CyclicLimit.lean#L48)
- [`Uniform.cyclic_all`](Pilot/PhaseRecovery/RecoverySemantics.lean#L42)

<details>
<summary>Supporting declarations (33)</summary>

- [`small_congruent`](Pilot/PhaseRecovery/Uniqueness.lean#L56)
- [`good_anchors`](Pilot/PhaseRecovery/GoodPool.lean#L28)
- [`one_pass_bound`](Pilot/PhaseRecovery/GoodPool.lean#L52)
- [`good_candidate`](Pilot/PhaseRecovery/GoodPool.lean#L86)
- [`screen_eq`](Pilot/PhaseRecovery/Screen.lean#L58)
- [`verify_iff`](Pilot/PhaseRecovery/Verify.lean#L11)
- [`trials_card`](Pilot/PhaseRecovery/Recovery.lean#L15)
- [`recover_complete`](Pilot/PhaseRecovery/Recovery.lean#L23)
- [`recover_sound`](Pilot/PhaseRecovery/Recovery.lean#L20)
- [`Scan.lookup_spec`](Pilot/PhaseRecovery/Scan.lean#L31)
- [`Scan.check_spec`](Pilot/PhaseRecovery/Scan.lean#L83)
- [`Scan.run_spec`](Pilot/PhaseRecovery/Scan.lean#L154)
- [`Tape.single_bound`](Pilot/PhaseRecovery/TapeSingle.lean#L9)
- [`Tape.single_family`](Pilot/PhaseRecovery/TapeSingle.lean#L29)
- [`Tape.canonical_15A`](Pilot/PhaseRecovery/TapeCanonical.lean#L142)
- [`Tape.KeyExpr.screen_row`](Pilot/PhaseRecovery/TapeScreen.lean#L9)
- [`Tape.KeyExpr.simultaneous_screen`](Pilot/PhaseRecovery/TapeScreen.lean#L30)
- [`Tape.KeyExpr.third_pool_input`](Pilot/PhaseRecovery/TapeRestore.lean#L26)
- [`Tape.KeyExpr.pool_restore`](Pilot/PhaseRecovery/TapeRestore.lean#L8)
- [`Tape.KeyExpr.allPools_15A`](Pilot/PhaseRecovery/TapeAllPools.lean#L117)
- [`Tape.KeyExpr.allPools_spec`](Pilot/PhaseRecovery/TapeAllPools.lean#L84)
- [`Switch.six_cancel`](Pilot/PhaseRecovery/Newton.lean#L42)
- [`Switch.cyclic_switch`](Pilot/PhaseRecovery/Cyclic.lean#L100)
- [`Switch.period_parity`](Pilot/PhaseRecovery/CyclicGrowth.lean#L8)
- [`Switch.period_polynomial`](Pilot/PhaseRecovery/CyclicGrowth.lean#L18)
- [`Switch.growth_squared`](Pilot/PhaseRecovery/CyclicGrowth.lean#L46)
- [`Switch.cyclic_family`](Pilot/PhaseRecovery/CyclicGrowth.lean#L61)
- [`cyclic_obstruction`](Pilot/PhaseRecovery/CyclicExponent.lean#L31)
- [`cyclic_exponent_iff`](Pilot/PhaseRecovery/CyclicExponent.lean#L57)
- [`Switch.norm_formula`](Pilot/PhaseRecovery/CyclicLimit.lean#L43)
- [`Switch.cyclic_limit`](Pilot/PhaseRecovery/CyclicLimit.lean#L36)
- [`cyclic_scan_eq`](Pilot/PhaseRecovery/ThresholdMax.lean#L74)
- [`cyclic_scan_sup`](Pilot/PhaseRecovery/ThresholdMax.lean#L86)

</details>

### Theorem 1.2  Enumeration

`thm:16B`

- [`LinearPool.integer_enumeration_16B`](Pilot/PhaseRecovery/IntegerEnum.lean#L74)
- [`Tape.KeyExpr.enumeration_bit_bound`](Pilot/PhaseRecovery/EnumerationCost.lean#L46)

<details>
<summary>Supporting declarations (195)</summary>

- [`LinearPool.prop_4_2`](Pilot/PhaseRecovery/Nullity.lean#L64)
- [`LinearPool.separating`](Pilot/PhaseRecovery/Backsolve.lean#L10)
- [`LinearPool.backsolve`](Pilot/PhaseRecovery/Backsolve.lean#L40)
- [`LinearPool.candidates_card`](Pilot/PhaseRecovery/Backsolve.lean#L63)
- [`LinearPool.candidates_complete`](Pilot/PhaseRecovery/Backsolve.lean#L70)
- [`LinearPool.matrix_eq`](Pilot/PhaseRecovery/Enumerate.lean#L33)
- [`LinearPool.poolList_complete`](Pilot/PhaseRecovery/Enumerate.lean#L61)
- [`LinearPool.pool_witness`](Pilot/PhaseRecovery/Enumerate.lean#L78)
- [`LinearPool.enumeration_16B`](Pilot/PhaseRecovery/Enumerate.lean#L159)
- [`LinearPool.distinct_classes`](Pilot/PhaseRecovery/Dedup.lean#L81)
- [`LinearPool.slack_le`](Pilot/PhaseRecovery/Budget.lean#L9)
- [`LinearPool.pool_scale`](Pilot/PhaseRecovery/Budget.lean#L19)
- [`LinearPool.budget_scale`](Pilot/PhaseRecovery/Budget.lean#L49)
- [`LinearPool.logarithmic`](Pilot/PhaseRecovery/LogBudget.lean#L8)
- [`LinearPool.eventual_logarithmic`](Pilot/PhaseRecovery/LogBudget.lean#L50)
- [`LinearPool.choices_polynomial`](Pilot/PhaseRecovery/PolynomialTrials.lean#L8)
- [`LinearPool.trial_polynomial`](Pilot/PhaseRecovery/PolynomialTrials.lean#L26)
- [`LinearPool.augmented_design`](Pilot/PhaseRecovery/MinorSize.lean#L60)
- [`LinearPool.fixed_rhs_bound`](Pilot/PhaseRecovery/MinorSize.lean#L46)
- [`LinearPool.det_bit_size`](Pilot/PhaseRecovery/MinorSize.lean#L26)
- [`LinearPool.pool_minor_size`](Pilot/PhaseRecovery/MinorSize.lean#L65)
- [`LinearPool.cramer_solves`](Pilot/PhaseRecovery/Cramer.lean#L10)
- [`LinearPool.cramer_forced`](Pilot/PhaseRecovery/Cramer.lean#L20)
- [`LinearPool.cramer_minor`](Pilot/PhaseRecovery/Cramer.lean#L47)
- [`LinearPool.pool_backsolve_size`](Pilot/PhaseRecovery/Cramer.lean#L59)
- [`Elim.start`](Pilot/PhaseRecovery/Bareiss.lean#L28)
- [`Elim.pivot_det`](Pilot/PhaseRecovery/Bareiss.lean#L81)
- [`Elim.exact_step`](Pilot/PhaseRecovery/Bareiss.lean#L121)
- [`Elim.valid_step`](Pilot/PhaseRecovery/Bareiss.lean#L129)
- [`Elim.reduce_spec`](Pilot/PhaseRecovery/Sweep.lean#L60)
- [`Elim.free_bound`](Pilot/PhaseRecovery/IntegralSolutions.lean#L16)
- [`Elim.reconstruct_solution`](Pilot/PhaseRecovery/IntegralSolutions.lean#L68)
- [`Elim.solutions_spec`](Pilot/PhaseRecovery/IntegralSolutions.lean#L88)
- [`LinearPool.integerPool_complete`](Pilot/PhaseRecovery/IntegerPool.lean#L69)
- [`LinearPool.ordered_classes`](Pilot/PhaseRecovery/OrderedKey.lean#L29)
- [`LinearPool.read_parameters`](Pilot/PhaseRecovery/InputTable.lean#L25)
- [`LinearPool.fromTable_16B`](Pilot/PhaseRecovery/InputTable.lean#L50)
- [`LinearPool.fromTable_polynomial`](Pilot/PhaseRecovery/InputTable.lean#L65)
- [`Elim.state_size`](Pilot/PhaseRecovery/EliminationSize.lean#L33)
- [`Elim.raw_size`](Pilot/PhaseRecovery/EliminationSize.lean#L49)
- [`LinearPool.elimination_size`](Pilot/PhaseRecovery/EliminationSize.lean#L77)
- [`Elim.partial_dot`](Pilot/PhaseRecovery/EliminationBits.lean#L17)
- [`Elim.res_limit`](Pilot/PhaseRecovery/EliminationBits.lean#L35)
- [`Elim.update_product`](Pilot/PhaseRecovery/EliminationBits.lean#L46)
- [`Elim.cap_bits`](Pilot/PhaseRecovery/EliminationBits.lean#L54)
- [`Elim.precision_bound`](Pilot/PhaseRecovery/EliminationBits.lean#L66)
- [`Elim.metered_eq`](Pilot/PhaseRecovery/MeterSweep.lean#L38)
- [`Elim.metered_bound`](Pilot/PhaseRecovery/MeterSweep.lean#L47)
- [`Elim.operands`](Pilot/PhaseRecovery/MeterSweep.lean#L67)
- [`Elim.sweep_charge_le`](Pilot/PhaseRecovery/MeterSweep.lean#L105)
- [`Elim.assignment_size`](Pilot/PhaseRecovery/AssignmentSize.lean#L9)
- [`LinearPool.table_sweeps`](Pilot/PhaseRecovery/PoolWork.lean#L62)
- [`LinearPool.trial_width`](Pilot/PhaseRecovery/Coordinates.lean#L56)
- [`LinearPool.cyclic_width`](Pilot/PhaseRecovery/Coordinates.lean#L70)
- [`LinearPool.keyWork_le`](Pilot/PhaseRecovery/CanonicalWork.lean#L40)
- [`LinearPool.table_groupWork`](Pilot/PhaseRecovery/CanonicalWork.lean#L72)
- [`LinearPool.input_subtotals`](Pilot/PhaseRecovery/Preparation.lean#L21)
- [`LinearPool.preparation_le`](Pilot/PhaseRecovery/Preparation.lean#L83)
- [`LinearPool.allAssignments_poly`](Pilot/PhaseRecovery/TrialWork.lean#L73)
- [`LinearPool.work_le`](Pilot/PhaseRecovery/TotalWork.lean#L47)
- [`LinearPool.recovery_work_16B`](Pilot/PhaseRecovery/TotalWork.lean#L76)
- [`LinearPool.eval_workPolynomial`](Pilot/PhaseRecovery/CostPolynomial.lean#L29)
- [`LinearPool.polynomial_enumeration`](Pilot/PhaseRecovery/CostPolynomial.lean#L36)
- [`LinearPool.six_upper`](Pilot/PhaseRecovery/AllSizes.lean#L7)
- [`LinearPool.small_budget`](Pilot/PhaseRecovery/AllSizes.lean#L17)
- [`LinearPool.choices_all`](Pilot/PhaseRecovery/AllSizes.lean#L37)
- [`LinearPool.polynomial_all_sizes`](Pilot/PhaseRecovery/AllSizes.lean#L58)
- [`Bits.ripple_spec`](Pilot/PhaseRecovery/BitAdder.lean#L39)
- [`Bits.minus_spec`](Pilot/PhaseRecovery/BitAdder.lean#L72)
- [`Bits.encode_size`](Pilot/PhaseRecovery/BitAdder.lean#L121)
- [`Bits.product_spec`](Pilot/PhaseRecovery/BitProduct.lean#L31)
- [`Bits.divide_spec`](Pilot/PhaseRecovery/BitDivision.lean#L36)
- [`Bits.divide_exact`](Pilot/PhaseRecovery/BitDivision.lean#L76)
- [`Bits.signedProduct_spec`](Pilot/PhaseRecovery/SignedBits.lean#L34)
- [`Bits.signedDivide_spec`](Pilot/PhaseRecovery/SignedBits.lean#L45)
- [`Bits.pivotBits_spec`](Pilot/PhaseRecovery/PivotBits.lean#L32)
- [`Bits.all_pivot_bits`](Pilot/PhaseRecovery/PivotBits.lean#L45)
- [`Bits.combine_spec`](Pilot/PhaseRecovery/BitSum.lean#L17)
- [`Bits.narrow_spec`](Pilot/PhaseRecovery/BitSum.lean#L48)
- [`Bits.represents_add`](Pilot/PhaseRecovery/BitOps.lean#L41)
- [`Bits.represents_sub`](Pilot/PhaseRecovery/BitOps.lean#L51)
- [`Bits.represents_mul`](Pilot/PhaseRecovery/BitOps.lean#L58)
- [`Bits.represents_div`](Pilot/PhaseRecovery/BitOps.lean#L70)
- [`Bits.dotBits_spec`](Pilot/PhaseRecovery/BitRows.lean#L15)
- [`Bits.rowBits_spec`](Pilot/PhaseRecovery/BitRows.lean#L64)
- [`Bits.entryBits_spec`](Pilot/PhaseRecovery/BitUpdate.lean#L26)
- [`Bits.nextBits_spec`](Pilot/PhaseRecovery/BitUpdate.lean#L45)
- [`Bits.searchBits_spec`](Pilot/PhaseRecovery/BitSweep.lean#L21)
- [`Bits.checkBits_spec`](Pilot/PhaseRecovery/BitSweep.lean#L51)
- [`Bits.sweepBits_spec`](Pilot/PhaseRecovery/BitSweep.lean#L66)
- [`Bits.eliminate_bits`](Pilot/PhaseRecovery/BitSweep.lean#L96)
- [`Bits.integer_bits`](Pilot/PhaseRecovery/CoordinateBits.lean#L71)
- [`Bits.remainder_spec`](Pilot/PhaseRecovery/CoordinateBits.lean#L7)
- [`Bits.cyclicOp_spec`](Pilot/PhaseRecovery/CoordinateBits.lean#L23)
- [`Bits.cyclic_bits`](Pilot/PhaseRecovery/CoordinateBits.lean#L53)
- [`Tape.dictionary_spec`](Pilot/PhaseRecovery/TapeLookup.lean#L90)
- [`Tape.counts_table`](Pilot/PhaseRecovery/TapeSolve.lean#L13)
- [`Tape.orderRows_records`](Pilot/PhaseRecovery/TapeOrder.lean#L62)
- [`Tape.binary_enumeration`](Pilot/PhaseRecovery/TapeSolve.lean#L31)
- [`Tape.ordered_enumeration`](Pilot/PhaseRecovery/TapeInput.lean#L15)
- [`Tape.lookupM_tape`](Pilot/PhaseRecovery/TapeMeter.lean#L119)
- [`Tape.fetch_table`](Pilot/PhaseRecovery/TapeCharges.lean#L15)
- [`Tape.prepare_spec`](Pilot/PhaseRecovery/TapeCharges.lean#L40)
- [`Tape.enumerationM_spec`](Pilot/PhaseRecovery/TapeCharges.lean#L56)
- [`Tape.allFromBits_spec`](Pilot/PhaseRecovery/TapeRaw.lean#L70)
- [`Tape.residue_read`](Pilot/PhaseRecovery/TapeMixed.lean#L16)
- [`Tape.residue_meter`](Pilot/PhaseRecovery/TapeMixed.lean#L20)
- [`Tape.pair_read`](Pilot/PhaseRecovery/TapeMixed.lean#L39)
- [`Tape.pair_meter`](Pilot/PhaseRecovery/TapeMixed.lean#L44)
- [`Tape.coord_read`](Pilot/PhaseRecovery/TapeMixed.lean#L82)
- [`Tape.coord_meter`](Pilot/PhaseRecovery/TapeMixed.lean#L90)
- [`Tape.coord_16B`](Pilot/PhaseRecovery/TapeMixed.lean#L104)
- [`Tape.uniform_logarithmic`](Pilot/PhaseRecovery/TapeUniform.lean#L7)
- [`Tape.uniform_large`](Pilot/PhaseRecovery/TapeUniform.lean#L27)
- [`Tape.uniform_choices`](Pilot/PhaseRecovery/TapeUniform.lean#L45)
- [`Tape.uniform_work`](Pilot/PhaseRecovery/TapeUniform.lean#L66)
- [`Tape.uniform_16B`](Pilot/PhaseRecovery/TapeUniform.lean#L81)
- [`Tape.header_count`](Pilot/PhaseRecovery/TapeHeader.lean#L22)
- [`Tape.parseHead_spec`](Pilot/PhaseRecovery/TapeHeader.lean#L53)
- [`Tape.input_exists`](Pilot/PhaseRecovery/TapeHeader.lean#L77)
- [`Tape.execute_spec`](Pilot/PhaseRecovery/TapeHeader.lean#L81)
- [`Tape.mask_flags`](Pilot/PhaseRecovery/TapeMask.lean#L10)
- [`Tape.restore_mark`](Pilot/PhaseRecovery/TapeMask.lean#L28)
- [`Tape.export_spec`](Pilot/PhaseRecovery/TapeMask.lean#L38)
- [`Tape.canonical_anchored`](Pilot/PhaseRecovery/TapeMask.lean#L69)
- [`Tape.output_subset`](Pilot/PhaseRecovery/TapeMask.lean#L80)
- [`Tape.emit_eq`](Pilot/PhaseRecovery/TapeOutput.lean#L18)
- [`Tape.input_support`](Pilot/PhaseRecovery/TapeOutput.lean#L31)
- [`Tape.output_length`](Pilot/PhaseRecovery/TapeOutput.lean#L38)
- [`Tape.emit_spec`](Pilot/PhaseRecovery/TapeOutput.lean#L58)
- [`Tape.present_spec`](Pilot/PhaseRecovery/TapeMarks.lean#L17)
- [`Tape.writeMark_spec`](Pilot/PhaseRecovery/TapeMarks.lean#L40)
- [`Tape.mark_cost`](Pilot/PhaseRecovery/TapeMarks.lean#L51)
- [`Tape.makeRows_spec`](Pilot/PhaseRecovery/TapePrint.lean#L17)
- [`Tape.writeRows_spec`](Pilot/PhaseRecovery/TapePrint.lean#L38)
- [`Tape.sendRows_spec`](Pilot/PhaseRecovery/TapeWriter.lean#L13)
- [`Tape.bill_bound`](Pilot/PhaseRecovery/TapeWriter.lean#L27)
- [`Tape.writer_bound`](Pilot/PhaseRecovery/TapeWriter.lean#L33)
- [`Tape.writer_eq`](Pilot/PhaseRecovery/TapeWriter.lean#L61)
- [`Tape.writer_spec`](Pilot/PhaseRecovery/TapeWriter.lean#L77)
- [`Tape.span_input`](Pilot/PhaseRecovery/TapeJoint.lean#L14)
- [`Tape.span_key`](Pilot/PhaseRecovery/TapeJoint.lean#L29)
- [`Tape.mixedOp_spec`](Pilot/PhaseRecovery/TapeJoint.lean#L53)
- [`Tape.input_arithmetic`](Pilot/PhaseRecovery/TapeJoint.lean#L84)
- [`Tape.sortedMasks_perm`](Pilot/PhaseRecovery/TapeCanonical.lean#L10)
- [`Tape.realizedRows`](Pilot/PhaseRecovery/TapeCanonical.lean#L24)
- [`Tape.canonicalRows_spec`](Pilot/PhaseRecovery/TapeCanonical.lean#L36)
- [`Tape.canonicalWriter_bound`](Pilot/PhaseRecovery/TapeCanonical.lean#L66)
- [`Tape.canonicalWriter_eq`](Pilot/PhaseRecovery/TapeCanonical.lean#L94)
- [`Tape.canonicalWriter_spec`](Pilot/PhaseRecovery/TapeCanonical.lean#L110)
- [`Tape.span_step`](Pilot/PhaseRecovery/TapeKeys.lean#L8)
- [`Tape.KeyExpr.runBits_spec`](Pilot/PhaseRecovery/TapeKeys.lean#L71)
- [`Tape.KeyExpr.depth_le_ops`](Pilot/PhaseRecovery/TapeKeys.lean#L109)
- [`Tape.key_span_bound`](Pilot/PhaseRecovery/TapeKeys.lean#L117)
- [`Tape.KeyExpr.compareKeys_spec`](Pilot/PhaseRecovery/TapeKeys.lean#L148)
- [`Tape.KeyExpr.query_spec`](Pilot/PhaseRecovery/TapeQueries.lean#L16)
- [`Tape.KeyExpr.batch_spec`](Pilot/PhaseRecovery/TapeQueries.lean#L54)
- [`Tape.KeyExpr.differences_length`](Pilot/PhaseRecovery/TapeTables.lean#L12)
- [`Tape.KeyExpr.differences_over`](Pilot/PhaseRecovery/TapeTables.lean#L16)
- [`Tape.KeyExpr.differences_image`](Pilot/PhaseRecovery/TapeTables.lean#L23)
- [`Tape.KeyExpr.difference_table`](Pilot/PhaseRecovery/TapeTables.lean#L30)
- [`Tape.KeyExpr.matrixInput_spec`](Pilot/PhaseRecovery/TapeMatrix.lean#L19)
- [`Tape.KeyExpr.counts_length`](Pilot/PhaseRecovery/TapeCells.lean#L20)
- [`Tape.KeyExpr.readCount_exact`](Pilot/PhaseRecovery/TapeCells.lean#L32)
- [`Tape.KeyExpr.flat_at`](Pilot/PhaseRecovery/TapeCells.lean#L58)
- [`Tape.KeyExpr.flat_bound`](Pilot/PhaseRecovery/TapeCells.lean#L78)
- [`Tape.KeyExpr.cell_spec`](Pilot/PhaseRecovery/TapeCells.lean#L105)
- [`Tape.KeyExpr.anchorBit_spec`](Pilot/PhaseRecovery/TapeFlags.lean#L24)
- [`Tape.KeyExpr.flags_spec`](Pilot/PhaseRecovery/TapeFlags.lean#L36)
- [`Tape.KeyExpr.map_indices`](Pilot/PhaseRecovery/TapeFlags.lean#L58)
- [`Tape.KeyExpr.pool_bits`](Pilot/PhaseRecovery/TapeFlags.lean#L67)
- [`Tape.KeyExpr.rows_count`](Pilot/PhaseRecovery/TapeAnchor.lean#L19)
- [`Tape.KeyExpr.poolInput_spec`](Pilot/PhaseRecovery/TapeAnchor.lean#L27)
- [`Tape.KeyExpr.pool_restore`](Pilot/PhaseRecovery/TapeRestore.lean#L8)
- [`Tape.KeyExpr.third_pool_input`](Pilot/PhaseRecovery/TapeRestore.lean#L26)
- [`Tape.KeyExpr.indexPairs_mem`](Pilot/PhaseRecovery/TapeAllPools.lean#L9)
- [`Tape.KeyExpr.indexPairs_length`](Pilot/PhaseRecovery/TapeAllPools.lean#L12)
- [`Tape.KeyExpr.listPools_spec`](Pilot/PhaseRecovery/TapeAllPools.lean#L29)
- [`Tape.KeyExpr.valid_pair`](Pilot/PhaseRecovery/TapeAllPools.lean#L68)
- [`Tape.KeyExpr.allPools_spec`](Pilot/PhaseRecovery/TapeAllPools.lean#L84)
- [`Tape.KeyExpr.allPools_15A`](Pilot/PhaseRecovery/TapeAllPools.lean#L117)
- [`Tape.KeyExpr.screen_row`](Pilot/PhaseRecovery/TapeScreen.lean#L9)
- [`Tape.KeyExpr.pools_transfer`](Pilot/PhaseRecovery/TapeScreen.lean#L21)
- [`Tape.KeyExpr.simultaneous_screen`](Pilot/PhaseRecovery/TapeScreen.lean#L30)
- [`Tape.KeyExpr.simultaneous_small`](Pilot/PhaseRecovery/TapeScreen.lean#L49)
- [`Tape.KeyExpr.allCap_polynomial`](Pilot/PhaseRecovery/TapeScreen.lean#L71)
- [`Tape.KeyExpr.trialRows_eq`](Pilot/PhaseRecovery/TapeRealize.lean#L19)
- [`Tape.KeyExpr.fromRows_eq`](Pilot/PhaseRecovery/TapeRealize.lean#L34)
- [`Tape.KeyExpr.realized_16B`](Pilot/PhaseRecovery/TapeRealize.lean#L43)
- [`Tape.KeyExpr.rate_poly`](Pilot/PhaseRecovery/EnumerationCost.lean#L19)
- [`Tape.KeyExpr.fetch_list_cost`](Pilot/PhaseRecovery/EnumerationCost.lean#L29)
- [`Tape.KeyExpr.compare_cost`](Pilot/PhaseRecovery/EnumerationCost.lean#L37)
- [`LinearPool.all_sweeps_bound`](Pilot/PhaseRecovery/PoolWork.lean#L47)
- [`LinearPool.allAssignments_le`](Pilot/PhaseRecovery/TrialWork.lean#L60)
- [`LinearPool.groupWork_le`](Pilot/PhaseRecovery/CanonicalWork.lean#L60)

</details>

### Theorem 1.3  Lattice threshold

`thm:16A`

- [`lattice_strict`](Pilot/PhaseRecovery/ThresholdMax.lean#L9)
- [`theorem_16A`](Pilot/PhaseRecovery/Lattice.lean#L114)
- [`Uniform.guarantee_iff`](Pilot/PhaseRecovery/UniformExponent.lean#L43)
- [`Uniform.recovery_supremum`](Pilot/PhaseRecovery/UniformExponent.lean#L74)

<details>
<summary>Supporting declarations (30)</summary>

- [`Encoding.dimension_iff`](Pilot/PhaseRecovery/EncodingTransfer.lean#L178)
- [`Clip.clip_16A`](Pilot/PhaseRecovery/ClipNorm.lean#L90)
- [`Littlewood.nested_bound`](Pilot/PhaseRecovery/Littlewood.lean#L79)
- [`Lattice.log_contradiction`](Pilot/PhaseRecovery/Lattice.lean#L52)
- [`Lattice.line`](Pilot/PhaseRecovery/Lattice.lean#L69)
- [`lattice_unique`](Pilot/PhaseRecovery/ThresholdMax.lean#L19)
- [`unique_dimension`](Pilot/PhaseRecovery/ThresholdMax.lean#L37)
- [`unique_upper`](Pilot/PhaseRecovery/ThresholdMax.lean#L51)
- [`unique_supremum`](Pilot/PhaseRecovery/ThresholdMax.lean#L57)
- [`Lattice.promise_scale`](Pilot/PhaseRecovery/GridRecovery.lean#L11)
- [`Lattice.line_recovers`](Pilot/PhaseRecovery/GridRecovery.lean#L52)
- [`Lattice.grid_recovers`](Pilot/PhaseRecovery/GridRecovery.lean#L67)
- [`Lattice.line_work`](Pilot/PhaseRecovery/GridRecovery.lean#L74)
- [`Lattice.grid_cost`](Pilot/PhaseRecovery/GridCost.lean#L14)
- [`Lattice.grid_records`](Pilot/PhaseRecovery/GridCost.lean#L29)
- [`Lattice.grid_16A`](Pilot/PhaseRecovery/GridCost.lean#L37)
- [`Uniform.lift_solvable`](Pilot/PhaseRecovery/UniformExponent.lean#L15)
- [`Uniform.project_solvable`](Pilot/PhaseRecovery/UniformExponent.lean#L26)
- [`Uniform.exponents_eq`](Pilot/PhaseRecovery/UniformExponent.lean#L51)
- [`Uniform.five_halves`](Pilot/PhaseRecovery/UniformExponent.lean#L56)
- [`Uniform.upper_three`](Pilot/PhaseRecovery/UniformExponent.lean#L69)
- [`Tape.binary_recovery`](Pilot/PhaseRecovery/TapeGrid.lean#L15)
- [`Tape.ordered_recovery`](Pilot/PhaseRecovery/TapeInput.lean#L35)
- [`Tape.gridM_spec`](Pilot/PhaseRecovery/TapeCharges.lean#L80)
- [`Tape.gridFromBits_spec`](Pilot/PhaseRecovery/TapeRaw.lean#L92)
- [`Uniform.any_line_solver`](Pilot/PhaseRecovery/RecoverySemantics.lean#L10)
- [`Uniform.any_grid_solver`](Pilot/PhaseRecovery/RecoverySemantics.lean#L25)
- [`Encoding.reduction_witness`](Pilot/PhaseRecovery/TransferCost.lean#L71)
- [`Encoding.forward_bound`](Pilot/PhaseRecovery/TransferCost.lean#L39)
- [`Encoding.reverse_bound`](Pilot/PhaseRecovery/TransferCost.lean#L50)

</details>

### Theorem 1.4  Coherence on the whole Bohr set

`thm:B8`

- [`Coherence.B8_point`](Pilot/PhaseRecovery/FiberPower.lean#L116)
- [`Coherence.B8_volume`](Pilot/PhaseRecovery/FiberPower.lean#L142)
- [`Box.B8_box`](Pilot/PhaseRecovery/Box.lean#L127)
- [`Box.B8_dimension`](Pilot/PhaseRecovery/Dissociated.lean#L69)
- [`Box.eventual_dimension`](Pilot/PhaseRecovery/BoxLimit.lean#L44)

<details>
<summary>Supporting declarations (12)</summary>

- [`mixed_repeated_bound`](Pilot/PhaseRecovery/Mixed.lean#L74)
- [`Moments.sixth_bound`](Pilot/PhaseRecovery/Sixth.lean#L68)
- [`Orbit.B7`](Pilot/PhaseRecovery/Shift.lean#L68)
- [`Coherence.cost_bound`](Pilot/PhaseRecovery/Holder.lean#L39)
- [`Coherence.skew_upper`](Pilot/PhaseRecovery/Skew.lean#L69)
- [`Coherence.skew_lower`](Pilot/PhaseRecovery/FiberPower.lean#L71)
- [`Box.bohr_cover`](Pilot/PhaseRecovery/Box.lean#L78)
- [`Box.signed_span`](Pilot/PhaseRecovery/Dissociated.lean#L13)
- [`Box.rank_epsilon`](Pilot/PhaseRecovery/LogRank.lean#L43)
- [`Box.small_alignment`](Pilot/PhaseRecovery/BoxLimit.lean#L9)
- [`Box.eventual_conditions`](Pilot/PhaseRecovery/BoxLimit.lean#L30)
- [`Box.eventual_B8`](Pilot/PhaseRecovery/BoxLimit.lean#L60)

</details>

### Lemma 2.1  Observable counts

`lem:counts`

- [`pairCollisions_eq_E`](Pilot/PhaseRecovery/PairCollisions.lean#L55)
- [`M_table`](Pilot/PhaseRecovery/Energy.lean#L298)
- [`nE_le_M`](Pilot/PhaseRecovery/Energy.lean#L68)

<details>
<summary>Supporting declarations (8)</summary>

- [`E_table`](Pilot/PhaseRecovery/Energy.lean#L176)
- [`tripleEnergy_table`](Pilot/PhaseRecovery/Energy.lean#L211)
- [`permutation_count`](Pilot/PhaseRecovery/Energy.lean#L247)
- [`tripleEnergy_partition`](Pilot/PhaseRecovery/Energy.lean#L281)
- [`E_congr`](Pilot/PhaseRecovery/Energy.lean#L313)
- [`M_congr`](Pilot/PhaseRecovery/Energy.lean#L316)
- [`Distance.diff_excess_sq`](Pilot/PhaseRecovery/Distance.lean#L56)
- [`Distance.sum_excess_sq`](Pilot/PhaseRecovery/Distance.lean#L92)

</details>

### Lemma 2.2  Anchor excess

`lem:anchors`

- [`ghost_le_H`](Pilot/PhaseRecovery/Observable.lean#L135)
- [`excess_sum_H`](Pilot/PhaseRecovery/Observable.lean#L145)
- [`good_anchors_H`](Pilot/PhaseRecovery/Observable.lean#L160)

<details>
<summary>Supporting declarations (6)</summary>

- [`ghost_bound`](Pilot/PhaseRecovery/Energy.lean#L107)
- [`three_anchor_bound`](Pilot/PhaseRecovery/Anchors.lean#L58)
- [`excess_sum`](Pilot/PhaseRecovery/Anchors.lean#L173)
- [`excess_sum_M`](Pilot/PhaseRecovery/Alignment.lean#L141)
- [`good_anchors`](Pilot/PhaseRecovery/GoodPool.lean#L28)
- [`H₀_exact`](Pilot/PhaseRecovery/Observable.lean#L132)

</details>

### Lemma 2.3  Local distance and global alignment

`lem:align`

- [`local_distance`](Pilot/PhaseRecovery/Distance.lean#L216)
- [`alignment_H`](Pilot/PhaseRecovery/Observable.lean#L150)

<details>
<summary>Supporting declarations (6)</summary>

- [`compare_edges`](Pilot/PhaseRecovery/Anchors.lean#L254)
- [`third_or_ghost`](Pilot/PhaseRecovery/Alignment.lean#L56)
- [`alignment_raw`](Pilot/PhaseRecovery/Alignment.lean#L116)
- [`alignment_two`](Pilot/PhaseRecovery/Alignment.lean#L146)
- [`minimum_rep`](Pilot/PhaseRecovery/Alignment.lean#L132)
- [`three_anchor_alignment`](Pilot/PhaseRecovery/Uniqueness.lean#L88)

</details>

### Lemma 4.1  Linearization and row loss

`lem:rect`

- [`Rectangle.row_loss`](Pilot/PhaseRecovery/RectEnergy.lean#L67)

<details>
<summary>Supporting declarations (6)</summary>

- [`LinearPool.forced_sub`](Pilot/PhaseRecovery/LinearPool.lean#L18)
- [`LinearPool.forced_linear`](Pilot/PhaseRecovery/LinearPool.lean#L52)
- [`LinearPool.unknown_bound`](Pilot/PhaseRecovery/PoolBound.lean#L61)
- [`Rectangle.lower`](Pilot/PhaseRecovery/Rectangles.lean#L49)
- [`Rectangle.drop_degenerate`](Pilot/PhaseRecovery/RectEnergy.lean#L10)
- [`Rectangle.proper_le_E`](Pilot/PhaseRecovery/RectEnergy.lean#L40)

</details>

### Proposition 4.2  Nullity bound

`prop:rank`

- [`LinearPool.prop_4_2`](Pilot/PhaseRecovery/Nullity.lean#L64)

<details>
<summary>Supporting declarations (11)</summary>

- [`LinearPool.column_sum`](Pilot/PhaseRecovery/GramEntries.lean#L23)
- [`LinearPool.diagonal`](Pilot/PhaseRecovery/GramEntries.lean#L52)
- [`LinearPool.off_diagonal`](Pilot/PhaseRecovery/GramEntries.lean#L92)
- [`LinearPool.gram_row`](Pilot/PhaseRecovery/GramEntries.lean#L101)
- [`LinearPool.rank_extension`](Pilot/PhaseRecovery/Frobenius.lean#L12)
- [`LinearPool.frobenius`](Pilot/PhaseRecovery/Frobenius.lean#L39)
- [`LinearPool.nullity_transfer`](Pilot/PhaseRecovery/Frobenius.lean#L84)
- [`LinearPool.nullity_frobenius`](Pilot/PhaseRecovery/Frobenius.lean#L98)
- [`LinearPool.gram_eq`](Pilot/PhaseRecovery/Nullity.lean#L15)
- [`LinearPool.gram_energy`](Pilot/PhaseRecovery/Nullity.lean#L22)
- [`LinearPool.rank_bound`](Pilot/PhaseRecovery/Nullity.lean#L44)

</details>

### Lemma 5.1  Encoding the data

`lem:encode`

- [`Encoding.code_transfer`](Pilot/PhaseRecovery/EncodingTransfer.lean#L164)
- [`Encoding.decode_code`](Pilot/PhaseRecovery/EncodingTransfer.lean#L245)
- [`Encoding.dimension_iff`](Pilot/PhaseRecovery/EncodingTransfer.lean#L178)
- [`Encoding.code_size`](Pilot/PhaseRecovery/EncodingSize.lean#L28)
- [`Bits.hornerBits_spec`](Pilot/PhaseRecovery/BitHorner.lean#L20)

<details>
<summary>Supporting declarations (46)</summary>

- [`Encoding.code_kernel`](Pilot/PhaseRecovery/Encoding.lean#L30)
- [`Encoding.code_sum_zero`](Pilot/PhaseRecovery/Encoding.lean#L56)
- [`Encoding.code_table`](Pilot/PhaseRecovery/EncodingTransfer.lean#L269)
- [`Encoding.decode_axis`](Pilot/PhaseRecovery/EncodingTransfer.lean#L253)
- [`Encoding.code_magnitude`](Pilot/PhaseRecovery/EncodingSize.lean#L7)
- [`Encoding.code_bit_budget`](Pilot/PhaseRecovery/EncodingSize.lean#L19)
- [`Encoding.horner_eq`](Pilot/PhaseRecovery/Horner.lean#L20)
- [`Encoding.product_width`](Pilot/PhaseRecovery/Horner.lean#L32)
- [`Encoding.step_width`](Pilot/PhaseRecovery/Horner.lean#L40)
- [`Encoding.encode_table_cost`](Pilot/PhaseRecovery/Horner.lean#L73)
- [`Encoding.rekey_table`](Pilot/PhaseRecovery/SparseReduction.lean#L12)
- [`Encoding.transfer_recovery`](Pilot/PhaseRecovery/SparseReduction.lean#L64)
- [`Encoding.to_lattice`](Pilot/PhaseRecovery/SparseReduction.lean#L78)
- [`Encoding.to_line`](Pilot/PhaseRecovery/SparseReduction.lean#L83)
- [`Encoding.encoded_length`](Pilot/PhaseRecovery/ReductionSize.lean#L51)
- [`Encoding.encoded_charge`](Pilot/PhaseRecovery/ReductionSize.lean#L65)
- [`Encoding.axis_length`](Pilot/PhaseRecovery/ReductionSize.lean#L72)
- [`Encoding.forward_bound`](Pilot/PhaseRecovery/TransferCost.lean#L39)
- [`Encoding.reverse_bound`](Pilot/PhaseRecovery/TransferCost.lean#L50)
- [`Encoding.size_decode`](Pilot/PhaseRecovery/TransferCost.lean#L63)
- [`Encoding.reduction_witness`](Pilot/PhaseRecovery/TransferCost.lean#L71)
- [`Bits.bit_table`](Pilot/PhaseRecovery/BitHorner.lean#L54)
- [`Uniform.run_bound`](Pilot/PhaseRecovery/Controller.lean#L34)
- [`Tape.unframe_append`](Pilot/PhaseRecovery/TapeRead.lean#L16)
- [`Tape.getNat_append`](Pilot/PhaseRecovery/TapeRead.lean#L32)
- [`Tape.getInt_append`](Pilot/PhaseRecovery/TapeRead.lean#L45)
- [`Tape.getVector_append`](Pilot/PhaseRecovery/TapeRead.lean#L66)
- [`Tape.load_dump`](Pilot/PhaseRecovery/TapeRows.lean#L67)
- [`Tape.load_iff`](Pilot/PhaseRecovery/TapeRows.lean#L99)
- [`Tape.load_keys`](Pilot/PhaseRecovery/TapeRows.lean#L110)
- [`Tape.dump_load`](Pilot/PhaseRecovery/TapeLookup.lean#L75)
- [`Tape.key_count`](Pilot/PhaseRecovery/TapeSize.lean#L9)
- [`Tape.grid_input`](Pilot/PhaseRecovery/TapeSize.lean#L35)
- [`Tape.line_input`](Pilot/PhaseRecovery/TapeSize.lean#L42)
- [`Tape.unframeM_append`](Pilot/PhaseRecovery/TapeMeter.lean#L15)
- [`Tape.natural_meter`](Pilot/PhaseRecovery/TapeMeter.lean#L28)
- [`Tape.integer_meter`](Pilot/PhaseRecovery/TapeMeter.lean#L39)
- [`Tape.vector_meter`](Pilot/PhaseRecovery/TapeMeter.lean#L54)
- [`Tape.row_meter`](Pilot/PhaseRecovery/TapeMeter.lean#L74)
- [`Tape.parseM_dump`](Pilot/PhaseRecovery/TapeMeter.lean#L87)
- [`Tape.loadM_tape`](Pilot/PhaseRecovery/TapeMeter.lean#L107)
- [`Tape.rows_length_le`](Pilot/PhaseRecovery/TapeRaw.lean#L41)
- [`Tape.splitAux_exact`](Pilot/PhaseRecovery/TapeRaw.lean#L21)
- [`Tape.splitRows_exact`](Pilot/PhaseRecovery/TapeRaw.lean#L50)
- [`Uniform.any_line_solver`](Pilot/PhaseRecovery/RecoverySemantics.lean#L10)
- [`Uniform.any_grid_solver`](Pilot/PhaseRecovery/RecoverySemantics.lean#L25)

</details>

### Lemma 5.2  Truncation

`lem:clip`

- [`GridClip.truncation`](Pilot/PhaseRecovery/GridClip.lean#L306)
- [`Torus.square_approx`](Pilot/PhaseRecovery/Torus.lean#L179)

<details>
<summary>Supporting declarations (15)</summary>

- [`mixed_sum_energy`](Pilot/PhaseRecovery/MixedSum.lean#L37)
- [`clip_square_bounds`](Pilot/PhaseRecovery/MixedSum.lean#L109)
- [`Clip.coeff_identity`](Pilot/PhaseRecovery/Clip.lean#L40)
- [`Clip.pointwise`](Pilot/PhaseRecovery/Clip.lean#L98)
- [`Clip.U_l2`](Pilot/PhaseRecovery/ClipFourier.lean#L73)
- [`Clip.V_formula`](Pilot/PhaseRecovery/ClipFourier.lean#L127)
- [`Clip.V_bounds`](Pilot/PhaseRecovery/ClipNorm.lean#L68)
- [`Torus.parseval`](Pilot/PhaseRecovery/Torus.lean#L54)
- [`Torus.convolution`](Pilot/PhaseRecovery/Torus.lean#L60)
- [`Torus.square_l1`](Pilot/PhaseRecovery/Torus.lean#L107)
- [`Clip.clip_16A`](Pilot/PhaseRecovery/ClipNorm.lean#L90)
- [`GridClip.char_integral`](Pilot/PhaseRecovery/GridClip.lean#L17)
- [`GridClip.parseval`](Pilot/PhaseRecovery/GridClip.lean#L49)
- [`GridClip.V_formula`](Pilot/PhaseRecovery/GridClip.lean#L220)
- [`GridClip.V_bounds`](Pilot/PhaseRecovery/GridClip.lean#L284)

</details>

### Lemma 5.3  Initial segments

`lem:littlewood`

- [`Littlewood.nested_bound`](Pilot/PhaseRecovery/Littlewood.lean#L79)

<details>
<summary>Supporting declarations (11)</summary>

- [`Fejer.mass`](Pilot/PhaseRecovery/Fejer.lean#L23)
- [`Fejer.away`](Pilot/PhaseRecovery/Fejer.lean#L41)
- [`Fejer.uniform`](Pilot/PhaseRecovery/Fejer.lean#L91)
- [`Fejer.smooth_eq`](Pilot/PhaseRecovery/FejerSpan.lean#L28)
- [`Fejer.span_approx`](Pilot/PhaseRecovery/FejerSpan.lean#L50)
- [`Littlewood.Lower.exp_error`](Pilot/PhaseRecovery/Lower.lean#L130)
- [`Littlewood.exp_diff_bound`](Pilot/PhaseRecovery/Majorant.lean#L11)
- [`Littlewood.majorant`](Pilot/PhaseRecovery/Majorant.lean#L80)
- [`Littlewood.block_gain`](Pilot/PhaseRecovery/Block.lean#L101)
- [`Littlewood.test`](Pilot/PhaseRecovery/Littlewood.lean#L47)
- [`Littlewood.littlewood`](Pilot/PhaseRecovery/Littlewood.lean#L95)

</details>

### Theorem 6.1  Cubic upper bound and the cost of a direct sum

`thm:upper`

- [`Direct.sharp_44`](Pilot/PhaseRecovery/SharpLimit.lean#L13)
- [`Direct.sharp_30`](Pilot/PhaseRecovery/SharpLimit.lean#L35)
- [`Blocks.family_47`](Pilot/PhaseRecovery/BlockFamilies.lean#L31)
- [`Blocks.limit_47`](Pilot/PhaseRecovery/BlockLimit.lean#L39)
- [`Blocks.family_50`](Pilot/PhaseRecovery/BlockFamilies.lean#L21)
- [`Blocks.limit_50`](Pilot/PhaseRecovery/BlockLimit.lean#L34)

<details>
<summary>Supporting declarations (37)</summary>

- [`Direct.homometric`](Pilot/PhaseRecovery/Direct.lean#L85)
- [`Direct.product_lower`](Pilot/PhaseRecovery/DirectEnergy.lean#L71)
- [`Direct.eventual_44`](Pilot/PhaseRecovery/DirectLower.lean#L53)
- [`Direct.eventual_30`](Pilot/PhaseRecovery/DirectLower.lean#L63)
- [`Direct.cancel_left`](Pilot/PhaseRecovery/DirectCancel.lean#L23)
- [`Direct.nonsymmetric`](Pilot/PhaseRecovery/DirectCancel.lean#L82)
- [`Direct.energy_split`](Pilot/PhaseRecovery/DirectSplit.lean#L35)
- [`Direct.label_bound`](Pilot/PhaseRecovery/IntegerLabels.lean#L25)
- [`Direct.mark_perm`](Pilot/PhaseRecovery/IntegerLabels.lean#L82)
- [`Direct.scaled_zero`](Pilot/PhaseRecovery/Sidon.lean#L42)
- [`Direct.exact_family`](Pilot/PhaseRecovery/Sharp.lean#L8)
- [`Direct.attain_44`](Pilot/PhaseRecovery/Sharp.lean#L36)
- [`Direct.attain_30`](Pilot/PhaseRecovery/Sharp.lean#L46)
- [`Blocks.cross_table`](Pilot/PhaseRecovery/BlockTables.lean#L32)
- [`Blocks.homometric`](Pilot/PhaseRecovery/BlockUnion.lean#L70)
- [`Blocks.coordinate_bound`](Pilot/PhaseRecovery/BlockUnion.lean#L75)
- [`Blocks.inequivalent`](Pilot/PhaseRecovery/BlockEndpoints.lean#L41)
- [`Blocks.kind_sum`](Pilot/PhaseRecovery/BlockEndpoints.lean#L72)
- [`Blocks.examples`](Pilot/PhaseRecovery/BlockEndpoints.lean#L94)
- [`Blocks.high_orbit`](Pilot/PhaseRecovery/BlockSlice.lean#L48)
- [`Blocks.separated`](Pilot/PhaseRecovery/BlockSlice.lean#L64)
- [`Blocks.slice`](Pilot/PhaseRecovery/BlockSlice.lean#L76)
- [`Blocks.orbit_formula`](Pilot/PhaseRecovery/BlockSlice.lean#L122)
- [`Blocks.weighted_point`](Pilot/PhaseRecovery/BlockWeights.lean#L29)
- [`Blocks.weighted_total`](Pilot/PhaseRecovery/BlockWeights.lean#L58)
- [`Blocks.full_count`](Pilot/PhaseRecovery/BlockWeights.lean#L66)
- [`Blocks.raw_triple`](Pilot/PhaseRecovery/TripleFormula.lean#L11)
- [`Blocks.M_50`](Pilot/PhaseRecovery/TripleFormula.lean#L34)
- [`Blocks.M_47`](Pilot/PhaseRecovery/TripleFormula.lean#L43)
- [`Blocks.E_partition`](Pilot/PhaseRecovery/PairSlice.lean#L17)
- [`Blocks.orbit_two`](Pilot/PhaseRecovery/PairSlice.lean#L78)
- [`Blocks.full_pair`](Pilot/PhaseRecovery/PairSlice.lean#L115)
- [`Blocks.raw_pair`](Pilot/PhaseRecovery/PairFormula.lean#L17)
- [`Blocks.E_50`](Pilot/PhaseRecovery/PairFormula.lean#L28)
- [`Blocks.E_47`](Pilot/PhaseRecovery/PairFormula.lean#L36)
- [`Blocks.diameter_bound`](Pilot/PhaseRecovery/BlockFamilies.lean#L6)
- [`Blocks.cubic_obstruction`](Pilot/PhaseRecovery/BlockLimit.lean#L44)

</details>

### Lemma 7.1  Variation along rational orbits

`lem:B7`

- [`Orbit.B7`](Pilot/PhaseRecovery/Shift.lean#L68)

<details>
<summary>Supporting declarations (11)</summary>

- [`Orbit.short_sample`](Pilot/PhaseRecovery/Residues.lean#L53)
- [`Orbit.radius_eq`](Pilot/PhaseRecovery/Residues.lean#L42)
- [`Orbit.sampled_factor`](Pilot/PhaseRecovery/Blaschke.lean#L74)
- [`Orbit.poisson_mean`](Pilot/PhaseRecovery/Poisson.lean#L52)
- [`Orbit.blaschke_variation`](Pilot/PhaseRecovery/Variation.lean#L96)
- [`Orbit.ratio_variation`](Pilot/PhaseRecovery/ProductVariation.lean#L59)
- [`Orbit.orbit_square`](Pilot/PhaseRecovery/OrbitSquare.lean#L56)
- [`Orbit.finite_zero`](Pilot/PhaseRecovery/Zeros.lean#L22)
- [`Orbit.ae_orbit`](Pilot/PhaseRecovery/Zeros.lean#L59)
- [`Orbit.rational_shift`](Pilot/PhaseRecovery/Shift.lean#L29)
- [`Orbit.continuous_shift`](Pilot/PhaseRecovery/Shift.lean#L51)

</details>

### Theorem 8.1  Energy and expansion

`thm:16D`

- [`Expansion.energy_16D`](Pilot/PhaseRecovery/SupportEnergy.lean#L74)
- [`Expansion.filter_16D`](Pilot/PhaseRecovery/FilterKernel.lean#L97)
- [`Expansion.shift_16D`](Pilot/PhaseRecovery/SymmetricShifts.lean#L135)

<details>
<summary>Supporting declarations (14)</summary>

- [`Expansion.size_W`](Pilot/PhaseRecovery/Compression.lean#L10)
- [`Expansion.square_entry`](Pilot/PhaseRecovery/Compression.lean#L28)
- [`Expansion.row_bound`](Pilot/PhaseRecovery/Compression.lean#L40)
- [`Expansion.norm_bound`](Pilot/PhaseRecovery/Compression.lean#L58)
- [`Expansion.kernel_bound`](Pilot/PhaseRecovery/Compression.lean#L73)
- [`Expansion.mixed_identity`](Pilot/PhaseRecovery/SupportEnergy.lean#L28)
- [`Expansion.local_mass`](Pilot/PhaseRecovery/SupportEnergy.lean#L53)
- [`Expansion.U_support`](Pilot/PhaseRecovery/FilterKernel.lean#L15)
- [`Expansion.multiply_sum`](Pilot/PhaseRecovery/FilterKernel.lean#L34)
- [`Expansion.kernel_multiply`](Pilot/PhaseRecovery/FilterKernel.lean#L66)
- [`Expansion.product_mem`](Pilot/PhaseRecovery/FilterKernel.lean#L83)
- [`Expansion.orbit_card`](Pilot/PhaseRecovery/SymmetricShifts.lean#L10)
- [`Expansion.masks_independent`](Pilot/PhaseRecovery/SymmetricShifts.lean#L74)
- [`Expansion.shift_dimension`](Pilot/PhaseRecovery/SymmetricShifts.lean#L99)

</details>

### Theorem 8.2  Mixing across a cut

`thm:16F`

- [`Cut.theorem_16F`](Pilot/PhaseRecovery/Mixing.lean#L80)

<details>
<summary>Supporting declarations (48)</summary>

- [`Expansion.mixed_identity`](Pilot/PhaseRecovery/SupportEnergy.lean#L28)
- [`Cut.row_tensor`](Pilot/PhaseRecovery/CutTensor.lean#L22)
- [`Cut.left_tensor`](Pilot/PhaseRecovery/CutTensor.lean#L27)
- [`Cut.right_tensor`](Pilot/PhaseRecovery/CutTensor.lean#L30)
- [`Cut.frob_tensor`](Pilot/PhaseRecovery/CutTensor.lean#L33)
- [`Cut.tensor_factor`](Pilot/PhaseRecovery/CutTensor.lean#L42)
- [`Cut.tensor_four`](Pilot/PhaseRecovery/CutTensor.lean#L52)
- [`Cut.trace_frob`](Pilot/PhaseRecovery/CutTrace.lean#L22)
- [`Cut.trace_project`](Pilot/PhaseRecovery/CutTrace.lean#L30)
- [`Cut.contract_sq`](Pilot/PhaseRecovery/CutTrace.lean#L35)
- [`Cut.residual_sq`](Pilot/PhaseRecovery/CutTrace.lean#L47)
- [`Cut.gram_basis`](Pilot/PhaseRecovery/CutSpectrum.lean#L9)
- [`Cut.gram_quad`](Pilot/PhaseRecovery/CutSpectrum.lean#L34)
- [`Cut.diagonal_bound`](Pilot/PhaseRecovery/CutSpectrum.lean#L39)
- [`Cut.spectral_cut`](Pilot/PhaseRecovery/CutSpectrum.lean#L56)
- [`Cut.truncate`](Pilot/PhaseRecovery/CutSpectrum.lean#L116)
- [`Cut.column_projection`](Pilot/PhaseRecovery/CutSpectrum.lean#L138)
- [`Cut.trace_approx`](Pilot/PhaseRecovery/CutUpper.lean#L28)
- [`Cut.pair_approx`](Pilot/PhaseRecovery/CutUpper.lean#L70)
- [`Cut.trace_four`](Pilot/PhaseRecovery/CutUpper.lean#L105)
- [`Cut.trace_two`](Pilot/PhaseRecovery/CutUpper.lean#L127)
- [`Cut.conv_factor`](Pilot/PhaseRecovery/CutFactor.lean#L80)
- [`Cut.middle_sq`](Pilot/PhaseRecovery/CutFactor.lean#L108)
- [`Cut.columns_sq`](Pilot/PhaseRecovery/CutFactor.lean#L125)
- [`Cut.subst_factor`](Pilot/PhaseRecovery/CutFactor.lean#L144)
- [`Cut.trace_subst`](Pilot/PhaseRecovery/CutFactor.lean#L160)
- [`Cut.gram_op`](Pilot/PhaseRecovery/CutGram.lean#L9)
- [`Cut.row_gram`](Pilot/PhaseRecovery/CutGram.lean#L92)
- [`Cut.local_part`](Pilot/PhaseRecovery/CutGram.lean#L140)
- [`Cut.local_error`](Pilot/PhaseRecovery/CutLocal.lean#L37)
- [`Cut.first_large`](Pilot/PhaseRecovery/CutLocal.lean#L108)
- [`Cut.load_sum`](Pilot/PhaseRecovery/CutError.lean#L35)
- [`Cut.radius_sq`](Pilot/PhaseRecovery/CutError.lean#L58)
- [`Cut.error_sq`](Pilot/PhaseRecovery/CutError.lean#L89)
- [`Cut.exact_subst`](Pilot/PhaseRecovery/CutError.lean#L112)
- [`Cut.subst_error`](Pilot/PhaseRecovery/CutSubst.lean#L93)
- [`Cut.paired_error`](Pilot/PhaseRecovery/CutPeak.lean#L24)
- [`Cut.matrix_peak`](Pilot/PhaseRecovery/CutPeak.lean#L48)
- [`Cut.orig_bound`](Pilot/PhaseRecovery/CutPeak.lean#L91)
- [`Cut.peak_subst`](Pilot/PhaseRecovery/CutFinite.lean#L26)
- [`Cut.cut_finite`](Pilot/PhaseRecovery/CutFinite.lean#L65)
- [`Cut.scale_errors`](Pilot/PhaseRecovery/CutScale.lean#L43)
- [`Cut.trace_incompatible`](Pilot/PhaseRecovery/CutScale.lean#L115)
- [`Cut.scale_contradiction`](Pilot/PhaseRecovery/CutScale.lean#L145)
- [`Cut.size_scale`](Pilot/PhaseRecovery/CutWindow.lean#L10)
- [`Cut.scale_window`](Pilot/PhaseRecovery/CutWindow.lean#L44)
- [`Cut.cut_parameters`](Pilot/PhaseRecovery/Mixing.lean#L12)
- [`Cut.mixing`](Pilot/PhaseRecovery/Mixing.lean#L59)

</details>

### Theorem 9.1  One-sided estimates

`thm:A3`

- [`Outer.exact_factor`](Pilot/PhaseRecovery/DiskPair.lean#L32)
- [`Level.analytic_A3`](Pilot/PhaseRecovery/DiskPair.lean#L132)

<details>
<summary>Supporting declarations (31)</summary>

- [`Outer.mean_exp`](Pilot/PhaseRecovery/Outer.lean#L18)
- [`Outer.real_bessel`](Pilot/PhaseRecovery/Outer.lean#L57)
- [`Outer.outer_aux`](Pilot/PhaseRecovery/Outer.lean#L89)
- [`Outer.factor`](Pilot/PhaseRecovery/Outer.lean#L138)
- [`Level.pointwise_real`](Pilot/PhaseRecovery/RealLevel.lean#L80)
- [`Level.tails_real`](Pilot/PhaseRecovery/RealLevel.lean#L106)
- [`Level.level_formula`](Pilot/PhaseRecovery/RealLevel.lean#L143)
- [`Level.multiplier`](Pilot/PhaseRecovery/RealLevel.lean#L151)
- [`Level.common_factor`](Pilot/PhaseRecovery/Endpoints.lean#L43)
- [`Level.common_pair`](Pilot/PhaseRecovery/Endpoints.lean#L100)
- [`Level.val_out`](Pilot/PhaseRecovery/TailBounds.lean#L18)
- [`Level.tail_mem`](Pilot/PhaseRecovery/TailBounds.lean#L29)
- [`Level.energy_side`](Pilot/PhaseRecovery/TailBounds.lean#L66)
- [`Level.card_side`](Pilot/PhaseRecovery/TailBounds.lean#L81)
- [`Level.theorem_A3`](Pilot/PhaseRecovery/TailBounds.lean#L105)
- [`Outer.circle_interval`](Pilot/PhaseRecovery/PeriodicDecay.lean#L16)
- [`Outer.smooth_step`](Pilot/PhaseRecovery/PeriodicDecay.lean#L21)
- [`Outer.smooth_summable`](Pilot/PhaseRecovery/PeriodicDecay.lean#L34)
- [`Outer.logProfile_summable`](Pilot/PhaseRecovery/PeriodicDecay.lean#L74)
- [`Outer.disk_analytic`](Pilot/PhaseRecovery/OuterAnalytic.lean#L36)
- [`Outer.disk_zero`](Pilot/PhaseRecovery/OuterAnalytic.lean#L41)
- [`Outer.disk_ne`](Pilot/PhaseRecovery/OuterAnalytic.lean#L44)
- [`Outer.half_real`](Pilot/PhaseRecovery/OuterAnalytic.lean#L74)
- [`Outer.exact_boundary`](Pilot/PhaseRecovery/OuterAnalytic.lean#L85)
- [`Outer.exponential_series`](Pilot/PhaseRecovery/PowerExpansion.lean#L70)
- [`Outer.even_coeff`](Pilot/PhaseRecovery/RealExpansion.lean#L17)
- [`Outer.poly_expansion`](Pilot/PhaseRecovery/RealExpansion.lean#L61)
- [`Outer.trace_energy`](Pilot/PhaseRecovery/TraceEnergy.lean#L61)
- [`Outer.series_moment`](Pilot/PhaseRecovery/DiskPair.lean#L10)
- [`Level.analytic_factor`](Pilot/PhaseRecovery/DiskPair.lean#L69)
- [`Level.disk_pair`](Pilot/PhaseRecovery/DiskPair.lean#L106)

</details>

### Theorem 9.2  Multiplicity windows

`thm:A4`

- [`Level.mass_lower`](Pilot/PhaseRecovery/TailMass.lean#L78)
- [`Level.theorem_A4`](Pilot/PhaseRecovery/Dyadic.lean#L72)
- [`Level.theorem_A4_dyadic`](Pilot/PhaseRecovery/Dyadic.lean#L59)

<details>
<summary>Supporting declarations (10)</summary>

- [`Level.total_bill`](Pilot/PhaseRecovery/WindowCount.lean#L46)
- [`Level.mem_diffWindow`](Pilot/PhaseRecovery/WindowCount.lean#L28)
- [`Level.mem_sumWindow`](Pilot/PhaseRecovery/WindowCount.lean#L37)
- [`Level.window_bound`](Pilot/PhaseRecovery/WindowCount.lean#L104)
- [`Level.dyadic_mass`](Pilot/PhaseRecovery/WindowCount.lean#L143)
- [`Level.abs_mass`](Pilot/PhaseRecovery/TailMass.lean#L20)
- [`Level.tail_cross`](Pilot/PhaseRecovery/TailMass.lean#L47)
- [`Level.theorem_A4_window`](Pilot/PhaseRecovery/TailMass.lean#L91)
- [`Level.total_cross`](Pilot/PhaseRecovery/Dyadic.lean#L13)
- [`Level.dyadic_lower`](Pilot/PhaseRecovery/Dyadic.lean#L35)

</details>

### Lemma 10.1  Squares modulo four

`lem:B1`

- [`Laurent.theorem_B1`](Pilot/PhaseRecovery/CollisionMass.lean#L76)

<details>
<summary>Supporting declarations (6)</summary>

- [`Laurent.mass_cross`](Pilot/PhaseRecovery/Laurent.lean#L175)
- [`Laurent.square_weight`](Pilot/PhaseRecovery/PowerWeight.lean#L31)
- [`Laurent.square_product`](Pilot/PhaseRecovery/Modular.lean#L65)
- [`Laurent.binary_square`](Pilot/PhaseRecovery/Binary.lean#L32)
- [`Laurent.pair_rows`](Pilot/PhaseRecovery/CollisionMass.lean#L35)
- [`Laurent.square_lower`](Pilot/PhaseRecovery/CollisionMass.lean#L65)

</details>

### Theorem 10.2  Cubes modulo nine

`thm:B3`

- [`Laurent.theorem_B3_product`](Pilot/PhaseRecovery/Modular.lean#L109)
- [`Laurent.theorem_B3`](Pilot/PhaseRecovery/CollisionMass.lean#L95)
- [`Laurent.mass18`](Pilot/PhaseRecovery/Binary.lean#L73)

<details>
<summary>Supporting declarations (5)</summary>

- [`Laurent.cube_weight`](Pilot/PhaseRecovery/PowerWeight.lean#L62)
- [`Laurent.cube_product`](Pilot/PhaseRecovery/Modular.lean#L89)
- [`Laurent.binary_factors`](Pilot/PhaseRecovery/CollisionMass.lean#L84)
- [`Laurent.triple_rows`](Pilot/PhaseRecovery/CollisionMass.lean#L46)
- [`Laurent.cube_lower`](Pilot/PhaseRecovery/CollisionMass.lean#L71)

</details>

### Proposition 10.3  Individual factors of a homometric pair

`prop:B2`

- [`Laurent.theorem_B2`](Pilot/PhaseRecovery/FactorBound.lean#L118)
- [`Laurent.theorem_B2_min`](Pilot/PhaseRecovery/FactorBound.lean#L138)

<details>
<summary>Supporting declarations (10)</summary>

- [`Laurent.survives_mul`](Pilot/PhaseRecovery/ModSupport.lean#L18)
- [`Laurent.different_at`](Pilot/PhaseRecovery/ModSupport.lean#L44)
- [`Laurent.isolate`](Pilot/PhaseRecovery/ModSupport.lean#L63)
- [`Laurent.diff_count`](Pilot/PhaseRecovery/ModSupport.lean#L92)
- [`Laurent.hits_diff`](Pilot/PhaseRecovery/FactorCover.lean#L45)
- [`Laurent.hits_sum`](Pilot/PhaseRecovery/FactorCover.lean#L60)
- [`Laurent.common_cover`](Pilot/PhaseRecovery/FactorCover.lean#L71)
- [`Laurent.reverse_cover`](Pilot/PhaseRecovery/FactorCover.lean#L87)
- [`Laurent.factor_align`](Pilot/PhaseRecovery/FactorBound.lean#L49)
- [`Laurent.factor_table`](Pilot/PhaseRecovery/FactorBound.lean#L69)

</details>

### Theorem 10.4  Negative sixth moment

`thm:B4`

- [`Laurent.theorem_B4`](Pilot/PhaseRecovery/Binary.lean#L61)

<details>
<summary>Supporting declarations (11)</summary>

- [`NegativeMoment.sum_coeff`](Pilot/PhaseRecovery/NegativeMoment.lean#L27)
- [`NegativeMoment.sum_coeff_sq`](Pilot/PhaseRecovery/NegativeMoment.lean#L34)
- [`NegativeMoment.moment_bound`](Pilot/PhaseRecovery/NegativeMoment.lean#L53)
- [`NegativeMoment.negative_sixth`](Pilot/PhaseRecovery/NegativeMoment.lean#L87)
- [`Laurent.cost3_add`](Pilot/PhaseRecovery/Valuation.lean#L39)
- [`Laurent.inv_le_cost3`](Pilot/PhaseRecovery/Valuation.lean#L61)
- [`Laurent.cost3_cube`](Pilot/PhaseRecovery/Valuation.lean#L74)
- [`Laurent.theorem_B4_product`](Pilot/PhaseRecovery/Valuation.lean#L96)
- [`Laurent.omega_eq`](Pilot/PhaseRecovery/Binary.lean#L49)
- [`Laurent.binary_cube`](Pilot/PhaseRecovery/Binary.lean#L37)
- [`Laurent.negSix_binary`](Pilot/PhaseRecovery/Binary.lean#L46)

</details>

### Corollary 10.5  Sparse nonreciprocal factors

`cor:smyth`

- [`Laurent.smyth_lower`](Pilot/PhaseRecovery/SmythProof.lean#L67)
- [`Laurent.sparse_five`](Pilot/PhaseRecovery/SmythConsequences.lean#L16)
- [`Laurent.sparse_five_eventual`](Pilot/PhaseRecovery/SmythConsequences.lean#L8)

<details>
<summary>Supporting declarations (37)</summary>

- [`Laurent.wave_mul`](Pilot/PhaseRecovery/Mahler.lean#L15)
- [`Laurent.wave_binary`](Pilot/PhaseRecovery/Mahler.lean#L47)
- [`Laurent.wave_ae`](Pilot/PhaseRecovery/Mahler.lean#L53)
- [`Laurent.log_integrable`](Pilot/PhaseRecovery/Mahler.lean#L60)
- [`Laurent.log_binary_bound`](Pilot/PhaseRecovery/Mahler.lean#L65)
- [`Laurent.factor_log_sum`](Pilot/PhaseRecovery/Mahler.lean#L92)
- [`Laurent.smyth_count`](Pilot/PhaseRecovery/Mahler.lean#L107)
- [`Laurent.bZero_lt`](Pilot/PhaseRecovery/Sparse.lean#L13)
- [`Laurent.moment_solve`](Pilot/PhaseRecovery/Sparse.lean#L56)
- [`Laurent.cor_smyth_sparse`](Pilot/PhaseRecovery/Sparse.lean#L75)
- [`Laurent.cor_smyth_mod`](Pilot/PhaseRecovery/Sparse.lean#L84)
- [`Laurent.beta_gap`](Pilot/PhaseRecovery/SparseLimit.lean#L8)
- [`Laurent.mod_error`](Pilot/PhaseRecovery/SparseLimit.lean#L13)
- [`Laurent.sparse_growth`](Pilot/PhaseRecovery/SparseLimit.lean#L48)
- [`Laurent.cor_smyth_eventual`](Pilot/PhaseRecovery/SparseLimit.lean#L58)
- [`Laurent.log_wave_integrable`](Pilot/PhaseRecovery/MahlerLimit.lean#L64)
- [`Laurent.smoothMass_limit`](Pilot/PhaseRecovery/MahlerLimit.lean#L73)
- [`Laurent.leading_le_mahler`](Pilot/PhaseRecovery/MahlerLimit.lean#L82)
- [`Laurent.trailing_le_mahler`](Pilot/PhaseRecovery/UnitEnds.lean#L23)
- [`Laurent.unit_ends`](Pilot/PhaseRecovery/UnitEnds.lean#L68)
- [`Laurent.integer_gap`](Pilot/PhaseRecovery/Probe.lean#L28)
- [`Laurent.probe_two`](Pilot/PhaseRecovery/Probe.lean#L102)
- [`Laurent.weak_mahler_sq`](Pilot/PhaseRecovery/WeakMahler.lean#L46)
- [`Laurent.weak_mahler`](Pilot/PhaseRecovery/WeakMahler.lean#L56)
- [`Laurent.sparse_four_eventual`](Pilot/PhaseRecovery/WeakMahler.lean#L90)
- [`Laurent.mod_four_eventual`](Pilot/PhaseRecovery/ModFour.lean#L72)
- [`Laurent.square_test`](Pilot/PhaseRecovery/SquareTest.lean#L24)
- [`Laurent.first_test`](Pilot/PhaseRecovery/SquareTest.lean#L70)
- [`Laurent.second_test`](Pilot/PhaseRecovery/SquareTest.lean#L82)
- [`Laurent.four_test`](Pilot/PhaseRecovery/FourTest.lean#L12)
- [`Laurent.four_certificate`](Pilot/PhaseRecovery/FourTest.lean#L64)
- [`Laurent.three_certificate`](Pilot/PhaseRecovery/ThreeTest.lean#L49)
- [`Laurent.first_discrepancy`](Pilot/PhaseRecovery/IntegerSeries.lean#L45)
- [`Laurent.second_discrepancy`](Pilot/PhaseRecovery/IntegerSeries.lean#L93)
- [`Laurent.smyth_regular`](Pilot/PhaseRecovery/SmythProof.lean#L37)
- [`Laurent.exists_plastic`](Pilot/PhaseRecovery/SmythProof.lean#L79)
- [`Laurent.mod_five`](Pilot/PhaseRecovery/SmythConsequences.lean#L24)

</details>

### Theorem 10.6  Two differences

`thm:B5`

- [`Laurent.theorem_B5`](Pilot/PhaseRecovery/DifferenceFilter.lean#L77)
- [`Laurent.eventual_B5`](Pilot/PhaseRecovery/FilterLimit.lean#L116)

<details>
<summary>Supporting declarations (12)</summary>

- [`Laurent.few_repeats`](Pilot/PhaseRecovery/TwoSteps.lean#L15)
- [`Laurent.rem6_en`](Pilot/PhaseRecovery/TwoSteps.lean#L37)
- [`Laurent.two_en`](Pilot/PhaseRecovery/TwoSteps.lean#L87)
- [`Laurent.two_cube`](Pilot/PhaseRecovery/TwoSteps.lean#L106)
- [`Laurent.two_mod`](Pilot/PhaseRecovery/TwoSteps.lean#L137)
- [`Laurent.two_thin`](Pilot/PhaseRecovery/TwoSteps.lean#L159)
- [`Laurent.en_triangle`](Pilot/PhaseRecovery/DifferenceFilter.lean#L8)
- [`Laurent.two_lower`](Pilot/PhaseRecovery/DifferenceFilter.lean#L51)
- [`Laurent.two_upper`](Pilot/PhaseRecovery/DifferenceFilter.lean#L27)
- [`Laurent.Lstar_bound`](Pilot/PhaseRecovery/FilterLimit.lean#L9)
- [`Laurent.Lstar_small`](Pilot/PhaseRecovery/FilterLimit.lean#L25)
- [`Laurent.two_scale`](Pilot/PhaseRecovery/FilterLimit.lean#L82)

</details>

### Theorem 10.7  Integer filters

`thm:B6`

- [`Laurent.theorem_B6`](Pilot/PhaseRecovery/IntegerFilter.lean#L128)
- [`Laurent.eventual_B6`](Pilot/PhaseRecovery/FilterLimit.lean#L130)
- [`Laurent.remainder_five`](Pilot/PhaseRecovery/SmythConsequences.lean#L32)

<details>
<summary>Supporting declarations (16)</summary>

- [`Laurent.corr_cs`](Pilot/PhaseRecovery/FilterNorm.lean#L65)
- [`Laurent.weighted_jensen`](Pilot/PhaseRecovery/FilterNorm.lean#L86)
- [`Laurent.unweighted_jensen`](Pilot/PhaseRecovery/FilterNorm.lean#L101)
- [`Laurent.young`](Pilot/PhaseRecovery/FilterNorm.lean#L126)
- [`Laurent.filtered_second`](Pilot/PhaseRecovery/IntegerFilter.lean#L27)
- [`Laurent.large_coeff_sq`](Pilot/PhaseRecovery/CollisionMass.lean#L107)
- [`Laurent.tail_energy`](Pilot/PhaseRecovery/IntegerFilter.lean#L75)
- [`Laurent.point_filter`](Pilot/PhaseRecovery/IntegerFilter.lean#L90)
- [`Laurent.upper_filter`](Pilot/PhaseRecovery/IntegerFilter.lean#L104)
- [`Laurent.wt_integral`](Pilot/PhaseRecovery/FilterLimit.lean#L38)
- [`Laurent.filter_scale`](Pilot/PhaseRecovery/FilterLimit.lean#L64)
- [`Laurent.absorb_reciprocal`](Pilot/PhaseRecovery/Remainder.lean#L10)
- [`Laurent.remainder_count`](Pilot/PhaseRecovery/Remainder.lean#L45)
- [`Laurent.remainder_mass`](Pilot/PhaseRecovery/Remainder.lean#L91)
- [`Laurent.root_scale`](Pilot/PhaseRecovery/Remainder.lean#L105)
- [`Laurent.eventual_remainder`](Pilot/PhaseRecovery/Remainder.lean#L126)

</details>
