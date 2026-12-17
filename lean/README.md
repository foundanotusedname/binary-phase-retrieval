# Lean proofs of the 25 numbered results

The [proof index](AUDIT_REPORT.md) follows the numbering of the [preprint](../main.pdf). Start with `uniqueness_15A` for the uniform bound, `Uniform.cyclic_all` for the cyclic exponent, `Tape.KeyExpr.enumeration_bit_bound` for the enumeration algorithm, and `Box.eventual_B8` for the subcubic obstruction. The local proof of the Mahler measure lower bound is `Laurent.smyth_lower`.

## Rebuild

Use Git and elan. From the `lean` directory run the following commands with the pinned toolchain. The first command downloads the Mathlib build cache. Keep `lake-manifest.json` in place to reproduce the dependency revisions.

```sh
lake exe cache get
lake build Pilot.PhaseRecovery
lake env lean Pilot/PhaseRecovery.lean > current.log
python check_lean.py --log current.log
```

`python check_lean.py` runs an offline consistency check on the archived sources, declaration links and axiom reports. `--log` also checks fresh output captured from the Lean entry point. A successful offline check does not compile proofs.

## What is checked

The development uses Lean 4.19.0 and Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The [entry file](Pilot/PhaseRecovery.lean) imports 236 project modules. All 1,619 recorded declarations depend only on subsets of `propext`, `Classical.choice` and `Quot.sound`. `SHA256SUMS` covers the entry file and its project imports. Preserve line endings when comparing source hashes.

The algorithms take a realizable table as input. For the coordinate model the formal bound covers the specified charges for finite tables, binary arithmetic, reading and writing. An output bit selects one key from the sorted support. Comparing the formal statements with the prose requires mathematical reading. The index links each argument to its hypotheses so the comparison can be made directly.
