# Partial formalization in Lean 4.19.0

From this directory, with elan and Git installed, run the following commands. Lake reads the pinned Mathlib revision and transitive dependencies from `lake-manifest.json`.

```sh
lake exe cache get
lake build Pilot.PhaseRecovery
lake env lean Pilot/PhaseRecovery.lean
```

The [entry point](Pilot/PhaseRecovery.lean) imports 16 modules. The last command prints the axiom dependencies of 100 selected declarations. Compare with [axioms.txt](axioms.txt). The [coverage table](AUDIT_REPORT.md) records the remaining gaps by theorem. [SHA256SUMS](SHA256SUMS) identifies the audited Lean sources.

For Theorem 1.1, start with `one_pass_bound` and `good_candidate` in [GoodPool](Pilot/PhaseRecovery/GoodPool.lean), then `screen_eq` in [Screen](Pilot/PhaseRecovery/Screen.lean) and `recovery_15A` in [Recovery](Pilot/PhaseRecovery/Recovery.lean). For Theorem 1.4, [Mixed](Pilot/PhaseRecovery/Mixed.lean) proves the sharper count in `mixed_repeated_bound`. The older `B8_count` is a weaker corollary. The analytic steps of Theorem 1.4 remain outside this development.

Theorem 1.1 also has a partial formalization of the cyclic examples. `Switch.cyclic_switch` in [Cyclic](Pilot/PhaseRecovery/Cyclic.lean) proves the cardinality, homometry and inequivalence of the constructed pair and preservation of both energy statistics under the embedding. The exact collision polynomial and its asymptotics are proved in the paper.
