# Lean declarations for the 25 numbered results

The [proof index](AUDIT_REPORT.md) gives the declarations corresponding to all 25 numbered results in the [preprint](../main.pdf). If you extracted `lean-proof.zip`, open `main.pdf` beside the `lean/` directory. It is the same PDF as in the combined archive. Its Section 12 links to the [audited Lean sources](https://github.com/foundanotusedname/binary-phase-retrieval/tree/271ba6c400ef09f78078c2351f35bc3248c0eb99/lean) at commit `271ba6c400ef09f78078c2351f35bc3248c0eb99`. This commit identifies the proof baseline. Use the bundled PDF for the revised verification notes.

## Scope of verification

- **Theorem 1.2.** Lean proves that each output realizes the input table, that every requested class occurs exactly once and that the specified cost function `bitBill` for indexed finite tables has a polynomial bound. Section 4 proves polynomial bit time for the entire enumeration algorithm by bounding integer bit widths, finite scans, reads and writes.
- **Theorem 1.3.** Lean proves the strict lattice uniqueness bound. For each fixed $(c,\xi)$ it proves dimension equivalence in `Uniform.Program`, along with equality and bounds for the recovery suprema in that class. The paper allows general deterministic polynomial-time solvers. Their transfer in both directions uses the encoding, decoding and bit-cost analysis of Lemma 5.1 and Section 12.
- **Lemma 5.1.** Lean proves preservation of $n,E,M$, equivalence in both directions and lifting of encoded solutions. It also verifies key widths and Horner evaluation. The paper accounts for the binary cost of converting the complete sparse table.

The input is a realizable sparse table. Each output row selects keys of its sorted support and represents a solution containing zero. The flag selects translation classes or also identifies inversions. The Lean proof of the Mahler measure bound needed in Corollary 10.5 is self-contained in this development. See `Laurent.smyth_lower` in the [index](AUDIT_REPORT.md).

## Check archived evidence offline

From `lean/`, run `python check_lean.py` to check the source hashes, declaration links and recorded axiom reports. If you have a separate UTF-8 log from the same entry file, run `python check_lean.py --log path/to/entry.log` to compare all 1,619 reports. These checks reuse existing evidence and do not invoke Lean.

The [entry file](Pilot/PhaseRecovery.lean) imports 236 project modules. The recorded run used Lean 4.19.0 and Mathlib4 `c44e0c8ee63ca166450922a373c7409c5d26b00b`. All 1,619 reports list only subsets of `propext`, `Classical.choice` and `Quot.sound`. `SHA256SUMS` covers the entry file and its imports. Preserve line endings when checking the hashes.

## Rebuild and capture a fresh log

With Git and elan installed, keep `lake-manifest.json` in place and run the following commands from `lean/` to fetch the cache and build the pinned project.

```sh
lake exe cache get
lake build Pilot.PhaseRecovery
```

In a POSIX shell, capture and check the entry output with

```sh
lake env lean Pilot/PhaseRecovery.lean > current.log && python check_lean.py --log current.log
```

In Windows PowerShell, use binary capture to preserve Lean's UTF-8 output. The default `>` redirection in Windows PowerShell 5.1 writes UTF-16LE.

```powershell
py -3 -c "from pathlib import Path; import subprocess; Path('current.log').write_bytes(subprocess.check_output(['lake','env','lean','Pilot/PhaseRecovery.lean']))"
if ($LASTEXITCODE -eq 0) { py -3 check_lean.py --log current.log }
```

The earlier `v1.0.0` release and [DOI 10.5281/zenodo.25269291](https://doi.org/10.5281/zenodo.25269291) refer to the partial formalization.
