# Three-term sum collisions in binary phase retrieval and homometric lattice sets

**[foundanotusedname](https://github.com/foundanotusedname)** - Revised preprint - 17 December 2026

[Paper](main.pdf) - [Overleaf source](submission.zip) - [Proof index](lean/AUDIT_REPORT.md) - [Rebuild in Lean](lean/README.md) - [Chinese guide](SUMMARY_ZH.md)

An ambiguous binary signal on $n$ points must have more than $n^{5/2}/256$ nontrivial three-term sum collisions. The exponent $5/2$ is sharp on cyclic groups. On integer lattices the lower bound gains a factor of order $\sqrt{\log n}$. The optimal lattice exponent remains open.

The collision count $M$ is the number of ordered pairs of triples with equal sums and distinct multisets. The directed difference table determines $M$, so the uniqueness test can be applied before reconstructing the set.

## Results

| Paper | Result |
|---|---|
| 1.1 | Uniform deterministic recovery and cyclic examples with $M/n^{5/2}\to127/2^{5/2}$. |
| 1.2 | Polynomial bit-time enumeration of all translation classes for $M\le A_0n^{5/2}\sqrt{\log n}$ at each fixed $A_0>0$. |
| 1.3 and 6.1 | The lattice exponent is independent of dimension. Signed blocks achieve $M/n^3\to1346544/103823$, below the sharp direct-sum bound $44/3$. |
| 1.4 and 7.1 | A subcubic pair on the line would differ on $o(n)$ points after alignment. Their Bohr set has measure at most $56/n^3$, with Fourier intensity at least $n^2/2$ throughout. |
| 8.1 to 9.2 | Expansion, mixing and simultaneous constraints on multiplicities near the recovery threshold. |
| 10.1 to 10.7 | Congruence and moment bounds for signed factors. Five-term nonreciprocal factorizations force $M=\Omega(n^{3+1/60})$. |

## Verification and reproduction

The Lean 4.19.0 development covers all 25 numbered mathematical results. Its entry point imports 236 modules and checks the axiom dependencies of 1,619 declarations. Section 12 specifies the computational model. The [proof index](lean/AUDIT_REPORT.md) links to the declarations, including the formal proof of the required Smyth bound.

Import `submission.zip` into Overleaf, or run pdfLaTeX, BibTeX and pdfLaTeX twice on `main.tex`. The [source notes](sources.md) document the bibliography. The following offline checks require Python 3.9 or later and use only its standard library.

```sh
python check_tex.py
python check_math.py
python lean/check_lean.py
```

For a Lean build, follow the [reproduction instructions](lean/README.md). The manuscript includes an AI assistance statement. The earlier [v1.0.0 archive](https://github.com/foundanotusedname/binary-phase-retrieval/releases/tag/v1.0.0) contains a partial formalization. Its DOI [10.5281/zenodo.25269291](https://doi.org/10.5281/zenodo.25269291) identifies that earlier version.
