# Three-term sum collisions in binary phase retrieval and homometric lattice sets

**[foundanotusedname](https://github.com/foundanotusedname)** · Preprint v1.0.0 · 16 December 2026

[Read the paper](main.pdf) · [Download the LaTeX project](submission.zip) · [中文导读](SUMMARY_ZH.md)

How many nontrivial three-term sum collisions can a binary signal have before its autocorrelation ceases to determine it up to translation and inversion? The paper proves a sharp threshold exponent of $5/2$ over cyclic groups, a dimension-independent logarithmic improvement on integer lattices, and a polynomial-time enumeration theorem. It also gives a pointwise Fourier bound on the Bohr set of the symmetric difference of two homometric sets.

The manuscript contains a declaration of AI assistance and a result-by-result index of partial Lean 4 verification in Section 12. The [Lean project](lean/) includes 16 modules, [reproduction instructions](lean/README.md) and a [coverage table](lean/AUDIT_REPORT.md). Theorem 1.1 now states the one-pass screening guarantee at the original threshold. Theorem 1.4 uses the improved count $n+2n\tau+E$ for pairs with repeated mixed differences.

## Reproducing the paper

Import `submission.zip` into Overleaf or compile `main.tex` with Tectonic. For a conventional LaTeX toolchain use pdfLaTeX, BibTeX, then pdfLaTeX twice. The bibliography is in [references.bib](references.bib), with [source notes](sources.md).

Run the following with Python 3.9 or newer. Both checks use the standard library.

```sh
python check_tex.py
python check_math.py
```

The first checks LaTeX structure and citations. The second tests finite examples and exact arithmetic, including the cyclic and lattice constructions.
