# Three-term sum collisions forced by homometry on integer lattices

[foundanotusedname](https://github.com/foundanotusedname) · Preprint 1.0.0

[10.5281/zenodo.25407228](https://doi.org/10.5281/zenodo.25407228) · [All versions](https://doi.org/10.5281/zenodo.25407227)

[PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Citation](CITATION.cff) · [References](paper/references.bib) · [Finite verification](verification/)

For every positive dimension and all sufficiently large n, two inequivalent homometric n-point sets on the integer lattice have more than n^(5/2) exp(10⁻⁶ (log n)^(1/5)) ordered pairs of equal-sum triples with distinct multisets. The autocorrelation determines this count. The resulting uniqueness criterion gains more than any fixed power of log n over n^(5/2). The polynomial-time enumeration guarantee remains at the earlier scale of fixed multiples of n^(5/2) √(log n).

**Formal verification.** The main theorem is a paper proof. Lean 4.19.0 checks selected finite algebraic and combinatorial steps. The covering, projection, random choice of heights, analytic bounds and asymptotic argument remain unformalized.

**AI-assisted research disclosure.** The author used OpenAI Codex agents for mathematical reasoning, proof development, computational experiments, Lean formalization, reference checks, and drafting and editing. The author takes responsibility for the mathematical claims, citations and presentation.

This independent follow-up builds on [the earlier recovery paper](https://doi.org/10.5281/zenodo.25318908). To compile, run pdfLaTeX, BibTeX and pdfLaTeX twice on main.tex from the paper directory. The manuscript is licensed under CC BY 4.0. [License](LICENSE)

[Versioned manuscript and verification files](https://github.com/foundanotusedname/binary-phase-retrieval/tree/lattice-collisions-v1.0.0/papers/lattice-collisions)
