# Odd cycle complements in Ptolemaic spaces

Mack Grenfell · 17 December 2026

[Paper](paper/main.pdf) · [LaTeX](paper/main.tex) · [Exact coefficient check](checks/coefficients.py) · [Lean proof for all lengths](lean/README.md) · [Citation](#citation)

For $n=2m+1$ labels, $m\ge2$, write $E$ for the sum of distances between nonconsecutive labels and $C$ for twice the largest expected distance between two independent samples from the same probability distribution. Theorem 1 gives the sharp Ptolemaic bound

$$
 E\le\frac{(m-1)(2m+3)^2}{4(m+1)}\,C.
$$

Up to scaling and rotation, nonconstant equality consists of two constant blocks of size $m$ and a singleton, with distances in the ratio $(2m+1):(m+1):(m+1)$. The proof uses three explicit probability laws. It also gives a four-site example where all the distinguished-label laws used in the [CAT(0) paper](https://hexagonmath.org/2612.02946v1) fail.

[Tomar v5](https://hexagonmath.org/2612.00226v5) gives the constant, the extremal tripod and the Ptolemaic inequality through fifteen labels. The proof here treats every odd length from five on, including the equality cases. It concerns the metric relaxation. No tensor-rank hypotheses are used.

[Theorem 2](paper/main.pdf#page=8) concerns a different deficit. At perimeter two, put $\delta=m(m+1)-D$, where $D$ sums all unordered distances. For $0\le\delta\le10^{-5}$, one can leave one label in place and make the two other consecutive $m$-blocks constant at total displacement at most $\sqrt{\delta/2}$. The bound is sharp at every such deficit. For positive deficit, only the symmetric four-site construction attains it, up to the symmetries of the problem.

## Provenance

This preprint is primarily AI-generated. Codex developed the arguments, manuscript and verification scripts. Separate Codex and Gemini Neon sessions checked the arguments. Codex sessions developed and checked the final exact displacement bound. The paper has not undergone external peer review.

## Verification

Run the following from this directory with Python 3. Only the final check requires SymPy. The others use the standard library. The tested versions were Python 3.10.9 and SymPy 1.11.1.

```sh
python3 -B checks/coefficients.py
python3 -B checks/audit.py
python3 -B checks/sharp_check.py
python3 -B checks/paired.py
python3 -B checks/identities.py
```

* [coefficients.py](checks/coefficients.py) reproduces the finite calculation on page 6 by exact Newton interpolation. It checks all 384 entries, including the degrees and minima in the printed table. There are 370 positive coefficients and 14 zeros. The proof explains why the degree bounds suffice and why the boundary cases are strict.
* [audit.py](checks/audit.py) evaluates the sampling laws directly on 232 rational lists, checks the overlap bound and minimises the displacement on 126 examples over all rotations and original centres. These are tests of formulas and examples.
* [sharp_check.py](checks/sharp_check.py) gives an alternative interval calculation for $m\ge8$. The [derivation](checks/intervals.md) uses weaker necessary inequalities. It covers twelve intervals and 1,546 terminal boxes, with maximum depth 22. A separate [direct proof](checks/direct.md) for this range avoids both interpolation and subdivision.
* [paired.py](checks/paired.py) checks the path pairings, costs and stability bounds on 1,132 examples for $2\le m\le33$, including both endpoints of the deficit range.
* [identities.py](checks/identities.py) checks algebraic identities, independently expands the page 6 polynomial and compares every coefficient with the interpolation result.

The [Lean supplement](lean/README.md) proves the main inequality and the equality classification for every $m\ge2$, starting with a periodic distance table. It treats five labels directly, uses five fixed-size polynomial certificates for $3\le m\le7$ and the interval proof from seventeen labels on. The [build record](lean/CHECKS.txt) covers 27 modules and 288 named results. The single all-length polynomial calculation, four-site example and stability theorem are outside this formalization. The Python checks above do not certify those geometric arguments.

### Independent finite tests

Run `python3 -B checks/windows.py` with assertions enabled. This separate implementation uses integer distances and checks every tied minimum window. It also constructs 13 examples on five sites in which only the transferred law succeeds among the three tests. The displacement checks include 928 small-deficit examples, 66 at the exact cutoff. These computations test the arguments in the manuscript on particular inputs.

## Rebuilding the paper

Use pdfLaTeX with geometry, Palatino (mathpazo), Latin Modern, the AMS packages, booktabs, microtype, TikZ and hyperref. The diagrams and references are in the source. The tested build used pdfTeX 1.40.29 from TeX Live 2026.

```sh
set -e
out="$(mktemp -d)"
for pass in 1 2 3; do
  pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode \
    -output-directory="$out" paper/main.tex
done
printf 'Rebuilt paper in %s/main.pdf\n' "$out"
```

Verify the supplied files with `shasum -a 256 -c SHA256SUMS`. Builds on different TeX installations may differ at the byte level.

## Citation

[Mack Grenfell](https://orcid.org/0009-0009-6690-5121) (contributor). *Odd cycle complements in Ptolemaic spaces*. Preprint, 2026. [hexagon:2612.03153v1](https://hexagonmath.org/2612.03153v1).

The text is primarily AI-generated. The [citation file](CITATION.cff) lists names for contributor credit only.

[GitHub v1](https://github.com/macklpgr/ptolemaic-odd-cycles/releases/tag/v1) · [Source and checks at `433824f7d90c`](https://github.com/macklpgr/ptolemaic-odd-cycles/tree/433824f7d90cbc8d934acc9fed78dfaa8ce55664) · [Original release PDF](https://github.com/macklpgr/ptolemaic-odd-cycles/releases/download/v1/ptolemaic-odd-cycles.pdf)

SHA-256 of the release PDF

`84c1876e50992fc8fa1d8f9ade371f345cbf65fb9c9a439f85d9fbf0307e7a98`
