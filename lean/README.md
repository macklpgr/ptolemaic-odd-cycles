# Odd cycle complements in Ptolemaic spaces

Lean 4 and Mathlib · [Theorem](Ptolemy.lean) · [Sharpness](Ptolemy/Example.lean) · [Build record](CHECKS.txt)

For an odd cycle of length $n=2m+1$ with **$m\ge 2$**, the formal statement
[`Ptolemy.odd_cycle`](Ptolemy.lean) gives an attained maximum $C$ and the inequality

$$
D-S\;\le\;\frac{(m-1)(2m+3)^2}{4(m+1)}\,C.
$$

Here $S$ is the perimeter, $D$ is the sum of distances over unordered pairs of labels, and $C$ is the maximum of $4\sum_{i<j}\pi_i\pi_j d_{ij}$ over probability vectors. At positive perimeter, equality is equivalent to three consecutive constant runs of lengths $m,m,1$ up to cyclic shift. The long runs are at distance $2m+1$ and the singleton is at distance $m+1$ from each, up to a common scale.

[`Ptolemy.sharp`](Ptolemy/Example.lean) constructs an attaining table with $C>0$ for each such $m$. The formal proof covers every odd length from five onward. It proves the bound and the equality characterization by splitting into three ranges of lengths. The separate displacement theorem, the four-site example and the manuscript’s single polynomial certificate for all $m\ge 3$ lie outside this formalization.

## Reading the statement

- [`Table`](Ptolemy/Windows.lean) is a real distance table on natural labels with period $n$. It requires symmetry, zero diagonal, nonnegativity, the triangle inequality and Ptolemy's inequality. Zero distance between distinct labels is allowed. [`Table.ofCycle`](Ptolemy/Example.lean) constructs a table from a list indexed by `Fin n` and an ambient distance satisfying these hypotheses.
- [`Table.complement`](Ptolemy/Inequality.lean) subtracts the perimeter from half the ordered double sum. [`Table.energy`](Ptolemy/Sampling.lean) uses twice the ordered weighted double sum. Symmetry and the zero diagonal give the factors in the formula above.
- [`Table.Maximum`](Ptolemy/Maximum.lean) includes both an upper bound for every law and an attaining law. Only the first $n$ coordinates matter. The existence proof uses compactness after truncating unused coordinates.
- [`Table.Pattern`](Ptolemy/Rigidity.lean) reads the cycle as $i,A,j,B$ with $|A|=m$ and $|B|=m-1$. One endpoint joins $B$ and the other is the singleton. Its local variable $D$ denotes the short distance, and $X$ the long one. [`Display.site_masses`](Ptolemy/Tripod.lean) identifies the unique optimal site masses as $(m+1,m+1,1)/(2m+3)$.

## How the proof splits

[Block.NoGain.flat](Ptolemy/Reduction.lean) shows that the two block interiors have zero spread if the three sampling laws all give $KQ\le E$. To get a contradiction, suppose the minimum window has positive spread $h$. The formal variable [σ](Ptolemy/Refined.lean) is $h$. The exact threshold τ is $t=u+xh$ and the product of g and s is $k$, with $x=1/m$ and $g=1-x$.

### Five labels

The minimum window consists of a shortest edge. Both adjacent edges are at least as long. [The endpoint sums](Ptolemy/Geometry.lean) then yield a second upper bound on the two endpoint means. The proof in [Five.lean](Ptolemy/Five.lean) uses both estimates to deduce $t<1/6$ and $t\le 3/26+b$. They contradict the transferred law even when $b=0$.

### Seven through fifteen labels

[Refined.lean](Ptolemy/Refined.lean) retains the short-path saving in the transfer and uses the sharper endpoint means. [Intermediate.lean](Ptolemy/Intermediate.lean) eliminates $u$ by combining the resulting affine inequalities. The determinant $F$ must be nonpositive.

For each of $m=3,4,5,6,7$, [Det.lean](Ptolemy/Det.lean) instead proves strict positivity by writing $F-1/1000$ as a sum of positive rational multiples of the following products, with $H=(m+1)/(3(2m+1))$.

$$
h^j(H-h)^{3-j}s^i(1-s)^{7-i},\qquad 0\le j\le3,\quad 0\le i\le7.
$$

Each product is nonnegative on $[0,H]\times[0,1]$, including the boundary. The Lean ring tactic checks all five polynomial identities. These certificates use the same determinant as the paper but specialize $m$ first.

### Seventeen labels and up

For $m\ge8$, [Transfer.lean](Ptolemy/Transfer.lean) supplies weaker necessary inequalities that already contradict the interval certificate. In this branch the quantity called Block.t is $u/(1-x^2)$, the lower bound on τ from the interval argument.

[`Ptolemy.exclude`](Ptolemy/Exclusion.lean) rules out a real solution of [`Feasible`](Ptolemy/Scalar.lean). The inequalities there are derived in the proof of the cycle bound. Both ranges include $s=2/5$.

| Range | Rational data | Checked comparison |
|---|---|---|
| $s\ge 2/5$ | [12 successive intervals](Ptolemy/Large.lean) of width $1/20$ | Each upper bound is strictly below one. The largest is $43762091/46252080$. |
| $s\le 2/5$ | [1,546 terminal boxes](Ptolemy/Partition.lean) at depth at most 22 | 215 violate the block average, 485 the transfer inequality and 846 the Ptolemy estimate. |

The small-$s$ box starts at $[0,1/8]\times[0,4/7]\times[0,1/4]\times[0,1]$ in the order $x,u,y,r$. Start at `certificate` near the end of [Partition.lean](Ptolemy/Partition.lean). A node such as `cut .u (2/7) L R` sends $u\le 2/7$ to `L` and $u\ge 2/7$ to `R`. A branch number names a subtree. Leaves `A`, `M` and `P` select the three strict tests in [Bounds.lean](Ptolemy/Bounds.lean).

[Fraction.lean](Ptolemy/Fraction.lean) implements unreduced nonnegative fractions and proves their real interpretation. Subtraction clips at zero. [Small.lean](Ptolemy/Small.lean) justifies the endpoint inequalities, the divisions and the coverage of each split. The transfer comparison moves the two negative terms to the opposite side and uses $1+x-1/(1+x)=x+x/(1+x)$. The cross comparison moves the term involving $b/2$ to the opposite side.

The two `checked` theorems use `decide +kernel`. The kernel recomputes the rational comparisons from the listed data. Neither the search heuristic nor any output of a Python arithmetic routine is a premise. [Counts.lean](Ptolemy/Counts.lean) checks the descriptive statistics separately.

### Inspect individual boxes

The optional [CSV reader](boxes.py) expands the listed tree, checks the midpoint and coordinate at every split, and recomputes the three comparisons with Python's exact fractions. Run it from this directory to obtain one row per leaf.

```sh
python3 -B boxes.py > bounds.csv
```

Read the path from left to right, with `L` and `R` selecting children. For example, `LLL` gives $x\in[0,1/8]$, $u\in[0,1/7]$, $y\in[0,1/8]$ and $r\in[0,1]$. The transfer upper bound is $1536/1715$, strictly less than the lower bound $124199/130536$. The last column gives the positive difference. The CSV uses the original signed comparisons before the rearrangements in Lean.

## Proof map

| Step | Lean source |
|---|---|
| Choose the window and sum the routed distances over its rotations | [Windows](Ptolemy/Windows.lean) |
| Sum the four-point path inequality and form the two-block data | [Geometry](Ptolemy/Geometry.lean), [Cut](Ptolemy/Cut.lean) |
| Compare the uniform, base and transferred laws, then exclude positive spread | [Blocks](Ptolemy/Blocks.lean), [Laws](Ptolemy/Laws.lean), [Reduction](Ptolemy/Reduction.lean) |
| Transport probability laws around the cycle, rescale and handle zero perimeter | [Sampling](Ptolemy/Sampling.lean), [Inequality](Ptolemy/Inequality.lean) |
| Prove stationarity, identify the merged endpoint and recover distances on all labels | [Equality](Ptolemy/Equality.lean), [Rigidity](Ptolemy/Rigidity.lean) |
| Collect site masses and complete the square for the converse | [Tripod](Ptolemy/Tripod.lean), [Maximum](Ptolemy/Maximum.lean) |

## Replay

Use Lean **4.24.0**, a prebuilt Mathlib checkout at **`f897ebcf72cd16f89ab4577d0c826cd14afaafc7`**, Git and Python 3.9 or later. Set `LEAN4_ROOT` to the toolchain directory containing `bin/lean` and `MATHLIB_ROOT` to the checkout containing `.lake/build/lib/lean` and its prebuilt dependencies. From this directory run

```sh
python3 -B check.py
```

[The checker](check.py) follows the local imports from `Ptolemy.lean`, copies only the Lean sources into a fresh temporary directory and compiles one module at a time with `-j1`. It prints SHA-256 digests, rejects warnings and checks the axiom report for each named lemma and theorem against `propext`, `Classical.choice` and `Quot.sound`. It performs no downloads. To compare all supplied files with the [manifest](SHA256SUMS), run `shasum -a 256 -c SHA256SUMS`. The machine architecture in the recorded Lean version can differ across systems.

This formalization was primarily AI-generated. The split points and leaf choices for the interval argument came from the rational checker. The Lean statements specify the scope of the proof. Questions of attribution and priority require separate review.
