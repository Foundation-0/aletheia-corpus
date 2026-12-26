# Even-row bipartite Ramsey multiplicity: a universal lower bound and exact ten- and twelve-row laws

For $k\ge1$, $n\ge0$ and $t\ge2$, let $M_{2k}(n,t)$ be the minimum number of monochromatic copies of $K_{2,t}$ over red–blue edge-colourings of $K_{2k,n}$, with the two-vertex part of $K_{2,t}$ on the $2k$-vertex side. This is the convention of the six-row and eight-row studies (pull requests #250 and #264).

Write
$$
N=2k(2k-1),\qquad K=k(k-1),\qquad P=4k-2,\qquad nK=Nq+s\ (0\le s<N).
$$
$N$ counts the pair-and-colour codegrees, and $K$ is the least contribution of one column to their total.

## Results

**Theorem A (universal lower bound, every $k$).** For every $k$, $n$ and $t$, `EvenRows.formulaBound` proves an explicit lower bound for $M_{2k}(n,t)$ that combines three inputs:

- a mass bound from balanced columns;
- a convexity bound;
- for odd $n$, a hinge correction.

Every colouring whose codegree profile is the predicted three-level profile attains this bound, simultaneously for every $t$.

When the anchor is positive, `EvenRows.all_iff_rectangles` shows that equality for rectangles ($t=2$) forces equality for every $t\ge2$. The hinge correction includes a parity increment for odd $k$, which `EvenRows.oddBound` proves by a cut-parity argument: a balanced column with $u$ red rows on one side of a $k|k$ cut contributes $u(k-u)$ cross red pairs, and $u(k-u)$ is even when $k$ is odd. In closed form, the correction lives on the residues $n\equiv 4j+1\pmod P$ with $1\le j\le k-2$. Its coefficient is
$$
k\min(j,\,k-1-j)+[\,k \text{ and } j \text{ odd}\,].
$$
So there is one exceptional class at six rows and two at eight rows. At ten rows the parity increment acts on two of the three classes.

**Theorem B (ten rows, every width).** Write $2n=9q+r$ with $0\le r<9$. For every $n\ge10$ and $t\ge2$,
$$
M_{10}(n,t)=90\binom qt+10r\binom q{t-1}
+6\binom{q-1}{t-2}\mathbf 1_{n\equiv5}
+10\binom{q-1}{t-2}\mathbf 1_{n\equiv9}
+6\binom q{t-2}\mathbf 1_{n\equiv13},
$$
where the congruences are modulo 18. For $n=0,\dots,9$ the rectangle minima are $0,0,0,4,8,20,30,54,72,104$. All higher minima vanish, except $M_{10}(9,3)=12$. The Lean statement is `EvenRows.Ten.exactTenAll`.

**Theorem C (twelve rows).** Write $5n=22q+r$ with $0\le r<22$. For every $n\ge12$ and $t\ge2$,
$$
M_{12}(n,t)=132\binom qt+6r\binom q{t-1}
+6\binom{q-1}{t-2}\mathbf 1_{n\equiv5}
+12\binom{q-1}{t-2}\mathbf 1_{n\equiv9}
+12\binom q{t-2}\mathbf 1_{n\equiv13}
+6\binom q{t-2}\mathbf 1_{n\equiv17},
$$
where the congruences are modulo 22. The Lean statement is `EvenRows.Twelve.exactTwelve`.

**Theorem D (simultaneous optimality).** For ten rows with $n\ge10$ and twelve rows with $n\ge12$, a colouring minimises the number of monochromatic rectangles if and only if it minimises the number of monochromatic $K_{2,t}$ for every $t\ge2$ at once. The Lean statements are `EvenRows.Ten.optimal_iff` and `EvenRows.Twelve.optimal_iff`.

In every exact theorem a single explicit colouring attains the minimum for all $t$ at once.

## Proof outline

1. **Mass.** A column with $a$ red rows contributes $\binom a2+\binom{2k-a}2\ge K$ to the total codegree, with equality exactly when $a=k$.
2. **Convexity.** A tangent inequality for $x\mapsto\binom xt$ at an integer anchor turns the total into a lower bound, and the support inequality records where equality can hold.
3. **Hinge.** For odd $n$, split the rows by majority colour. Every same-class pair has unequal red and blue codegrees. The cut-parity argument adds two to the hinge sum when $k$ and the anchor are both odd.
4. **Constructions.** Explicit seed colourings for one full period of widths, together with a uniform block of $P$ columns in which every codegree is equal, extend sharpness to all larger widths (`EvenRows.extend`). The block is the width-$P$ seed itself.
5. **Ten rows, widths below ten.** A transposed rectangle bound gives the small values. The adjacent-size inequality $\binom x2\le3\binom x3+[x=2]$ (`EvenRows.nextBound`) settles the single exceptional value $M_{10}(9,3)=12$.

## Formalisation

`EvenRowBipartiteRamsey.lean` is a standalone Lean 4.36.0 development that imports only `Init`. It has 53 public theorems and contains no `sorry`, no custom axioms, no `native_decide` and no `partial` definitions.

- A grid is a list of columns of type `Nat → Bool`, with `true` meaning red, and only rows $0,\dots,2k-1$ are read.
- `copies k t` sums $\binom{\ell}{t+2}$ over the $N$ pair-and-colour codegrees $\ell$, so the Lean parameter `t` counts copies of $K_{2,t+2}$.
- Every seed and every uniform block is checked by kernel reduction (`decide +kernel`).

## Exact Python verification

`verify_even_row_bipartite_ramsey.py` uses exact integer arithmetic only. It has no floating-point values, no true division and no `assert` statements. It reads the seed tables directly from the adjacent Lean file and checks four things:

- every pair-and-anchor hinge inequality, 54,264 cases;
- the hinge-envelope inversion against the closed form, 230,211 comparisons for $k=2,\dots,66$, including $q=0$ and $t>n$;
- 12,475 constructed $(k,n,t)$ cases over five periods and all short widths;
- negative controls:
  - a one-bit change to the uniform block must change its codegree histogram;
  - at width nine the long-width row formula (100) must fall strictly below the attained ten-row minimum (104);
  - at $n=23,31$ the ten-row formula must contain the parity increment.

The output is byte-identical under `python3 -I -B`, `python3 -I -O -B` and `python3 -I -B -W error`.

## Verification status

- `lean -DwarningAsError=true EvenRowBipartiteRamsey.lean` exits 0 with no warnings under Lean 4.36.0.
- `#print axioms` was run on all 53 public theorems. Each depends on a subset of `[propext, Classical.choice, Quot.sound]`.
- `leanchecker -v` and `leanchecker --fresh` both exit 0.

## What is not proved here

- **Exactness for every $k$.** A paper argument with an exact standard-library implementation gives the law for every $k$ once $n$ exceeds an explicit threshold $n_0(k)=O(k^4)$. That argument uses:
  - degree-compatible codegree targets;
  - an elementary saturation argument for balanced columns, including the row and length coordinates;
  - a uniform block built from a one-factorisation of $K_{2k}$ and binary labels, used to absorb negative coefficients.

  It is not formalised and is not claimed as a theorem of this study.
- **The threshold $2k$ is best possible for $k\ge4$** (paper calculation). At width $n=2k-1$ the transposed rectangle bound exceeds the row formula by $h(h-1)$ for $k=2h$, and by $h^2-(h\bmod 2)$ for $k=2h+1$. At ten rows this is the gap $104>100$ at $n=9$, which the Lean development proves.

## Novelty

- The small rectangle values up to eight rows agree with Alm–Miller (arXiv:2611.19635, Table 2). That table does not cover ten or twelve rows.
- No prior statement of the ten-row or twelve-row formula, or of the universal residue law with its parity increment, was found in the literature searched. Publication priority remains unverified, and the work has not been peer reviewed.
- This study overlaps with the open six-row and eight-row pull requests (#250, #264): Theorem A specialises to their lower bounds. Their exact laws are not re-proved here.
