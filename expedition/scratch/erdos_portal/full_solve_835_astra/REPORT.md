# Erdős–Rosenfeld #835 | Astra follow-up

**Status on 18 December 2026 — PARTIAL_UNSOLVED.** I found no full colouring and no impossibility theorem covering every \(k>2\). The first unresolved parameter in the sources checked is \(k=16\). The strongest results of this investigation restrict constructions and give exact local counting identities. None imposes a symmetry or a formula on a completely arbitrary colouring.

## Main results

* **Binary linear checks.** For \(k\ge8\), even one class of the required size would need at least \(2k-2\) independent binary linear measurements of the incidence vector, with any decoder. This leaves only complement pairs available for compression. At \(k=16\) this requires 30 bits. Over general abelian groups an additive encoding must have superpolynomial order as \(k\) grows. In particular three additive measurements in \(\mathbb F_{17}\) cannot work at \(k=16\). [Proof and boundary cases](SYNDROMES.md)
* **Determinant and polynomial formulas.** No two maximal minors with \(k-1\) common rows give the colours as a projective ratio over any field. Even two arbitrary matrices would have to be self-dual for the same nonsingular diagonal form. Over characteristic zero or \(p=k+1\) prime, every nonconstant numerical recoding of the colours has degree exactly \(k\) in the point indicators. [Determinant proof](PENCIL.md) · [General two-matrix condition](TWO_MINORS.md) · [Rational and polynomial bounds](POLYNOMIALS.md)
* **Local counting.** All two-block Venn counts relative to any fixed third block are forced by its colour, even with one ground point marked. The corresponding integrality tests pass at every remaining prime. For example, at \(k=16\) any two specified points exchanged in a block must realize every ordered pair of distinct colours exactly 570,285 times per specified orientation. [Pointwise theorem](ANCHORS.md) · [Arithmetic proof](CUBIC_ARITHMETIC.md)
* **Local Latin squares.** Every pair of colours forces long alternating cycles in small derived designs. At \(k=16\) at most \(2/17\) of blocks can have all rows of their neighbourhood Latin square of equal sign. On average at least a third of the row-pair and symbol tests fail to give a two-by-two Latin subsquare. [Proof](sign/local.md)
* **Construction.** A fresh cyclic partial colouring assigns 43,384 of the 601,080,390 blocks at \(k=16\). Two independent programs verified it. An exhaustive restricted search also bounds how often a particular additive formula can occur in a cyclic colouring. [Construction and proof](construction/CYCLIC.md)

These are conclusions of this investigation without a claim of priority. The proof notes linked here are part of this report.

## Statement and source check

The [original problem page](https://www.erdosproblems.com/835) asks for at least one integer \(k>2\), a set of \(2k\) points, and a colouring of all \(k\)-subsets using \(k+1\) colours such that the \(k\)-subsets inside **each** \((k+1)\)-set display the entire palette. Two distinct blocks share such a set exactly when their intersection has size \(k-1\). Thus this is precisely proper colouring of \(J(2k,k)\) by \(k+1\) colours. Disjoint sets are allowed to agree.

I read the local [teorth entry](sources/teorth_835.txt) from revision d8fd724 and the portal copy. The status field is “verifiable”, with nine posts and no formal solution. I retrieved the [live page](sources/835.html), [all nine comments](https://www.erdosproblems.com/forum/thread/835) ([snapshot](sources/forum_thread_835.html)) and [proof claims](https://www.erdosproblems.com/forum/thread/835/proof-claims) ([snapshot](sources/proof-claims.html), zero). The [formal-conjectures source](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/835.lean) also labels the existential question open.

The forum contains Ma and Tang's composite exclusion (2641), comments on generalization and Johnson recursion (2644, 3782), a retracted numerical extrapolation (2627), the complement arguments (4769, 6746), the derived-design exclusions (6580), and symmetry-restricted results (9122, 9219). The claim initially suggesting almost all \(k\le500\) had been handled was withdrawn for precision error.

The [humanfia/math catalogue](https://github.com/humanfia/math) and repository searches gave no #835 solution. In [1337isnot1337/solved-conjectures](https://github.com/1337isnot1337/solved-conjectures/issues/236#issuecomment-7644447089) the last recorded reservation was released without a solution. Its [November notes](https://github.com/1337isnot1337/solved-conjectures/tree/7c2602b564c79f0c412bf220cbe8dc68d382169c/research/bounty-continuation-2026-11-21/erdos835) are important prior work on the cubic tensor, SDP and Latin conditions. The [0thernes tracker](https://github.com/0thernes/unsolved-mathematics/blob/1f3669f35e1a3f1a99afff784d5196c59b3c6519/data/external/lefttosolve/items/erdos-problems.jsonl) records the existential statement and its Johnson variant as open. The [Bertram repository](https://github.com/dennisonbertram/erdos-835-conjectural-resolution) explicitly leaves the problem open, and [aiXiv](https://aixiv.online/problems/erdos-835) lists partial symmetry results. These checks found no complete public resolution or active claim in the specified sources. They cannot certify absence of unpublished work.

I read the [prior brief](../../BRIEF_full_solve_835_fusion.md), [receipt](../../full_solve_835_receipt.txt), [report](../full_solve_835/REPORT.md) and [symmetry proof](../full_solve_835/SYMMETRY.md). That investigation bounded the full ground symmetry group at \(k=16\) by 21 with faithful action on the palette, verified the 969 triples on a 19-point derived system, and left its extension to quadruples undetermined. I did not rerun that extension. The partial assignment below uses different data and is not claimed to extend the earlier witness.

## What the code bound actually decides

Write \(N=\binom{2k}{k}\), \(p=k+1\). The independent sets are constant-weight binary codes of minimum distance at least four. Each codeword uses \(k\) different \((k-1)\)-subsets, and these cannot repeat. Hence
\[
 A(2k,4,k)\le\frac1k\binom{2k}{k-1}=\frac{N}{p}=C_k.
\]
Equality for one code is equivalent to a Steiner system \(S(k-1,k,2k)\), with each \((k-1)\)-set covered exactly once. A colouring requires **\(p\) disjoint such systems**, which necessarily partition all blocks. The same rigidity follows from the \((k+1)\)-sets, as each codeword lies in \(k\) of them and each has at most one codeword. The sum-of-indices construction modulo \(2k\) gives the lower bound \(\lceil N/(2k)\rceil\) by averaging. At \(k=16\) these two elementary bounds are 18,783,763 and 35,357,670.

**Equality can occur for \(k>2\).** At \(k=4\), the four-element subsets of \(\mathbb F_2^3\) with zero sum cover each triple once, so \(A(8,4,4)=14\). At \(k=6\) the small Witt design gives \(A(12,4,6)=132\). The [integer check](check_syndromes.py) constructs both and checks every star. [Brouwer's table](https://aeb.win.tue.nl/graphs/Johnson.html) gives \(\chi(J(8,4))=6\) and \(\chi(J(12,6))\ge8\). This explicitly separates a maximum code from the required partition.

For a fixed \((k-r)\)-set the number of blocks of any one system through it is
\[
 \lambda_r=\frac1r\binom{k+r}{r-1}=\frac1p\binom{p-1+r}{r}
 \qquad(1\le r\le k),
\]
by counting the intervening stars. The endpoint \(r=k\) is always integral by the Catalan identity \(C_k=\binom{2k}k-\binom{2k}{k-1}\). If \(p\) is composite, take \(r\) a prime divisor of \(p\). In \(\binom{p-1+r}{r}=p(p+1)\cdots(p+r-1)/r!\), the \(r\)-adic valuation is one less than that of \(p\). Thus even a single equality code is impossible. For \(p\) prime the whole sequence is integral, since \(r<p\). This recovers the [Ma–Tang condition](https://github.com/QuanyuTang/erdos-problem-835/blob/7f131832bab5abfc903014ddb61efff21d56ae01/On_Problem_835.pdf). It also explains the exact stopping point of the recursive Johnson bound. Successive unrounded multiplications by \((k+r)/r\) starting at \(\lambda_1=1\) yield \(\lambda_r\), so floors lose nothing at prime \(p\). Any strict loss at an intermediate step persists under the remaining positive multipliers.

In the surviving cases \(k\) is even. For any class, inclusion-exclusion over the subsets of a block \(B\) computes the indicator at \(B^c\). The proper subset terms are independent of the colour and the last term is the indicator at \(B\) with positive sign. Summing over colours cancels the common difference, proving complement closure.

Fixing \(k-5\) points and deleting them from all incident blocks of one class gives an \(S(4,5,k+5)\). For \(k=10,12\) these are ruled out by the [nonexistence results for orders 15 and 17](https://pottonen.kapsi.fi/nonexistence.pdf#page=6). Combined with \(k=4,6\) and the composite exclusion this leaves only \(k=p-1,\ p\ge17\) prime. At 16 even one class would induce \(S(4,5,21)\). The smaller-order exclusions here rely on the cited literature.

## Why standard spectral bounds stop at equality

Let \(D\) be the downward inclusion matrix from blocks to stars and \(A\) the Johnson adjacency matrix. Then \(D^TD=kI+A\). Its kernel is nonzero by the layer sizes. Thus the least adjacency eigenvalue is \(-k\), and the degree is \(k^2\). A centred indicator of an equality code belongs to \(\ker D\). This follows directly from the extension sums.

Here is a matching feasible matrix for the Lovász theta bound, even with entrywise nonnegativity, for every even \(k\). Let \(R\) be the orthogonal projector onto \(\ker D\) divided by its common diagonal entry, which is positive by transitivity and nonzero rank. It annihilates constants. By symmetry around a fixed block, its entries depend only on Johnson distance \(d\). Applying the zero-sum equation at a star with \(k-1-d\) points of that block gives \((d+1)R_d+(k-d)R_{d+1}=0\). Thus \(R_d=(-1)^d/\binom{k}{d}\). Write \(J\) for the matrix of ones. Then
\[
 Z=\frac{J+kR}{pN}
\]
is positive semidefinite, has trace one, vanishes on edges, is entrywise nonnegative, and has sum \(N/p\). Indeed every odd \(d\) has \(\binom{k}{d}\ge k\). Conversely \(A+kI-(k^2+k)J/N\) is positive semidefinite, by separating constants and their orthogonal complement. Taking its trace product with any feasible matrix gives the upper bound \(N/p\). The same feasible matrix lies in the distance algebra, hence also attains the two-point Johnson-scheme Delsarte LP bound. Equivalently its formal distance counts \(N\binom{k}{d}^2 Z_d\) are nonnegative, start at one, vanish at distance one, sum to \(N/p\), and have nonnegative projections on each scheme eigenspace by positive semidefiniteness.

The [prior three-point SDP analysis](https://github.com/1337isnot1337/solved-conjectures/blob/7c2602b564c79f0c412bf220cbe8dc68d382169c/research/bounty-continuation-2026-11-21/erdos835/erdos835-three-point-sdp-comparison.md) reports the same optimum for the specified Schrijver relaxation for even \(k\ge14\). I used that result to select other tests. I did not independently reproduce the whole SDP proof. The present pointwise and arithmetic results refine the count tests without resolving the compatibility problem across different anchors.

## Construction and verification scope

On 17 moving and 15 fixed points, assume a translation of the moving points shifts the colours by the same amount. The [cyclic search](construction/CYCLIC.md) assigns all blocks with one or two moving points, all triples of moving points in 11 of the 40 translation orbits for every pair of omitted fixed points, and all complements. The data are [seed.txt](construction/seed.txt) and [triples.txt](construction/triples.txt). The number assigned is
\[
 2\left(17+15\binom{17}{2}+11\cdot17\binom{15}{2}\right)=43,384.
\]
The bounded extension search stopped with 29 triple orbits absent. It does not establish that any omitted orbit is impossible. There is also no assignment on the layers with 4 through 13 moving points. Even completing one derived triple partition, as in the prior run, would not settle these requirements.

For moving triples of the form \(\{x,x+d,x+2d\}\), consider their table of colours on omitted pairs \(i,j\) of fixed sites. One restricted construction would give the entries as \(h(z_i+z_j)\) over \(\mathbb F_{17}\), allowing independent weights and an arbitrary independent palette permutation for each direction. The [exhaustive test](construction/cyclic.log) shows that at most one of the eight undirected directions in such a cyclic colouring may have this form. It enumerates 3,857 possible matchings, eight admissible transition functions and all 64 function pairs for each of seven direction ratios. This restriction does not rule out a cyclic colouring by other rules.

Two separate exact-integer checkers use the same data and share no implementation.

| Checker | Test | Result |
|---|---|---|
| [Star checker](construction/verify.py) | Expand bit masks by translation, index all 15-subsets of assigned blocks | [300,952 touched, 3,197 full, no collisions](construction/verify.log) |
| [Top checker](construction/top_oracle.py) | Enumerate sorted moving sets, decode by orbit lookup, index all containing 17-sets | [300,952 touched, 3,197 full, no collisions](construction/top_oracle.log) |

Each checker rejected 30 deliberate collision mutations. The second also confirms 2,552 assigned blocks per colour. Both checkers and the restricted cyclic search reproduced their results under all three requested Python modes. These checks apply **only** to the partial construction and restricted computation. The receipt reserves the full oracle and parity fields for a complete resolution.

The [profile audit](check_profiles.py) checks the pointwise formulas against observed pairs in the affine \(S(3,4,8)\) and tests arithmetic on all Venn profiles and five colour-equality types for primes \(3\le p\le31\). At \(k=16\) this comprises 4,401 profiles. The [syndrome audit](check_syndromes.py) checks all even differences in individual systems at \(k=2,4,6\). It also confirms why the single-class binary argument must allow a special middle difference at 6. See [profile output](profiles.log) and [syndrome output](syndromes.log). Finite tests here supplement the proofs.

### Replay

From this directory, the four read-only checks are

```sh
for flags in '-I -B' '-I -O -B' '-I -B -W error'
do
  timeout -k 5 75 python3 $flags check_profiles.py || exit 1
  timeout -k 5 30 python3 $flags check_syndromes.py || exit 1
  (cd construction && timeout -k 5 30 python3 $flags verify.py) || exit 1
  timeout -k 5 30 python3 $flags construction/top_oracle.py || exit 1
done
```

For regeneration in a working copy see [the cyclic note](construction/CYCLIC.md). No complete witness, full-solution verification, or Lean formalization is claimed.

## Remaining question

The unresolved step is an unrestricted partition into \(p\) disjoint systems for some prime \(p\ge17\), or a proof that no such partition exists for **all** these primes. The calculations do not exclude a single \(S(15,16,32)\), and the constructive and symmetry restrictions do not apply to arbitrary partitions. The partial assignment leaves 601,037,006 blocks uncoloured.

