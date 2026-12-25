# Verification of the dice results

Both proofs and the checks below were written and reviewed by the same Codex agent on 11 December 2026. There has been no independent review. A [Lean formalization](FORMALIZATION.md) of the finite construction and of the main recurrence statement was added later. Publication uses the [owner's temporary review exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264). The [source comparison](prior-art.md) distinguishes the two main questions and the two meanings of realizing a partial tournament.

## Checks on the finite construction

* Each die uses at most $6pm(n-1)=3/4$ of the available probability before assigning its zero outcome. A sign of mean $x$ uses nonnegative probabilities once $|x|\le1$.
* Only the intended two owners can have nonzero signed B count when the high totals agree. The D count must then have magnitude at least $r$, and rows A and B together require at least $r$ rolls too. This includes $r=1$.
* At the first possible time there are two choices of high sign and $r$ positions of the B roll. There are no unused rolls that could introduce a competing low digit.
* The cancellation step swaps the **whole sets** of B and C occurrences with their high signs unchanged. Both signed totals remain zero. The low signs are reversed at the same time. Swapping just one occurrence could spoil the high equality. The argument sums over the irrelevant later digits when an earlier digit decides.
* The integer representation preserves comparisons of sums, including carries, by a strict bound on the absolute value of all less significant digits. Uniform extra digits applied last preserve each win-minus-loss margin exactly. An upper bound on draw probability of $1/L$ suffices, even for several rolls, by conditioning on every extra digit except one.

## Exact sample calculations

With Python 3.12.3 run `python3 verify.py` from the result directory. The [program](verify.py) builds integer labels and integer face multiplicities, then convolves the same final dice afresh for each roll count. It checks all margins before the uniform draw-reduction step. A unit in the table is $2^{-100}$. All entries are exact.

| Dice | Pair | One roll | Two rolls | Three rolls | Four rolls |
| --- | --- | --- | --- | --- | --- |
| A, B, C | A vs B | 1 | −1 | 0 | — |
| A, B, C | A vs C | −1 | 0 | 2 | — |
| A, B, C | B vs C | 1 | −2 | 0 | — |
| A, B | A vs B | 1 | 0 | −1 | 0 |

The first three rows use the same set of three dice. The last row is a separate two-die example. The script exited successfully with the following output.

```text
3 dice, 3 roll counts: all 9 margins exact
2 dice, 4 roll counts: all 4 margins exact
```

SHA-256 of the program is `142b560b2334d374e97256baf00d8baef6d7b16de911718023251c68a5fb3126`. Neither theorem depends on the calculations.

## Checks on infinite recurrence

* A difference of independent rolls is bounded and integer-valued and independent copies give exactly the differences of the two roll totals. A tie in the comparison means equal directional probabilities. It does not require that a single play end in a draw.
* On folding the integral the factor on the $`j`$th arc is $\omega^{jb}$. With $|z|>1$ the kernel has a constant term and the terms $2z^{-k}$ for $k\ge1$. Thus $k\equiv b\bmod h$ is the surviving condition. For $b=0$ the constant term remains, giving the odd kernel. For other residues it disappears.
* The pole has residue 2. The small connecting arcs in the change of variables have angles tending to zero. Subtracting the pole leaves an analytic function. Its first nonzero even coefficient fixes the eventual sign by a Gaussian integral. The argument on the real axis is needed precisely when no such coefficient exists.
* For example, the law on $-2,1,3$ with probabilities $4/10,5/10,1/10$ has mean and third moment zero, span one and a nonzero fifth moment. The leading skewness test in this case gives no sign. The proof still forces an eventual strict comparison because the distribution is asymmetric.
* Analytic continuation in the proof only uses the two real branches on $v>1$. Their existence follows from strict convexity and the presence of both positive and negative support points. Sending the endpoints to infinity is used only for $0\lt b\lt h$, where both tails are integrable. At residue zero the kernel is already odd.

The result makes no assertion about infinitely many occurrences for dice with arbitrary nonlattice real labels.
