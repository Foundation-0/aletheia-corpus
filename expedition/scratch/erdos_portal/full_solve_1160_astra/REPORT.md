# Erdős #1160 — audit of Heugh v5 and an explicit even-order refinement

18 December 2026 · **STATUS=PRIOR_ART_VERIFIED_AND_HARDENED**

**Verdict.** I find the argument of [Aydin Heugh, v5](https://doi.org/10.5281/zenodo.24912759) mathematically complete with the conventional interpretations below. I found no missing order, failed essential constant, or substantive gap. Several literal statements need qualification. None changes a charge, an input to a computer check, or the theorem. This is a mathematical audit with machine-checked parts. The paper's line 755 reports no human expert review at the time of writing. I make no priority or peer-review claim.

**Quantitative result of this audit.** Write \(b(k)=g(2^k)\). For **every** \(k\ge13\) and \(n=2^a q\le 2^k\), \(a\ge1\), \(q>1\) odd, the following stronger comparisons hold.

| Odd part | Proven inequality |
|---|---|
| 3 | \(11g(n)\le b(k)\) |
| 5, 7, 9, 11, 13, 15 | \(25g(n)\le b(k)\) |
| At least 17 | \(1024g(n)\le b(k)\) |

In particular, **\(1000 g(98304)\le54 b(17)\)**, improving the deposited upper percentage 96.979542 to 5.4. Another consequence of the same method is
\[
  b(a+2)^{28}\ge 2^{a^2+28} b(a)^{28}\quad(a\ge64).
\]
These are upper bounds on competing counts and a lower bound on two-step growth. No claim of optimality is intended. They use Heugh's structural ideas, rederived and audited here, with changed estimates and two fresh implementations. The argument never invokes the conclusion of v5. Its independence is from that conclusion and the certificate code. It shares major mathematical lemmas with v5.

## What was checked

I first read the [prior receipt](../../full_solve_1160_receipt.txt) and [investigation](../full_solve_1160/REPORT.md). The version-specific metadata, [PDF](../full_solve_1160/heugh.pdf), [layout transcription](../full_solve_1160/heugh.txt) and [unmodified supplement](../full_solve_1160/supplement.zip) are there. The PDF and ZIP match the MD5 values in [zenodo.json](../full_solve_1160/zenodo.json). Their SHA-256 hashes are respectively
`5c9c7dcbfb9f56b74163943c6862a3fa9b08a7780d158c631a9766e45882ce60` and
`d5e59914b7e996aec1ace2aa959e4f9e1f21fbc960dfec61a4f79ffe719ddb12`.
There were no saved copies of the two eventual papers in that directory. I checked [Su–Xia, Corollary 8.10](https://arxiv.org/html/2610.11092v1) and [Li–Qiao, Corollary 1.5](https://arxiv.org/html/2610.14509v3) online. Both give eventual domination. Neither cited corollary gives the explicit starting integer needed here. No unspecified asymptotic threshold enters our proof.

Line numbers throughout use `nl -ba ../full_solve_1160/heugh.txt`, with the first title line numbered 1. The following three annexes are parts of this report and include the line-level derivations, script comparisons and external-source checks.

| v5 text | Audit and proofs |
|---|---|
| 1–182, 759–978 | [ROOTS.md](ROOTS.md) checks the quotient weights, spectral sequences, detecting subspaces, polar restriction, relative cocycles, orbit stabilizers and markings. It also proves the stronger growth estimate. |
| 185–368, 979–1175 | [CHIEF.md](CHIEF.md) checks the initial recurrence, all cofactor widths, interleavings, rank jumps, seeds, simple groups, quotient inventories and polynomial tails. It proves the factor 1024. |
| 371–758 | [PRIME.md](PRIME.md) checks the five primes and two composites, including the two representations of the involution sector, all depth and exponent boundaries, script shortcuts and signed sums. |
| 1178–1208 | References used in the respective annexes. The historical claims about machines and author review are disclosures. |

The [prior arithmetic log](../full_solve_1160/certificate_run_logs/replay_comparison.log) records 10/10 upstream replays, and the [GAP log](../full_solve_1160/certificate_run_logs/catalogue.log) records the small quotient inventories and catalogue values. I used these as documentary inputs, read the underlying programs against the derivations, and recomputed the new bounds below. I did not repeat the GAP classification. Neither oracle reads the archived scripts or accepts their output as its certificate.

### Findings that matter when reading the proof

* **35 and 61.** The increase by \(c\) concerns exponents of the 2-parts. The binary lengths of \(n\) and its next power of two differ by one.
* **123–130.** The Gaussian lower bound needs \(0\le k\le n\). With the separate zero convention the unqualified statement would fail at \([0;1]\). The relative tests ensure that the relevant plane exists. Where it need not exist, use the absolute branch.
* **775–776.** An arbitrary detecting space need not have dimension at most \(\mu\). The full top of \(C_4\times C_2\) is a counterexample to that reading. Select \(\mu\) vectors *in* it whose squares map to a basis, then take their span. That proves exactly the bound on the **minimum** dimension.
* **559–564, 573–580.** Apply the logarithmic index estimate only if \(D(d)-t\ge3\). Else use \(I\le2^{d^2}\). The program does. A negative equivariant saving may be replaced by zero since the ordinary marked count also applies for each prescribed odd action. Conjugacy in the kernel on the top gives uniqueness of that action lift. See [PRIME.md](PRIME.md).
* **1169.** Here \(S\) is the Sylow **2**-subgroup. An all-primes interpretation of the cyclic-index assertion would fail for \(C_3^2\). Only the 2-subgroup is used.
* **Constants.** No Sims upper constant, Pyber prescribed-Sylow bound, Hall–Senior table, Higman–Sims error term or explicit BNV enumeration constant occurs in v5. BNV supplies the problem reference and background. The coefficient \(2/27\) and correction \(-4/9\) are the explicit lower estimate from the quadratic-form construction at 132–153. The actual Hall arguments use Schur–Zassenhaus and a Fitting centralizer. Appendix D uses the simple-order multiplicity two, the two- and three-Sylow intersection results and a binary-log outer-order bound. [CHIEF.md](CHIEF.md) identifies their precise uses. Importing a classical asymptotic upper error at the near-powers would give no such comparison.

### Coverage in v5 itself

The order \(1\) and all powers of two follow by direct-product cancellation. For nonpowers take the least exponent \(m=a+c\), with \(c\) the bit length of the odd part. Orders through 2000 are covered separately. Among the 260,143 integers from 2001 through 262143 inclusive, 56 have odd part below 17, 260,084 pass the direct scalar test and the three exceptions are \(3^7,3^8,3^{10}\). For larger widths the split at \(m=19\) is exact. For \(c=5,\ldots,63\), the middle test runs to \(a=255\), and \(4c\le252\). For \(c\ge64\), \(a\le4c\) meets \(a\ge\max(256,4c)\). Odd orders have their own comparison. For small cofactors above 2000 the starting \(a\)'s for \(3,5,7,9,11,13,15\) are respectively \(10,9,9,8,8,8,8\). The ternary switch is at 64, the last finite exponent is 259, and the next is 260, where every required core exponent is at least 256. At \(q=3\) the analytic estimates actually overlap the finite ones. The [finite prime audit](PRIME.md) accounts for 1,256 prime and 504 composite comparisons. This covers the intermediate exponents as well as the eventual regime.

## Independent quantitative proof

Read the [small cofactor proof](SMALL.md), [wide cofactor proof](CHIEF.md) and [growth and structural lemmas](ROOTS.md) together. They use the standard group-theory inputs stated in the annexes. In particular they do not require an effective version of either arXiv asymptotic. The only small binary counts the ternary improvement imports are the totals through 512 and the rank-seven count 1,139 at 512. The small composite inventories can also be bounded by hand as shown in SMALL.md.

For \(n>4096\) the least exponent is at least 13, so the three rows of the table follow directly. For smaller even mixed orders, the [previous catalogue and 3072 argument](../full_solve_1160/REPORT.md) give an upper bound of 409,978,059 except at 3072. Multiplying this by 1024 still gives less than \(E(12)=1057757010876089922270\). At 3072 the previous bound times 11 is \(240957478790954958395<E(12)\). These facts extend every row to nonminimal endpoints by monotonicity of \(b\). Together with the prior odd-order argument and dyadic cancellation this yields the original all-orders comparison. The result is credited to the prior claim.

## Verification and limits

The two oracles are the four files with suffix **_a.py** and the four with suffix **_b.py**. The suffixes identify separate implementations with no shared source modules. They share the specification and the necessary mathematical and catalogue inputs. This was not a blinded exercise. In particular the author of the second early ternary implementation had seen the first while auditing it. Output validation, table export and mutation testing are separate from the computations.

Run the following in this directory on the supplied machine with Lean 4.37.1 and bubblewrap.

    timeout -k 5 3400 bash replay.sh

[parity.sh](parity.sh) runs isolated CPython with bytecode disabled in ordinary, optimized and warnings-as-errors modes. Each mode checks both implementations byte for byte against [early.txt](early.txt), [small.txt](small.txt), [growth.txt](growth.txt), and [wide.txt](wide.txt). All 24 checks passed, **R4 parity 3/3**. The hashes are recorded in [parity.log](parity.log). The two tables of small comparisons hash the concatenation of the two lowercase Python hexadecimal integers, including both 0x prefixes. The larger sweeps verify each inequality during execution and report coverage and selected extrema. They do not store a witness for every interior point.

[controls.py](controls.py) detected **34/34** local arithmetic and algorithm substitutions, recorded in [controls.log](controls.log). These are component-level tests. The AST scan of the eight core files finds zero bare assertions and zero floating-point literals or float calls. All ordinary divisions listed in the log have a Fraction operand, checked against the source. The rest use integer operations. No Python bytecode is written. The original supplement, which has bare assertions, remains in the previous directory as its unmodified ZIP. The temporary extracted copy was checked against the ZIP and removed. All compiled verification helpers run under timeout with a five-second kill grace. Parity runs and Lean builds use disposable PID namespaces. All worker sessions finished.

### Lean 4 scope

The four sources contain no sorry, admit, added axiom or native_decide. All four compiled and passed **leanchecker --fresh, RC 0** with the recorded Lean toolchain. [lean.sh](lean.sh) builds in a private temporary filesystem. The check is kernel replay. It does not certify the interpretation of the natural numbers as group counts.

| Module | What the kernel checks |
|---|---|
| [Early.lean](Early.lean) | The rank payment rule for arbitrary lists, the exact 53 ternary input comparisons including 98,304, and the resulting conditional bound. |
| [Growth.lean](Growth.lean) | The refined high-rank arithmetic, the full low-rank normalized inequality for eligible integer parameters including coverage of the subdivision, and combination of the two quarter budgets. |
| [Wide.lean](Wide.lean) | Cleared infinite margins, polar box test, initial maxima versus endpoints, both exceptional rank recurrences, rank summation, quadratic vertex and 59 inventory tests. |
| [Bridge.lean](Bridge.lean) | The other 160 exact early ratios, reserve aggregation, Arf recurrence, finite cover by subobject completions, pullback obstruction in terms of the projection, tail margins, and the conditional least-endpoint reduction for mixed orders. |

See [Early and Growth log](lean-first.log), [Wide log](lean-wide.log), [Bridge log](lean-bridge.log), and [export log](export.log). The checks in early_lean.py and bridge_inputs.py tie the two Lean tables to the two-oracle output. They run outside Lean. The final hypothesis-driven lemmas are not proofs of the hypotheses. The full chief-series and cohomology arguments, the small-group and simple-group input classifications, the derivation of input counts, and portions of the finite sweeps and analytic estimates remain paper or executable proofs. **The requested end-to-end Lean formalization of all new mathematics is incomplete.** The status records an affirmative mathematical audit and hardening of prior work, not a formal proof of Erdős #1160.
