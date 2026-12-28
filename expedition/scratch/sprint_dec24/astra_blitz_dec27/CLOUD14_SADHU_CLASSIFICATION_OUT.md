# Wave 2 — Unbounded defect proved

**Sadhu’s Conjecture 9.1 fails by an unbounded amount.** I also found an earlier counterexample on ten points and established failures for the Witt design.

[**Complete Markdown report, proofs, Lean source, Python verifier and three-layer Why-Peel**](https://chatgpt.com/space/page_b4650885af5081918244496f2d9e7534)

## 1. Earlier exact counterexample

\[
\boxed{z(10,25;3,2)=100}
\]

Here \(\lambda=1,\ c=5\). The conjecture predicts 102, giving **defect 2**. This is the earliest possible failing \(c\) for \(m=10,s=3\), since \(c=2\) is guaranteed by Sadhu’s Theorem C.

## 2. Unbounded defect

For \(m=4^r,\ r\ge2,\ s=3,\lambda=1\), take the largest eligible \(c\). The new local rounding obstruction gives

\[
\boxed{\Delta>\frac{8\binom m2-520}{210}}
\]

where \(\Delta=\operatorname{Rom}-1-z\).

Consequently, the defect grows at least quadratically in \(m\).

| \(m\) | \(s\) | \(\lambda\) | \(c\) | Predicted | Proved upper bound | Minimum defect |
|---:|---:|---:|---:|---:|---:|---:|
| 13 | 3 | 2 | 83 | 294 | 293 | 1 |
| 16 | 3 | 1 | 83 | 282 | 279 | 3 |
| 64 | 3 | 1 | 6248 | 20836 | 20761 | 75 |
| 12 | 5 | 1 | 78 | 354 | 352 | 2 |
| 12 | 5 | 1 | 83 | 326 | 322 | 4 |
| 12 | 5 | 1 | 88 | 298 | 292 | 6 |
| 12 | 5 | 1 | 93 | 270 | 262 | 8 |

**The Witt design does give counterexamples.** Its 132 hexads and all 792 five-subset multiplicities were independently verified.

## 3. New exact two-parameter family

For every \(i,j\ge0\),

\[
\boxed{
z(10,52+30i+36j;3,5+i+3j)
=252+120i+180j
}
\]

This family attains the conjectured value. Both bounds passed Lean verification.

There is also a complete classification at the last eligible deficiency \(c=18\lambda-1\) on ten points. The conjecture holds **if and only if \(3\mid\lambda\)**.

## 4. Verification status

| Check | Result |
|---|---|
| Lean 4.37.1 | Passed |
| `import Init` only | Passed |
| `sorry`, declared `axiom`, `native_decide` | 0 |
| Independent integer Python verifier | Passed |
| \(m=10,\lambda=1,\ldots,8\) sweep | 216 cases |
| Certified equalities | 152 |
| Certified failures | 10 |
| Remaining undecided | 54 |

The Lean source proves the universal rounding inequality, its weighted combination, the Witt upper-bound lemma from explicit incidence hypotheses, and the exact ten-point families. The unbounded-growth argument and endpoint classification have mathematical proofs, with separate integer verification of the finite certificates.

**The complete classification across every parameter remains unfinished.** The linked report distinguishes exact values, certified exclusions and unresolved intervals throughout.