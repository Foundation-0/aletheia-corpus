**The finite gap is closed.** Every rank from 8 through 36 requires strictly more than \(2r+3\) rows.

There is an important distinction between the displayed matrix problem and the geometric residual in [#203](https://github.com/Foundation-0/math0/pull/203). Their Schur denominators are \(n\) and \(n-2\), respectively.

## Exact spectrum

| Rank | Displayed matrix | Hilbert–Book geometry |
|---|---:|---:|
| 8 | 23 | 25 |
| 9 | 25 | 27 |
| 10 | 26 | 28 |
| 11 | 28 | 29 |
| 12–14 | \(2r+5\) | \(2r+6\) |
| 15–16 | \(2r+5\) | \(2r+5\) |
| 17–19 | \(2r+4\) | \(2r+5\) |
| 20–36 | \(2r+4\) | \(2r+4\) |
| 37–41 | \(2r+3\) | \(2r+4\) |
| ≥42 | \(2r+3\) | \(2r+3\) |

**Last exceptional ranks**

- Displayed matrix — \(r^*=36\), with \(n_{\min}(36)=76\).
- Hilbert–Book geometry — \(r^*=41\), with \(n_{\min}(41)=86\).

The construction absorbs the second moment by completing a square, leaving only two varying correction rows. A weighted combination of coordinate and all-ones tests supplies matching lower bounds.

## Verification

- **61 Lean theorems** across eight pure-`Init` modules.
- Warnings-as-errors, sequential verbose replay and fresh replay passed.
- All 39 public theorem dependencies stayed within the three permitted axioms.
- **12 identical oracle runs** covering 80 matrices, 3,752 rows, 1,661 positive leading minors and 320 rejected controls.

Lean covers the displayed problem through rank 36 and the \(n-2\) matrix problem at every positive rank. The README supplies the centred tail argument, real-vector extension and geometric application of #203.

## Local staging

- **Branch** `feat/hilbert-book-small-ranks-closure`
- **Commit** `a92b588ed832f47e839b18a4894ea1eacf3db4ca`
- Clean working tree, requested authorship, zero `.olean` files. **Nothing pushed.**

[Study and proofs](file:///tmp/pr_math0_astra_hilbert_small_ranks/studies/hilbert-book-small-ranks-closure/) · [PR body](file://[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/local_astra_4_hilbert_gap/PR_BODY.md) · [Headliner](file://[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/local_astra_4_hilbert_gap/HEADLINER_ENTRY.json) · [Findings](file://[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/local_astra_4_hilbert_gap/FINDINGS.md) · [Explicit matrices and minors](file://[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/local_astra_4_hilbert_gap/matrices.jsonl)