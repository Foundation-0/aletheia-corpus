# Prior-art audit summary: Erdos #23 odd-girth>=7 (N^2/49) and C5-density (N^5/60000)
Budget-limited audit (9 searches + 1 arXiv API fetch, abstracts/snippets only, no full-text reads). Absence of a hit is NOT proof of absence.
Scale: N0 = already in literature, N1 = partial/weaker/asymptotic prior art exists, N2 = no prior art found.

| Item | Claim | Status | Closest prior art |
|---|---|---|---|
| Thm A | odd girth>=7 => D_2 <= N^2/49, all densities | N2 (no hit) | EFPS 1988 (1/18); BCL 2021 (1/23.5, density tails) |
| Thm B | triangle-free, #C5 <= N^5/60000 => D_2 <= N^2/25 | N2 (no hit) | HHKNR 2013 (max C5 count only); BCL 2021 |
| Obstruction | 38-weight pseudo-distribution blocks order-5/6 rows at 93/2000 | N2 (no hit) | arXiv 2606.28041 (order-10 certificate, withdrawn) |
| Lean | zero-import Lean 4 proof of A+B (Erdos23Bounds.lean) | N2 for A/B; N1 for method | arXiv 2607.23500 (Lean flag algebras, other bounds) |

Key facts found:
- Erdos #23 (N^2/25 for triangle-free) is still open; best general bound is N^2/23.5 (Balogh-Clemen-Lidicky, arXiv 2103.14179), conjecture known for density <=0.2486 or >=0.3197.
- No source found stating D_2 <= N^2/49 for odd girth >=7 or any C5-free/odd-girth-7 bipartiteness theorem.
- No source found giving an explicit #C5 threshold implying D_2 <= N^2/25.
- arXiv 2606.28041 v1 claimed N^2/25 for N=5n, n<=40 via order-10 flags; withdrawn as invalid. Relevant caution for any flag-SDP claim.
- HHKNR (pentagon theorem) bounds #C5 from ABOVE; it does not address D_2.
- No Lean formalization of Erdos #23 or these bounds found; Lean flag-algebra tooling exists (2607.23500, 2607.12461).
Lean novelty status: no prior Lean 4 proof of Thm A/B found; method (SDP certificate checked in Lean) is NOT novel in kind.
Unchecked: full text of EFPS 1988, Sudakov 2007 and Norin-Yepremyan; Erdos-problems site / formal-conjectures repo; 2507.17492.
Recommendation: claim "no prior art found in a limited search", not priority. Verify Thm A against EFPS full text before asserting novelty.
See PRIOR_ART_ERDOS23_FULL.md for citations.
