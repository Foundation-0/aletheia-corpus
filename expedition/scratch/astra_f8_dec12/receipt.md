# Frontier-8 | 12 December 2026 | Audit receipt
[Full technical report and unsent reviews](REPORT_ASTRA_F8_SOLVED_CONJECTURES_DEC12.md) · [Evidence hashes](astra_f8_dec12/SHA256SUMS)
N0 denotes an existing-scope check, N1 a local result relative to a pinned source. No N2 priority claim or new Lean verification.

## Single submission
- [#1739](https://github.com/1337isnot1337/solved-conjectures/pull/1739) moved from conflicting `3b8f88204` to `ae09780ef` on `46484a501`, then to `459e7e1de357099dc7e7a5e6db19cfecf0d27d22` on `8b9b4119d` after #1400 changed main.
- N0 VERIFIED locally. GitHub reports OPEN, MERGEABLE, BLOCKED. Test merge `b2fe5569a` matches tree `d372765b1`. Zero comments or reviews. All five hosted runs require action.
- Six entry points gave identical outputs in three isolated modes. Aletheia passed 43 changed files. README, Lean docs, GitHub math, 32 tests and 1,393 pages / 255 results passed.
- Six-speed ran uncached once on the first head. Both heads replayed 145 primes / 233,125 rows in three modes. Public catalogue still showed `080f6dbb8` and 254 entries.
- Exit inventory at 09:25 UTC found 424 distinct fresh commits, 304 on research `c09a07fae`, 207 review refs, 210 open PRs and 595 issues. [Top 25](astra_f8_dec12/close/top25.tsv). All other reviews are private.

## Mathematical findings
- N1 STRENGTHENED · BEC `46484a501`. [Pool proof](https://github.com/orda-aska/solved-conjectures/blob/459e7e1de357099dc7e7a5e6db19cfecf0d27d22/results/bec-matched-triangle-factors/COLOUR-POOLS.md) allows linearly many red colours at fixed quotient degree and bounded nonmatching interfaces. Both parities. Unrestricted BEC remains open.
- N1 BUG_FOUND · repaired donor counts and smaller-core padding in #1739. Separate #1752 `a3cc610f8` and #1758 `4a6ac0528` retained. Among 1,344 small graph pairs only the cube against $C_3\sqcup C_5$ fails, outside both gates.
- N0 VERIFIED · #1400 `8b9b4119d`. All 4,848 independent mixed-seam window comparisons agreed. The graph construction is conditional.
- N0 PARTIAL · #1721 `c41d1c6f0` → #1768 `6e73e30b6`. Three four-graphs give $n^{9/4}/(\log n)^{3/4}$ in order. Checked collision exponents and 83,382 tuples.
- N1 BUG_FOUND · worker33 `605fba25b`. Binary columns $(1,2,4,1,8)$ break the marked rank step and arbitrary labels. Restoring parent rank control and coherent circuit labels repairs the restricted proof.
- N1 STRENGTHENED drafts · #1749 Goodman `987fbd6db`, $15(p-1)$ suffices in place of $20(p-1)$ for polynomial compositions. The checker fails isolated import. New research `68986d836` claims all indices for sufficiently large degrees. #1746 planar `4417bb753`, half-integral witnesses for every even $n\ge22$.
- N0 PARTIAL · #1748 correspondence `b288fee38`, exact joint survival and a local-multiplicity extension to review. #1754 Blázsik–Lemons `6915b4ef1`, even-matroid exchange verified, unrestricted case open.
- N1 STRENGTHENED drafts · worker19 `1b7c93161` polynomial differences, worker33 `e1526be43` logarithmic saving, #1750 `678f7af3b` uniformity 24,025, #1751 `162ae9b53` binary profiles.
- N0 VERIFIED at stated steps · worker10 `fd340f214` boundary, Grekos `29bc8526f`, Yan–Peng `7691f878c`, #990 `f74e5fdc6` 257 simplices and #1567 `5da8e048f` 37,959 edges.

## Operator transfers
- N0 OBSTRUCTION · #1737 `15ae92448` is a fast dense block sum. Below $p=1024$ forced compression maps a squared norm of two to zero or four. No direct SiliQuant E8 or Hone-X upgrade.
- N1 STRENGTHENED draft · seven Walsh layers and one boost suffice under a revised schedule. The explicit sufficient dimension constant remains impractical.
- N0 VERIFIED conditionally · Hone-0 shortlist gaps above $2\varepsilon$ plus exact rescoring. Caelis triple-span control bounds normalised Gram determinants. Crop leakage and radial thresholds have exact counterexamples.
- N1 PARTIAL · transfer parent-rank checks to aletheia #96 restrictions, cut prices to math0, mask intersections to ground0 and alternating-cycle uniqueness to CAD. Full pair energy must remain in point-charges.

