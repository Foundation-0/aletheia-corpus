# MLC audit comparison and Hilbert 16 (quadratic) survey

## Part A. MLC: `elliotglazer/mlc-audit` against Zenodo 25559520 / 25559521

Audit read at `242eef79`. Its README says "Private", so it is cited here and not quoted. Do not copy from it into public repositories.

### Answer

Two of the three defects are fixed in the newer versions. The third sentence is unchanged; I read it as a missing clarification, not a gap.

| Defect found by the audit | Newer version | Status |
|---|---|---|
| T p.156: continuation of a periodic point over parameters | Moved to paper N v3 (25559519) §10.8, near (10.26), pp. 50–51. Simple roots of the period equation form a finite covering of a simply connected region, so the covering is trivial. T v3 now cites N, Theorem 1.4(2). | **Fixed** |
| L10.1: the phase shift can leave `d' < n` | T v3 (25559521) p. 49 reduces to `d > 0` in place of `d ≥ n`; §10.5 enlarges `N*` so the margin exceeds `n + d`. | **Fixed** |
| L16.8: Cauchy estimate on a larger disk | The cited sentence is unchanged (T v3 p. 93). v3 adds a general clause to part (b) on `b_{j−1}(F(P))`. | **Text not edited** |

**On L16.8.** If the function is defined by evaluating forward at `F(P)`, and Lemma 16.7(c) supplies the point `P` on the larger disk, no inverse on the output side is needed and the estimate holds. That is my reading of the text. One sentence saying so would settle it, and the audit's repair still applies as written.

### Versions

| Record | Version | Date | Audited there? |
|---|---|---|---|
| 25559521 (T) | v3 | 2026-12-23 | no, audit used 25506943 v2 |
| 25559520 (P) | v4 | 2026-12-23 | no, audit used 25506930 v3 |
| 25559519 (N) | v3 | 2026-12-23 | no, audit used 25506946 v2 |
| 25542974 (constants) | v4 | 2026-12-22 | no |

These were the latest versions when checked. Neither the audit nor the papers mention each other's current version, so I cannot say the fixes were made because of the audit.

### Still open

- The L16.8 clarification above.
- Two checks our own audit left open, which the audit does not close because it covers older versions: 25559521 Lemmas 20.2 and 20.6 with Proposition 21.3, and 25559519 Lemma 10.2 with Proposition 10.3.
- Our verdict is unchanged: likely sound, unverified preprint.

### Tower majorants

- The constants supplement has the same definitions in v3 and v4; only names changed. The audit's table of 21 rows therefore carries over.
- Both the audit and the supplement reach height 32. The supplement attributes 14 levels to exponentials and 18 to rounding.
- Our audit's direct count is sharper: `C < T_14`.
- `TowerObstruction.lean` in `[REDACTED_SECRET:private_org_ref]` concerns an abc-type height certificate. It shares the word "tower" with the MLC bound and no operator. The ledger entry `KG-MLC-2` should stay an analogy.

## Part B. `plasma-ai/hilbert-16-quadratic`

Read statically at `6c587bdd`. Nothing was built or replayed.

### Statement

For real planar quadratic vector fields: every nest has at most 3 limit cycles, the total is at most 4, equality forces the distribution (3,1), and some field has exactly 4. So `H(2) = 4`. A corollary gives at most 3 cycles when `det DQ(z) ≤ 0` for some `z ≠ 0`.

### Layout and trust

| Item | Finding |
|---|---|
| Size | 5,839 Lean files, 618,224 lines; Lean 4.35.0 with Mathlib |
| Main parts | `FourCycles/` (the theorem), `chambers/` (4,853 modules, a separate project), `arithmetic/` (Python and a paper, outside verification) |
| Verification | `Challenge.lean`, `Solution.lean`, `comparator.json` with 3 theorems; second kernel (nanoda) enabled |
| Allowed axioms | the three standard ones, per its `comparator.json` |
| My text scan | 3 `sorry`, all placeholders in `Challenge.lean`; no `axiom`, `native_decide`, `unsafe`, `implemented_by` |
| Registry entry | PALOMAR-2026-12-14-000041 covers the limit-cycle theorems at commit `01071278`, not `chambers/`, the paper or the Python |
| Licence | 0BSD for the software |

`comparator.json` lists no `definition_names`, and definitions in `Challenge.lean` are repeated in the solution. That makes it a good large test case for Deliverable 3.

### Operators

| Step | From → to | Mechanism |
|---|---|---|
| 1 | four cycles in one nest → a normalized parameter family | case split on the discriminant (`reduction_by_discriminant`) |
| 2 | family → an orbit with a degenerate return map | maximize one coefficient (`selection`); first two displacement derivatives vanish, third is `≤ 0` |
| 3 | degenerate orbit → contradiction | energy and flight-time comparison gives third derivative `> 0` (`single_orbit`) |
| 4 | one nest → the plane | `two_nest_distribution` and `good_two` |
| 5 | lower bound | an explicit rational perturbation of Shi's system, with trapping annuli |

### Bridges

**None found.** This comes from reading statements and structure, not from an exhaustive search.

- `quotient-lp-bounds`: a Dulac function and a graph potential both control the sign of a sum around a closed loop. One is an integral over a continuous flow, the other a finite linear program. No finite quotient appears in the proof. Analogy only.
- `math0`, `incentre-lattices`: no shared operator found.
- Practical use: its comparator setup as a scale test for the `claims-lock` layer.
