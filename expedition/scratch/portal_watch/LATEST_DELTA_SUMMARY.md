# LPI-140 Delta Summary — fc & atlas-lean

**Sweep time (UTC):** 2026-12-22T~16:00Z · **Baseline:** 2026-12-22T13:59:13Z

## Exact counts

| Repo | New commits (main) | Newly merged PRs | Newly opened PRs | Updated open PRs | Open PR total (prev → now)* |
|------|--------------------|------------------|------------------|------------------|------------------------------|
| formal-conjectures | 0 | 0 | 31 | 29 | 2895 → 1798 |
| atlas-lean | 0 | 2 | 2 | 98 | 26027 → 23493 |

\* search-API totals are noisy; trust the new/updated counts, not the totals delta.

## Collision Alerts

**0.** No commits or PRs touching our 14 active Erdős targets (#151, #195, #243, #273, #311, #361, #600, #616, #628, #642, #644, #686, #1056, #1082).

**Pillar signals (4, all atlas open PRs):** #56200 (lattice isoperimetric), #42116 (lattice half-period j-fibers), #43520 (Klein–Gordon Gaussian), #42130 (optimal accepting sets / Bell-type combinatorics).

## Top high-signal items

1. atlas #56200 — Lattice isoperimetric bound for finite sets (open, updated)
2. atlas #42116 — j-fibers from lattice half-period values (open, updated)
3. atlas #43520 — Klein–Gordon with Gaussian initial velocity (open, updated)
4. atlas #42130 — Optimal accepting sets of fixed size (open, updated)
5. atlas #59524 — sector radial Euler basis (MERGED 15:20Z)
6. atlas #59803 — subresultant truncation lemma (MERGED 14:51Z)
7. fc #11283 — Erdős Problem 993 intake (new open PR)
8. fc #11291 — Stein Fourier restriction conjecture (new open PR)
9. fc #11288 — Sierksma's conjecture / Tverberg (new open PR)
10. fc #11287 — Sinai standard-map entropy conjecture (new open PR)

fc activity is almost entirely new conjecture-formalization intakes (31 new PRs); no merges, no main-branch commits on either repo.

## Next-sweep watermark

- fc: main `e67fd72ee1f47cc0f1056536be90f642ba124d55` · latest merged PR 10086 · latest open PR 11291 · open total 1798
- atlas: main `7498ee4815af2f3e81214856ed624b3d4efc6377` · latest merged PR 59803 · latest open PR 61629 · open total 23493
- Baseline timestamp for next sweep: this sweep's generation time (stored in `fc_atlas_watermark.json`)
