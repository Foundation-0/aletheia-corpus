# LPI-140 Live Delta Report — formal-conjectures & atlas-lean

**Sweep generated (UTC):** 2026-12-22T~16:00Z (see watermark for exact)
**Baseline (previous sweep):** 2026-12-22T13:59:13Z
**Repos:** `google-deepmind/formal-conjectures` (fc), `facebookresearch/atlas-lean` (atlas)

## Counts since baseline

| Repo | New commits on main | Newly merged PRs | Newly opened PRs | Updated open PRs | Total open PRs (prev → now) |
|------|--------------------|------------------|------------------|------------------|------------------------------|
| fc   | 0                  | 0                | 31               | 29               | 2895 → 1798*                 |
| atlas| 0                  | 2                | 2                | 98               | 26027 → 23493*               |

\* Total-open counts come from the search API and are known to fluctuate / disagree with the previous sweep's method; treat deltas with caution. The prior watermark recorded 23,447 for atlas earlier; the search API now reports 23,493.

**No new commits landed on either `main` branch since baseline** (latest main SHAs unchanged: fc `e67fd72ee1f4…`, atlas `7498ee4815af…`).

## Collision Alerts (active Erdős targets)

**NONE.** None of our 14 active targets (#151, #195, #243, #273, #311, #361, #600, #616, #628, #642, #644, #686, #1056, #1082) were touched by any new commit, merged PR, or new/updated open PR in this window.

## Pillar / High-Signal Signals (4)

All on **atlas-lean**, all in updated-open PRs (no merges, no target collisions):

| PR | Title | Signal |
|----|-------|--------|
| #56200 | Lattice isoperimetric bound for finite sets | lattice pillar |
| #42116 | Compute the j-fibers from the three lattice half-period values | lattice pillar |
| #43520 | Solve the line Klein–Gordon problem with Gaussian initial velocity | Gaussian (discrete Gaussian / harmonic analysis) |
| #42130 | Classify optimal accepting sets of fixed size on a labelled sample | Bell numbers / combinatorics of finite sets |

## Newly merged PRs (atlas-lean, 2)

1. **#59524** — `[analysis] Add the sector radial Euler basis and bounded-end selection` (merged 2026-12-22T15:20:07Z)
2. **#59803** — `[algebra] Add the last-column truncation lemma for subresultants` (merged 2026-12-22T14:51:03Z)

No merges on formal-conjectures.

## Newly opened PRs — formal-conjectures (31, all "formalize X conjecture" paper intakes)

Notable new conjecture formalizations (none on our target list):
- #11291 Stein's Fourier restriction conjecture
- #11290 Mader's conjecture on connectivity
- #11289 Mahler's Cantor set problem
- #11288 Sierksma's conjecture on Tverberg partitions
- #11287 Sinai's positive entropy conjecture (standard map)
- #11285 Wirsing's conjecture
- #11286 Vizing's independence conjecture
- #11284 Holroyd–Talbot conjecture
- #11283 **Erdős Problem 993** (unimodality of f…) — new ErdosProblems entry, not one of our 14 targets
- #11281 Linnik–Selberg–Kloosterman conjecture
- #11278 Higman's unitriangular conjecture
- #11279 Albertson–Berman conjecture
- #11277 Merino–Welsh conjecture
- #11276 Smith's longest cycles conjecture
- #11275 Saari's conjecture (Newtonian n-body)
- #11274 Poonen's conjecture (rational periodic points)
- #11271 Charney–Davis conjecture
- #11270 Vizing's planar graph conjecture
- #11269 Olsson's conjecture
- #11268 Kobayashi hyperbolicity conjecture
- #11267 Rota's unimodality conjecture
- #11266 Golomb–Welch conjecture
- #11265 Stanley's matroid h-vector conjecture
- #11264 L'vov–Kaplansky conjecture
- #11263 Hajós's cycle decomposition conjecture
- #11262 Transitive algebra problem
- #11261 Segre's MDS conjecture
- #11272 Valiant's VP vs VNP (Wikipedia)
- #11282/#11280/#11273 chore Palomar-link PRs (ErdosProblems 1149, 877, 606)

## Newly opened PRs — atlas-lean (2)

- #61629 — Narrow two lower bounds, drop claim that a class has no proper le[a]… (TGD/complexity)
- #61628 — Restrict two complexity bounds for guarded TGDs to a fixed set of TGDs

## Top high-signal items (ranked)

1. atlas #56200 — Lattice isoperimetric bound for finite sets (lattice pillar)
2. atlas #42116 — j-fibers from lattice half-period values (lattice pillar)
3. atlas #43520 — Klein–Gordon with Gaussian initial velocity (Gaussian pillar)
4. atlas #42130 — Optimal accepting sets of fixed size (Bell/combinatorics pillar)
5. atlas #59524 (merged) — sector radial Euler basis (analysis)
6. atlas #59803 (merged) — subresultant last-column truncation (algebra)
7. fc #11283 — Erdős Problem 993 formalization intake (adjacent to our Erdős tracking, not a target)
8. fc #11291 — Stein Fourier restriction conjecture
9. fc #11288 — Sierksma's conjecture (Tverberg)
10. fc #11287 — Sinai standard-map entropy conjecture

## Watermark (next sweep baseline)

Recorded in `fc_atlas_watermark.json`:
- fc: latest main `e67fd72ee1f47cc0f1056536be90f642ba124d55`, latest merged PR 10086, latest open PR seen 11291, total open 1798
- atlas: latest main `7498ee4815af2f3e81214856ed624b3d4efc6377`, latest merged PR 59803, latest open PR seen 61629, total open 23493
- New baseline timestamp = sweep generation time (UTC)

## Notes / caveats

- Commit list endpoint does not return touched-file lists; file-level scanning was limited to commit messages (no target collisions found either way in messages).
- Open-PR totals via search API are noisy; velocity comparisons should use new/updated counts instead.
- Raw data: `delta_raw.json` in this directory.
