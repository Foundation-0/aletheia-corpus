# Exact boxes, exceptional points and the Steklov gap

[PR #49](https://github.com/Foundation-0/continuum/pull/49) · `feat/exact-box-krawczyk-continuum` → `main`
Head `6f700ffa5760ef4621b91f69306cd843f7a1040d` · base `54c63b44ab907c9a72f3df696d4fcb01c4f0bdb4`
One commit, 10 added files, 1,916 insertions, zero deletions. Nine study files and one path-filtered workflow.
Reviewed the root, table, both operator packages, six studies, workflows and 16 open PRs before coding.
No changes to existing packages, studies, periodic table or site.

## Exact results

- Both unit-square dimers pass all six binary64 and rational grids at 16², 32² and 64².
- First broken points (43,73)/128 and (91,21)/128 have Hermite determinant −1/262144 and inertia (1,1,0).
- Entire coupled subrectangles have determinant ≤ −1/524288. The first stable quarter-square has lower bound 115327/262144.
- The trimer cover has 32 positive leaves with minimum lower bound 585887/262144. The unit cube midpoint gives −25/4.
- Repeated roots and exhausted subdivisions may be unresolved. Positive definiteness certifies simple real roots.
- Scalar EP2/EP3 norms 4 and 24 fail. Augmented determinants −4 and −12, contraction norms 8/65 and 35/128.
- The EP2 discriminant contracts at 4/65. The EP3 cusp has zero discriminant gradient and sign governed by 32a³−27b².
- New feedback from the table’s 144/31 shift isolates four equilibria. Three are positive, two attract with squared multiplier 580/961.
- Six-site periodic and layered resistor and elastic floors beat Weyl 0, the cut estimate and the one-endpoint floor 5/3.
- Height 3/2 gives 50/21 vs gap 29/12. Alternating 3/2,2 gives 200/93 vs 8/3.
- At height 2, M in [2,12/5] attains 8/3. M=3 drops to 50/21. False M=4/3 at height 3/2 is refused.
- Scope is fixed polynomial families and finite networks. The common elastic tensor splits into soft and stiff channels.

## Verification

- `bash studies/exact-box-krawczyk-compiler/check.sh` passed on Python 3.11.18, 3.12.16 and 3.14.8.
- Three modes per build, `-I -B`, `-I -O -B`, `-I -B -W error`. Byte-identical JSON, independent C and Fraction comparisons.
- Strict GCC 16.2.1 C11, warnings as errors, optimised and ASan/UBSan checksums agree. No sanitizer reports.
- Clean archive replay, 1,334,368 Hermite boxes at 66,903,622/s and 524,288 Krawczyk refinements at 19,851,051/s.
- Archive study plus periodic-table checks in three modes and existing test suite passed in 28.03 s, 67,716 KiB peak child RSS.
- CPU only, bytecode disabled. Certificate SHA-256 `7db4557d2019a070ac319911d0c7c20bf24396774d4bf03789b2fadfe496165f`.
- Local and remote added paths, head, PR prose and add-only diff checked. `git diff --check` clean.
- [GitHub checks](https://github.com/Foundation-0/continuum/pull/49/checks) at 23:53 UTC · 0 passed, 0 skipped or neutral, 0 failed or cancelled, 26 pending. [Study job](https://github.com/Foundation-0/continuum/actions/runs/49041950352/job/150850215139).
