# Spherical Riesz critical points · 12 December 2026

[PR #38](https://github.com/Foundation-0/point-charges/pull/38) · `feat/krawczyk-riesz-critical-points` → `main`
Commit `4e67a85405f265f553bdcdaf64f2a5e314419f82` on `7859368`. One commit, 12 added files, 1,717 insertions, no deletions.
All files are under `studies/krawczyk-riesz-critical-points/`. No overlap with PRs #36 and #37. Workflows unchanged.

## Certified results

| Sphere | Problems | Strict minima | Index 1 | Index 2 |
|---|---:|---:|---:|---:|
| S² | 58 | 72 | 58 | 56 |
| S³ | 16 | 23 | 16 | 16 |
| S⁵ | 3 | 3 | 3 | 3 |
| Total | 77 | 98 | 77 | 75 |

- 250 Krawczyk boxes, maximum row norm below 10⁻⁸. Inertia and incongruence modulo orthogonal maps and permutations checked within each problem.
- Twenty problems have competing minima. For 16 Thomson charges, the gap lies in [8698659799, 8698659800] / 10¹².
- Uniform continuation, separated distances and a strictly positive gap derivative prove a unique energy crossing for each of two pairs on S².
- N=16, starts 4 minus 12, s in (8760139, 8760140) / 2²⁰. Endpoint gaps × 10¹² lie in [−20866, −20865] and [168003, 168004].
- N=19, starts 178 minus 34, s in (445702772, 445702773) / 2²⁴. Gaps × 10¹² lie in [−1027463, −1027458] and [276383, 276387]. Start 34 stays asymmetric. Start 82 is lower at both endpoints.
- Simplex bipyramids on S², S³ and S⁵ change index from zero to 2, 3 and 5 in (k, k+1) / 2²⁴ for k=354789849, 495651722, 845467902 respectively.
- The seven-point pentagonal bipyramid changes index from zero to two at s=2. It is singular there and at log energy. An unpinned octahedron supplies an exact rotational null mode.
- These are local lower bounds. No exhaustion, global optimum or saddle connectivity is claimed. The standard log, Coulomb and s=2 searches found competing S² minima among N=15–20 only at 16. The smallest gaps used tuned exponents.

## Verification

- `bash studies/krawczyk-riesz-critical-points/check.sh --full` passed in 122.85 s, maximum child RSS 80,440 KiB. CUDA disabled and bytecode suppressed.
- Isolated Python, optimised Python and warnings-as-errors all passed. Python 3.12 also passed the default study check. Study pytest passed 25/25.
- Strict optimised C11 and ASan/UBSan generated identical boxes across 22,131 starts. No warnings or sanitiser errors. About 3,275 starts per CPU second optimised.
- Independent local Arb diagnostic agreed on projected gradient containment, ambient constrained inertia and energy overlap for all 250 boxes.
- Existing interval, rejection, known-case and certifier scripts passed. Arb counts 4, 9, 24, 29, 44 before and after byte-identical regeneration. Peak regression RSS 82,064 KiB.
- Two legacy scripts call sys.exit during pytest collection, so they ran directly. The study is exercised locally because the existing workflows do not invoke it.
- [GitHub checks](https://github.com/Foundation-0/point-charges/pull/38/checks) pending at 2026-12-13 01:37 UTC. Python analysis passed. Actions analysis, verify and Juno remain queued. Combined CodeQL is neutral pending Actions analysis. No failures.
- GitHub runner wait exceeded two hours. End-to-end time exceeded 20 minutes. Local verification stayed within budget.
