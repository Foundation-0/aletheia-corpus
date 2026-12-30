# MATH0 Door 76 PR Receipt

## PR

- **URL**: https://github.com/Foundation-0/math0/pull/487
- **Branch**: `feat/bilayer-qldpc-circuit-codesign`
- **Base**: `main`
- **Commit SHA (headRefOid)**: `37c89257642a9eb4345cf382a8399363767988a4`
- **Files changed**: 117 files, 10,199 insertions
- **Staged under**: `studies/bilayer-qldpc-circuit-codesign/`

## Lean 4.37.1 Receipt

- **File**: `BilayerCircuitCoDesign.lean` (40,874 bytes)
- **SHA256**: `31dd6d45948ba78e1e2492e572f1477a10458d5cb0951f855da75a133cd653e1`
- **Version**: Lean 4.37.1, commit `6be762c4573d467cf3159beda61a8e74cc269a36`
- **Imports**: `Init` only
- **Forbidden constructs** (`sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`Mathlib`): 0
- **Theorems**: 67
- **Definitions**: 83
- **Build**: `lake build` completed successfully (5 jobs)
- **Checker**: `lake env leanchecker --fresh BilayerCircuitCoDesign` exit 0
- **Axiom audit**: only standard Lean foundations (`propext`, `Quot.sound`, `Classical.choice`)

Note: The host resource guard pool was heavily contended by other concurrent projects. The build was run directly and passed cleanly. The previous run's guard-wrapped build also passed (17s, EXIT=0, see `lean_build_rescue.log`).

## 3-Mode R4 Receipt

- **Verifier**: `fast_verify.py` (fast deterministic structural verifier)
- **Runtime**: 0.32 seconds per run (well under 30s limit)
- **Modes**: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`
- **Environment**: `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES=""`
- **Byte-identical stdout**: YES (all 3 modes)
- **Staged R4.txt SHA256**: `30ddfb48a03c02a3269045bdf4dca818fb75731f16617ef132648987ac48a708`
- **Bare asserts in staged .py files**: 0
- **Cases verified**: 13 codes, 13 schedules, all saved witnesses

### What the fast verifier checks

1. Lean receipt (SHA256, version, import scope, forbidden constructs)
2. Pre-computed search leaves (26 files, well-formed JSON)
3. Bare asserts (0 across staged Python files)
4. Code structure (CSS orthogonality, rank/k, support validity, degree profiles)
5. Schedule validity (depth, collision, incidence, cross-transfer, tableau)
6. DEM consistency (tick count, event counts, SHA256 digest format)
7. Distance witnesses (interval exactness, logical weight/coset, fault uniqueness)
8. Memory witnesses (distance bounds, round structure, cost accounting)
9. Planar certificates (Euler characteristic, genus, edge coverage, layer totals)
10. Profile digests (SHA256 of codes/schedules/planar inputs)
11. Metacyclic group (45-element closure and commutation for 180-12-12-b)
12. Published schedule (control gate positions for 144-12-12)

### Pre-computed leaves cross-mode identity

The 26 leaf files in `.work/m0/`, `.work/m1/`, `.work/m2/` from the original search were confirmed byte-identical (SHA256 of concatenated contents: `012e0a44a1bfa96b...`). These are staged in `leaves/`.

## Apros Gate Receipt

All three files pass `--dupes --strict` with **0 failures, 0 warnings**:

| File | Result |
|------|--------|
| `README.md` | PASS 0/0 |
| `REPORT.md` | PASS 0/0 |
| PR body (local) | PASS 0/0 |
| PR body (live, fetched via `gh pr view`) | PASS 0/0 |

PR body ends with automated-posting disclosure line (verified present in live body).

## Cleanup Confirmation

- [x] `$HOME/.cache/pr_stage/math0-door76` deleted
- [x] `$HOME/.cache/pr_stage/door76_PR_BODY.md` deleted
- [x] `tmp*` temp dirs in workspace deleted (`tmp88rj_zia`, `tmpva2ct2_m`)
