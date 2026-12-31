# Ship Receipt: Erdős 36 Minimum Overlap -> Foundation-0/math0

## PR

- URL: https://github.com/Foundation-0/math0/pull/532
- Number: 532
- Branch: `feat/erdos36-minimum-overlap-structure`
- Head commit: `d67681e681eeb59cf58381874c8599a4aa668749`
- Base: `main`
- State: OPEN

## CI Checks

| Check | Result | Duration |
|---|---|---|
| CodeQL | pass | 3s |
| Analyze (actions) | pass | 51s |
| Analyze (python) | pass | 6m14s |

All checks green. No failing checks.

## Hashes

- `erdos36_certificates.json` SHA-256 (immutable, source + staged + fresh clone): `84a6e2f584bb0e1ed5739ed8451238701512c8958b706076e2aa4be7a6f9a401`
- Source `R4_RECEIPT.json` SHA-256: `a2fe4536a574713087db933f1db4199d31fffcdc34837b64ec8d8c6d77333d60`
- Source `SHA256SUMS.txt` SHA-256: `5c8c69799b79995485342934ff047cd6f00ce2b4e7e334de2f88d5f9a62d8b76`
- PR-tree `R4_RECEIPT.json` SHA-256: `c348e4d5a29b77cf442388d3b05b5c6e1725a7184e0c2d8c9f313b8874f20f3b`
- PR-tree `SHA256SUMS.txt` SHA-256: `01cab515d6eea8d1e02431ec739f036b501ed84daf1c7cd9d78969ec9aa87f7b`

## Source Directory R4 Replay

```
R4 PASS: 106 checks, 204 mutants killed, 3 modes, 32 usage tests, 157 printed values, 522 text changes refused
```

- 7/7 SHA256SUMS OK
- PYCACHE=0
- Certificate SHA-256 unchanged: `84a6e2f5...`

## Staged PR-Tree R4 Replay

```
R4 PASS: 106 checks, 204 mutants killed, 3 modes, 32 usage tests, 157 printed values, 522 text changes refused
```

- 7/7 SHA256SUMS OK (MANUSCRIPT.md, R4_RECEIPT.json, STUDY_REPORT.md, erdos36_certificates.json, mutate_erdos36.py, run_r4.py, verify_erdos36.py)
- PYCACHE=0
- Certificate SHA-256 unchanged: `84a6e2f5...`

## Fresh Shallow Clone R4 Replay

```
R4 PASS: 106 checks, 204 mutants killed, 3 modes, 32 usage tests, 157 printed values, 522 text changes refused
```

- 7/7 SHA256SUMS OK
- PYCACHE=0 (before and after R4 check)
- Certificate SHA-256: `84a6e2f584bb0e1ed5739ed8451238701512c8958b706076e2aa4be7a6f9a401`
- Leak scan (rg): clean (exit 1, no matches)

## Changes Folded In (202 -> 204 mutants)

1. **Mutant 203** (P1-23 fix): Simultaneous opposite-sign cosine+sine charge test in `bath_floor_exact`. New case: `ms = [2]`, `lam = -2**30`, `g = [0, -2**30, 2**30]`, so `lam - Phi = cos(pi x) - sin(pi x) - 1`, positive on `(-1/2, 0)`, 64 cells selected. Expected return: `A - 1/2 - 128*delta` where `A = 2**101/PI`, `delta = 1/2**86`. Mutation: append `if a + b` to the charge generator in `bath_floor`.

2. **Mutant 204** (P1-24 fix): Simultaneous nonzero `(t, c)` opposite-sign allowance test in `allowance_exact`. New case: `g = 0`, `w = 1`, `c = 1/2`, `t = -1/2`, `eps = 1/2**80`. Expected allowance: `2*eps + eps*eps`. Mutation: insert `c = -c` inside the `moment_allowance` loop.

Check label updated: "four known integrals" -> "five known integrals".
Mutant count updated: 202 -> 204 in MANUSCRIPT.md and STUDY_REPORT.md.

## apros Gate Results

Command: `python3 -I -B verify_apros_gate.py --dupes --strict <files>`

| File | Result |
|---|---|
| README.md (staged) | PASS (0 failures) |
| STUDY_REPORT.md (staged) | PASS (0 failures) |
| MANUSCRIPT.md (staged) | PASS (0 failures) |
| PR body (staged file) | PASS (0 failures) |
| PR body (live, fetched via `gh pr view`) | PASS (0 failures) |

All A8 paragraph-length warnings only; zero hard failures.

## Leak Scan (staged + fresh clone)

Pattern: `shahid|/home/|OPUS|ASTRA|LPI-|SOP-|EXP-|AUDIT-|claude|codex|gemini|mistral|vibe|—|–|@[a-z]`

Result: clean (rg exit 1, zero matches) in both staged directory and fresh shallow clone.

## Staging Cleanup

```
STAGING_OPUS71_DELETED_OK
```

`$HOME/.cache/pr_stage/erdos36_math0_ship` deleted and verified absent.
