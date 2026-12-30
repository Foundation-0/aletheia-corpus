# MATH0 Door 75 PR Receipt

Date: 2026-12-29 UTC. Internal receipt; not committed to the PR.

## Live PR

- URL: https://github.com/Foundation-0/math0/pull/475 (state: OPEN)
- Repo: Foundation-0/math0, base `main` (e416252), head branch `feat/weighing-matrices-kharaghani-wave2`
- Commit SHA: `edf84ee95c01b9dfd6d3103dd31419db53129822` (confirmed live via `gh pr view --json commits`)
- Study path: `studies/weighing-matrices-kharaghani-wave2/` (247 files committed)
- Live title and body re-fetched via `gh pr view` and confirmed byte-identical to the gated local files.

## Lean 4.37.1 receipt

- Location: `lean/` with standalone `lean-toolchain` (`leanprover/lean4:v4.37.1`) and `lakefile.toml` (module `KharaghaniWeighing`).
- Run under Host Resource Guard: `host_resource_guard.py --exec --pool lean --min-mem-gib 10 --timeout-seconds 900`. Admission contended with other host jobs; succeeded on retry (attempt 11 of the first watcher, attempt 1 of the confirmation run; logs preserved).
- `lake build`: "Build completed successfully (5 jobs)", no warnings.
- `lake env lean -DwarningAsError=true KharaghaniWeighing.lean`: exit 0, zero warnings.
- `lake env leanchecker --fresh KharaghaniWeighing`: INNER_RC=0 (kernel re-check passed).
- Hygiene greps on the committed file: single `import Init`; zero matches for `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`.
- `.lake/` and `lake-manifest.json` deleted before commit; confirmed absent from the committed tree.

## R4 replay receipt

- Command: `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES="" python3 -I -B run_r4_all.py` from the study root (the runner itself invokes the three modes `-I -B`, `-I -O -B`, `-I -B -W error`).
- All three modes byte-identical, receipt SHA-256 `1204c00e69b9315356ed2cb0437c913575d5d6feea4a81c8173c51e90d220ab1` (matches the recorded R4.txt).
- Full stdout diffed against the committed `R4.txt`: byte-identical.
- Mutations: 22,753,076 of 22,753,076 rejected (100%), including the 99 PAF-preserving block rotations that exercise the corrected amicability condition.
- Bare asserts: 0 (runner AST-audits every `.py` file; audit passed).
- No `__pycache__` or `.pyc` produced (env + `-B`).

## SHA256SUMS receipt

- Regenerated in the staged study over all 246 tracked files (excluding `SHA256SUMS` itself), after Lean build artifacts were removed.
- `sha256sum -c SHA256SUMS`: exit 0, all entries OK.

## apros gate receipt (`--dupes --strict`)

| Text | Failures | Warnings |
|---|---:|---:|
| `README.md` (local) | 0 | 0 |
| `REPORT.md` (local) | 0 | 11 (pre-existing paragraph length in author prose) |
| PR title (local) | 0 | 0 |
| PR body (local) | 0 | 2 (bullet-list paragraph length) |
| PR title (live, re-fetched) | 0 | 0 |
| PR body (live, re-fetched) | 0 | 2 (same as local) |

Requirement was 0 failures; met on every surface, local and live.

## Hygiene decisions made during staging

- Excluded: all `.log` files (including `weighing/join.log`, `weighing/walk.log`, the 1.1 MB run log), the critique file, `__pycache__`, `.pyc`, `.lake`, `lake-manifest.json`. No ELF binaries or third-party PDFs existed in the source.
- `supplemental/pair_log` was kept deliberately: it is a curated search record (not a `.log` file) that the shipped `supplemental/NOTES.md` links to and replays against (`cmp trials.txt pair_log`); removing it would break shipped docs.
- `weighing/search.sh`: the final `cmp` against the excluded reference logs made conditional (guarded by file existence), with a comment; the script otherwise unchanged.
- `KharaghaniWeighing.lean` moved to `lean/`; all doc links and the run command in `REPORT.md` / `weighing/NOTES.md` updated to `lean/KharaghaniWeighing.lean`.
- Full sweep of every staged file: zero internal IDs (Door/Wave/LPI/SOP/CS/KG/Track S/EXP-Q), zero `/home/` or `/Users/` paths, zero em dashes, zero model/CLI/vendor names, zero `@`-mentions.
- No dead local markdown links in any shipped `.md`.

## Cleanup confirmation

- Staging clone `$HOME/.cache/pr_stage/math0-door75/` deleted completely after live PR verification; absence confirmed (`test ! -e` passed). Never used `/tmp`.
- Raw evidence logs preserved outside the deleted stage at `$HOME/.cache/pr_stage/door75_evidence/` (lean guard/retry/confirm logs, r4 replay log, live PR JSON).

## Pointer to the ping-pong critique

The adversarial pre-ship review is in `PINGPONG_CRITIQUE_DOOR75.md` in this directory (deliberately NOT committed to the PR). In five lines:

1. The SS-2024-0379 correction was independently re-derived here: the m = 3 counterexample (identity, cyclic permutation, six zero blocks) commutes and gives PAF (2,0,0) yet leaves off-diagonal block P - P^T with a 1 at (0,1); airtight against sufficiency of commutation + PAF, with one residual risk (the lemma's exact stated hypotheses should be re-read from the PDF before any upstream erratum is sent; log it as a polite clarification candidate with the counterexample attached).
2. Immediate follow-up targets for the same mechanism are the 8m orders 208, 224, 240 and (in 260..300) 264, 280, 296; odd m (264, 280, 296) transfer most directly because even m changes the hole-parity mod-4 accounting; 188/196/204/212/220/228/236/244 are 4m orders where only the four-block route applies and this wave already records multiplier obstructions; 200 is K-compatible but already covered by later inventories.
3. Butson gaps and the nine residual Legendre lengths are a different mechanism and should not be bundled into a Kharaghani follow-up.
4. Hygiene edge cases found and resolved: PAF-preserving rotation mutations (99, all rejected) are the key test of the corrected condition; zero bare asserts; pinned input hashes; the m = 45 group-development special case is cross-checked against `group/n*_hits`.
5. No unresolved blocker; the critique recommended shipping, which this receipt records as done.
