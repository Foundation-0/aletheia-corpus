# MATH0 META-04 PR Receipt

Date: 2026-12-29. Prepared by the vibe flash ping-pong critic + PR shipper session.

## Live PR

- URL: https://github.com/Foundation-0/math0/pull/476
- Title: "Add study: inference with certified exits and a compact recurrent core"
- Branch: `feat/inference-compute-grand-braid` off fresh `origin/main` (base `main`)
- Commit SHA: `d81ace6ee9e0524631765cb62987c158fa67e6c0`
- State at receipt time: OPEN
- Study path: `studies/inference-compute-grand-braid/` (12 files)

## Part 1 pointer (not committed to the PR)

`PINGPONG_CRITIQUE_META04.md` in this directory. Key findings:

1. The 38.35x factor is $743393/19386$: full scenario vs dense reference granted the same overlap for free. It is carried by unmeasured assumptions (matched quality at half width: control drops to 10.91x; 50% exits: control drops to 4.93x); the 310-addition circuit contributes only 1.34% of the modeled gain. Fundamental obstructions (nb-bit history bound, opposed-noise-only cancellation, p^b stream survival, Kraft rate, tolerance non-composition) are separated from implementation friction.
2. The 317 -> 310 fold was stress-tested with new experiments: the mechanism is a fixed point on all six other inventory circuits, idempotent at 310, and provably order-invariant (400 verified random topological reorderings never beat 310; an earlier 299 printout was an index-remapping bug, discarded after verification failed). Live prior art confirmed 2026-12-29 in `dronperminov/FastMatrixMultiplication`: Q-field 4x4x4 baseline is rank 48 / direct 960 (= local prior_q_4x4x4, 389 gate adds); the 317 circuit is local prior work, not live prior art; live ZT addition-reduced bests are 3x3x3 cr55, 2x6x8 cr260, 3x8x8 cr487, 4x4x4 cr155. The task's "2x6x8 (305)" and "3x8x8 (486)" figures do not appear in the live listings; flagged for re-check.
3. A 12-line Round-2 spec targets generalized row-space CSE (auxiliary wires, pairwise-affine keys) to push below 310 and to attack fresh expansions of the live ZT records.

## Verification receipts (all run in the stage clone before commit)

- Lean 4.37.1: `lake build && lake env leanchecker --fresh InferenceGrandBraid` under `host_resource_guard.py --exec --pool lean --min-mem-gib 10 --timeout-seconds 900`. Build completed successfully (5 jobs), leanchecker exit 0, peak 624916 KiB. Source scan: 0 sorry/admit/axiom/native_decide/unsafe, single `import Init`, 19 theorems. `.lake/` and `lake-manifest.json` deleted before commit. (The lean pool was contended by other sessions; a retry loop acquired the slot without disturbing them.)
- R4 replay: verifier run in all 3 modes (`-I -B`, `-I -O -B`, `-I -B -W error`) with `PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""`, one pinned CPU (`taskset -c 0`), one numerical thread. All exit 0, byte-identical stdout, SHA-256 `60abc76aceb04989741d1d304ff1edc7d2514b2716a79227bfbbd40cc580c243`, matching the original witness. 362,963/362,963 mutations rejected (100%), 0 bare asserts. Peaks: 27336 / 27348 / 27356 KiB.
- SHA256SUMS: regenerated over all 11 tracked files (excluding itself); `sha256sum -c SHA256SUMS` exit 0, all OK. `circuits.json` digest `df5179...` matches the verifier's pinned inventory digest; Lean source digest `39844b...` matches R4.txt.
- apros gate (`verify_apros_gate.py --dupes --strict`): 0 failures on README.md, REPORT.md, PR title file, PR body file (A8 paragraph-length warnings only, which never fail). Re-run on the LIVE fetched PR title and body after `gh pr view`: 0 failures. Live body identical to local except a trailing newline added by GitHub; live title identical.
- Sanitization sweep over every committed file: 0 hits for internal IDs (META-*, Door *, Wave *, LPI-*, SOP-*, CS-*, KG-*, Track S*, EXP-Q*), home paths, @-mentions, em dashes (U+2014), and AI vendor/model names. Two em dashes in REPORT.md table cells replaced with `-`; the formal-source link updated to `lean/InferenceGrandBraid.lean`; the verifier committed as `verify_exact.py` (original filename carried the internal tag; the script is name-independent). One REPORT.md clause about build options (`one worker, memory option 1500 and warnings fatal`) was simplified because the mandated guard command uses plain `lake build`; the committed R4.txt records the exact command actually run.
- Live spot-check: GitHub blob SHAs of the PR files match the local commit exactly (e.g. circuits.json `f3ba127b...`; replay/optimized/warnings share one blob as expected).

## Cleanup

- Stage clone `$HOME/.cache/pr_stage/math0-meta04/` deleted completely after live PR verification; deletion confirmed. (Other sessions' stage directories under `~/.cache/pr_stage/` were left untouched.) Temporary files in /tmp removed.
- `PINGPONG_CRITIQUE_META04.md` was NOT committed to the PR, per instructions.
