# Kernels PR ship receipt: complex spinor long-context scaling study

Date: 2026-12-30. CPU-only throughout (CUDA_VISIBLE_DEVICES=""; no torch on CUDA; no Lean).

## Live PR

- URL: https://github.com/Moissanite-Labs/kernels/pull/94
- Repo: Moissanite-Labs/kernels, base `main`, head `feat/complex-spinor-long-context-scaling`
- Commit SHA: `eca3b71f6384ccc4634281ccab3cfe06e1c81122` (single clean commit, 34 files, all under `studies/complex-spinor-long-context-scaling/`)
- Target path: `studies/complex-spinor-long-context-scaling/`
- PR body ends with the exact line `Posted via an automated research workflow on behalf of ahrazzle.` (verified on the re-fetched live body, line 31)
- Commit message carries no vendor or co-author trailer, per the zero-leak mandate for public PR content.

## File count and seals

- 34 files in the commit: 13 Python sources, 5 primary CSVs, 9 JSON artifacts, PREREGISTRATION.sha256, README.md, REPORT.md, SCALING.html, R4.json, MUTATIONS.json, 3 r4/*.stdout, SHA256SUMS.
- SHA256SUMS: 33 entries (every file except SHA256SUMS itself).
- `sha256sum -c SHA256SUMS`: RC=0, 33/33 OK in the staged clone AND in the fresh clone of the pushed branch.

## 3x R4 parity (flags `-I -B`, `-I -O -B`, `-I -B -W error`; Python 3.12.16 + NumPy 2.5.5, matching ENVIRONMENT.json)

- verify_audit.py stdout SHA-256, all 3 runs, staged: `6f1dc70d61f3ce581cab101da22ef5db2aa284a050860111e908285ac7508631` (RC=0 each; run_r4.py reports identical)
- verify_audit.py stdout SHA-256, fresh clone: `6f1dc70d61f3ce581cab101da22ef5db2aa284a050860111e908285ac7508631` (identical; r4/isolated|optimized|warnings.stdout all match)
- mutations.py stdout SHA-256, all 3 runs, staged: `0ab70804681291d9fcdd5e1c8c37d20a39970594c1b6097b5c69e4826a2b25c4` (RC=0 each)
- mutations.py stdout SHA-256, all 3 runs, fresh clone: `0ab70804681291d9fcdd5e1c8c37d20a39970594c1b6097b5c69e4826a2b25c4` (RC=0 each)
- Fresh-clone `git status` after re-running run_r4.py and mutations.py: clean (regenerated R4.json, r4/*.stdout and MUTATIONS.json are byte-identical).

## Mutation suite

- Public self-contained suite: 699/699 killed, 0 survivors (RC=0).
- Families: csv 336, telemetry 164, crossover 48, sign_delta 36, inversion 31, imaginary_sign 24, source_ast 13, kernel_source 12, preregistration 15, hash 4, missing_conjugate 8, ring_off_by_one 8.
- Original closed-bundle suite (raw/ + scan_arrays.npz present): 560/560 killed, 0 survivors. Both counts are recorded in REPORT.md.

## Prose gate (verify_apros_gate.py --dupes --strict)

- README.md: PASS, 0 failures, 0 warnings.
- REPORT.md: PASS, 0 failures, 0 warnings.
- Staged PR body file: PASS, 0 failures, 0 warnings.
- Re-fetched live PR body (gh pr view 94 --json body): PASS, 0 failures, 0 warnings.

## Leak confirmation

- Mandatory scan `rg -a '/home/|shahid|ASTRA-24|astra24|codex|claude|opus|vibe|mistral|gemini|LPI-|SOP-|CS-[0-9]'` on the study directory: 0 hits, staged AND fresh clone.
- Broad scan (ASTRA, astra24, neon, EXP-Q, AUDIT-, Track S, /Users/, ahrazzle): 0 hits, staged AND fresh clone.
- `git grep '/home/'`: 0 hits (staged index and fresh clone).
- Bare `assert` statements across all shipped .py files (ast walk): 0.
- Excluded host artifacts confirmed absent: ASTRA24_GPU.zip, scan_arrays.npz, raw/, *.log, *.run.json, *.power.json, *.post_mib, BRIEF_*.md, guard.sh, queue.sh, package.py, RECEIPTS.sha256, __pycache__, .pyc, the host log file.

## Adaptations applied for the public bundle (documented in REPORT.md)

- verify_audit.py and mutations.py were adapted to verify the shipped artifacts self-contained on CPU, without the excluded raw/ worker logs, power traces, scan_arrays.npz or RECEIPTS.sha256. No numerical, statistical, paired-win, gate (G1-G6) or mutation check was weakened: all gates, paired sign tests and crossover lengths are re-derived from the five shipped CSVs and checked byte-equal against VERDICTS.json; the CPU reference recurrence and its FIFO ring parity are recomputed for all 16 numerical cases; crosscheck.py independently recomputes G2-G6 from the CSVs alone.
- Boundary, stated honestly in REPORT.md: device-side residuals in CPU_REPLAY.json are checked for structure and internal consistency and cannot be recomputed without the excluded scan arrays; the numerical mutation families act on the recomputed CPU reference, and the telemetry family acts on the shipped meter arithmetic and worker summaries.
- PREREGISTRATION.json was scrubbed for public release: two internal campaign identifiers replaced with public names (study name and a prior-study reference). No metric, seed, length, gate, threshold or design value changed. Original SHA-256 `02bf9bafddb985951817c54a9e5a24d8629b726337ac8c8486ef86fb38042ddf` is preserved in ENVIRONMENT.json, VERDICTS.json and REPORT.md; the shipped file re-pins to `8c996c3895fc0d4956347c180f97d9a80ea746eece4d2c3a0818deb5505734cd` (PREREGISTRATION.sha256 regenerated). verify_audit.py checks both pins.
- Headline numbers preserved exactly as measured: no all-metric crossover through T = 8,192 (G1 PASS, G4 PASS; G2/G3/G5/G6 FAIL); C vs A at T = 8,192: 19.994 vs 32.898 ms/step (1.65x), 6,111 vs 3,449 board tok/J (1.77x), test NLL 1.94695 vs 2.34370 nats/byte (mean paired gap -0.39675, 12/12 wins), cache 44,032 B vs 33,681,408 B (765x); R led raw training at 16.656 ms/step and 7,951 tok/J; T = 4,096 phase counts H 700/768, C 652/768, R 128/768, A 0/768; A kept peak allocation 339.50 vs 546.99 MiB and decode 1.358 vs 1.622 ms/byte; distance-4,000 retrieval A 8, C 9, R 7, H 26 of 384. NVML board-level disclaimer (nvml_avg_power_w, tok/J board-level not GPU-only, no idle subtraction) included in REPORT.md.

## Stage directory cleanup

- `rm -rf` executed on both `$HOME/.cache/pr_stage/kernels_long_context_scaling/` (staging clone) and `$HOME/.cache/pr_stage/kernels_long_context_verify/` (fresh-clone verification) after fresh-clone verification passed. Both confirmed deleted. Staged PR body files also removed.
