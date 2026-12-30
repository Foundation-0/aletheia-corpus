# KERNELS DOOR 40 PR RECEIPT

**PR:** https://github.com/Moissanite-Labs/kernels/pull/87 (OPEN, verified live via `gh pr view`)
**Title:** Mixed-precision CSp(1) Kalman observer with Zorn LUT4 braid: live RTX 3080 study (verdict KILL, 2/6 gates PASS)
**Branch:** `feat/mixed-precision-csp1-zorn-braid-study` (pushed to origin)
**Base:** `main` (origin/main)
**Commit SHA:** `d62df5ca45cea0d34d9ff59efcad54a3494fb96a`
**Staged directory:** `studies/mixed-precision-csp1-zorn-braid/`
**Staged file count:** 50 files (2.4 MB), all listed in the PR diff and covered by the staged `SHA256SUMS` (49 entries + SHA256SUMS itself)

## Scientific content shipped (faithful to the sealed verdict)

- Overall preregistered verdict **KILL** reported transparently upfront in README and PR body: KG-2 PASS, KG-4 PASS; KG-1, KG-3, KG-5, KG-6 KILL.
- Positive structural results: exact mixed-precision boundary (FP32 `Kalman_CSp1_Adjoint` and FFN+output-only `Kalman_FFN_Output_Q` both 576/576 2T at L=256 and L=1024 on all 3 seeds, 0.0000 bpb drift; transport/gate/full quantization destructive, seed 811 down to 27.78-28.65%, up to 416/576 hits lost), micro wins (zorn_q 1.5857x at m=1, 1.1202x at m=16; rank_bmm 1.1460x isolated), FP32 core cached decode 1.47x/1.51x/1.63x vs RoPE.
- Failure causes reported exactly as measured in the sealed receipt: KG-1 host RSS 2,519,600 KiB (2.40 GiB) vs the 2 GiB gate threshold (all other integrity checks passed); KG-3 end-to-end rank training median 0.6067x, 0/21 wins (conversion quality and micro passed); KG-5 L2-crossover wall (cached decode 0.42x-0.48x of FP32 core, 0.64x-0.77x of RoPE jointly); KG-6 metric-vs-symbolic routing split (+5 online vs RoPE at L=1024, +1 at matched calls; strict exact execution 280/280, 0/280 matched-twin swaps).
- `PREREG_AMENDMENT_RSS.md` included (2 GiB -> 6 GiB runner cap amendment; prereg and KG-1..KG-6 untouched); aborted first attempt preserved at `gpu/STAGE1_VERDICT_aborted_rss2gib.json`.
- Apple Silicon M1 Max handoff for `@orda-aska` in both README and PR body (mixed-precision boundary + L2/SLC crossover width d*).

## Audit verification receipt

- Original-tree audit (pre-staging, on the source directory): `python3 -I -B audit40.py gpu/STAGE1_VERDICT.json` -> exit 0, `replay: true`, 7/7 corruptions rejected, `receipt: KILL`, SHA-256 `2362e84a4dd82ef628ab65dd0f3b6b1a7c1697e07987735164a294fdf9e60278`. Transcript preserved in the PR at `receipts/audit_gpu_verdict.json`.
- Staged-tree audit (published names, no data parquets): `python3 -I -B audit.py` (default target `gpu/STAGE1_VERDICT.json`) -> **exit 0**, output **byte-identical** to the preserved original transcript (diff clean). `python3 -I -B audit.py receipts/CPU_SMOKE.json` -> **exit 0**, byte-identical to `receipts/audit_cpu_smoke.json` (6/6 corruptions, SHA-256 `65dbc076...`).
- Seal preservation: both preregistration manifest receipts kept byte-identical (`PREREG_SHA256SUMS` = amended `882c65eb...` sealing the live verdict; `receipts/PREREG_SHA256SUMS.pre_rss_amendment` = `8b3b5d0e...`, reconstructed and hash-verified, sealing the smoke and aborted verdicts). Staged `audit.py`/`run_gpu_bench.py` anchor the seal to the receipt digests; full mapping and retained sealed identifiers (arm label `Control_Door26_OpenLoop_CSp1`, request magic `G40!`, gate names KG-1..KG-6) documented in `RENAMING.md`.
- All 33 staged Python modules import cleanly under `python3 -I -B` (venv aletheia-gpu, torch 2.15.0+cu132, triton 3.9.0).
- Staged `SHA256SUMS` verifies clean (`sha256sum --quiet -c` OK, 49 entries). 4 files verified byte-identical to their sealed originals (schemes.json, triton_csp1_scan.py, triton_kalman_csp1_scan.py, verify_reference_kernels.py).

## apros gate (SOP-24 external writing)

- `verify_apros_gate.py README.md --dupes --strict`: **0 failures, 0 warnings** (exit 0), local and re-run on the live fetched README (identical).
- `verify_apros_gate.py <PR body> --dupes --strict`: **0 failures, 0 warnings** (exit 0), local and re-run on the live fetched PR body (identical modulo GitHub's trailing newline).
- `@orda-aska` mention kept inside inline code (gate-exempt, matches PR #85 convention); "Automated posting by agentic team with human oversight." blockquote present exactly once in the live body.

## Hygiene grep (staged tree)

- Mandated patterns `/home/`, `LPI-`, `SOP-`, `CS-`, `astra`, `ultra`, `codex`, `vibe`, `blitz`, `sprint_dec`, `__pycache__`: **0 hits** across all 50 staged files.
- Broader sweep (door IDs, Track S, EXP-Q, gemini/claude/opus, internal host paths, venv names): 0 hits outside the byte-identical sealed receipts (kept intact per SHA-256 integrity), the documented retained arm label, and the RENAMING.md map.
- Excluded from the PR: `astra_ultra_door40.log`, `vibe_kernels_door40_pr.log`, `__pycache__`, all `data/*.parquet` (7.4 MB third-party WikiText-2 corpus; SHA-256 pins + fetch instructions in README/data.py/PREREG_SHA256SUMS instead), and the development `verification/` pilot receipts (referenced as author-retained in REPORT.md).

## Cleanup confirmation

- Staging clone `$HOME/.cache/pr_stage/kernels-door40/` **deleted** after push and live PR verification (confirmed absent). Helper scripts and temp files under `$HOME/.cache/pr_stage/` and `/tmp` also removed. Other pre-existing `pr_stage` directories (other sessions) left untouched.

## Live PR verification

- `gh pr view 87`: state OPEN, head `feat/mixed-precision-csp1-zorn-braid-study`, 50 files, title as above.
- Live PR body fetched back: matches the gated local body (only GitHub's appended trailing newline); live gate re-run: 0/0.
- Live README fetched from the pushed branch: byte-identical to the gated local README; live gate re-run: 0/0.
