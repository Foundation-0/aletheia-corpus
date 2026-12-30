# MATH0 PR RECEIPT — Door 62 observer-flock deconvolution study

**Date:** 2026-12-29 (UTC)
**Target repo:** Foundation-0/math0
**Study directory in PR:** `studies/observer-deconvolution-flock-consensus/`
**Branch:** `feat/observer-deconvolution-flock-consensus` (base `main`)

## Live PR

- **URL:** https://github.com/Foundation-0/math0/pull/468
- **Number/state:** #468, OPEN
- **Title (live, verified via `gh pr view`):** "Add observer-in-medium deconvolution and flock consensus study with compiled pure-Init Lean 4.37.1 kernel"
- **Commit SHA:** `a71db7de982d41b4fd0665b6950561a960234b56` (live PR head matches local commit exactly)
- **Files:** 51 files, 72,128 insertions
- Live body verified byte-identical to the approved body (modulo one trailing newline added by GitHub rendering).

## Lean 4 compilation receipts (guarded, `--pool lean`, zero GPU)

All Lean commands ran under:
`python3 -I -B "$HOME/Projects/expedition/scripts/host_resource_guard.py" --exec --pool lean --min-mem-gib 10 --timeout-seconds 900 -- <cmd>`
with `CUDA_VISIBLE_DEVICES=""`. Pre-flight `--status` showed `heavy=0/1`, `lean=0/1` free.

- Toolchain: `leanprover/lean4:v4.37.1` (`lean-toolchain`), standalone `lakefile.toml` (lean_lib `ObserverFlockOperators`), `import Init` only.
- `lake build` (clean, from scratch after `rm -rf .lake lake-manifest.json`): **exit 0**, output:
  ```
  info: ObserverFlockOperators: no previous manifest, creating one from scratch
  info: toolchain not updated; already up-to-date
  ✔ [3/5] Built ObserverFlockOperators (385ms)
  Build completed successfully (5 jobs).
  ```
  Zero warnings, zero errors (grep for warning|error over full build log: 0 hits).
- `lake env leanchecker --fresh ObserverFlockOperators`: **exit 0**. Negative control: `leanchecker --fresh BogusModule` exits 1 ("Could not find any oleans"), confirming the tool is live.
- Post-edit rebuild + leanchecker (after header comment update): build exit 0, `FINAL_EXIT=0`.
- Source audit: 24 public `theorem`s, 8 `def`s, 1 `private theorem`; **0** occurrences of `sorry`, `admit`, `axiom`, `unsafe`, `native_decide`, `partial` (grep exit 1 = none).
- **Exact Lean diff vs source (no theorem statement weakened; comment-only):**
  ```diff
  -Door 62 · Lean v4.37.1 · uncompiled_source
  +ObserverFlockOperators · Lean v4.37.1 · compiled and kernel-verified
  +(lake build exit 0, zero warnings; leanchecker --fresh exit 0)
  ```
- `.lake/` and `lake-manifest.json` deleted before commit; `.gitignore` excludes them plus `__pycache__/`, `*.pyc`, `explore.html`.
- `REPORT.md` and `STAGING.md` updated: `uncompiled_source` -> **compiled and kernel-verified (Lean v4.37.1, lake build exit 0 zero warnings, leanchecker --fresh exit 0)**.

## R4 3-flag parity (exact verifier)

`verify_observer_flock_exact.py` (renamed from `verify_door62_exact.py`) run with `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES=""`:

| Interpreter | `-I -B` | `-I -O -B` | `-I -B -W error` |
|---|---|---|---|
| CPython 3.14.8 (system) | exit 0 | exit 0 | exit 0 |
| CPython 3.12.16 (venv) | exit 0 | exit 0 | exit 0 |

- All 6 stdout captures **byte-identical** (cmp pairwise): sha256 `5432d6863d30e10522982f1510cb1a1d8600ae41f739fd77538fe9bc6991b0ab`, 2301 bytes, 0 stderr bytes.
- Verdicts preserved exactly: Gate 1 KILL 6/12, Gate 2 KILL 0/12, Gate 3 PASS 2/2, Gate 4 KILL 0/4, 34 mutations rejected / 0 survived, final PASS line.
- 0 bare `assert` statements in all shipped Python files (grep).
- `bash check_parity.sh` (no RECORD) against refreshed `R4.txt`: exit 0.
- Numerical audits re-run under all 3 modes with the pinned venv (numpy 2.5.5 / scipy 1.18.1 / networkx 3.7, CPU only): `audit_graph.py` stdout sha256 `293e8a6d8c678c7f58f9266d8ed1c20e79e79adf18e9d2dee882d3612ddcd455` and `audit_stream.py` stdout sha256 `8a224258c3546ac7b61ca8373bf32f3b3756ac752bc320959fc4b6dfebf1d386` — **both byte-identical to the original frozen receipts** (`evidence/graph_audit.txt`, `evidence/stream_audit.txt`), proving the scrub changed no numerical behavior.
- `R4.txt` and `evidence/parity.txt` refreshed from these runs.

## Hash chain / re-seal (identifier scrub consequence)

Scrubbing renamed `Door 62` -> public study name and `KG-1..KG-4` -> `Gate 1..Gate 4` inside `PREREGISTRATION.json`, which changes its bytes. The plan was therefore re-sealed and every dependent hash propagated:

- Old seal: `9e5ccc3b18b7c62ad3988395fc24299a9e7e0bdbbcab9cb2cee8cbf091813a84`
- **New seal: `5ef28b859d1ba04667acef810cd59871b23cbcd31cec6207e81519dee0a489b0`**
- Updated in: `PREREGISTRATION.json.sha256`, SEAL constant in all 6 Python files (`verify_observer_flock_exact.py`, `extract_spectra.py`, `audit_graph.py`, `audit_stream.py`, `benchmark_graph.py`, `benchmark_stream.py`), `evidence/graph_environment.json` (`preregistration_sha256`), `evidence/stream_run.txt`, `evidence/seal.txt` (now records BOTH the original 20:02:12Z seal and the release re-seal), `REPORT.md` seal paragraph, and the hardcoded `evidence/observations.sha256` manifest digest in the verifier (regenerated manifest after the `graph_environment.json` update; new manifest sha256 `0a921c681328ee96ae24c06cdf358bfd74071b83cf45b0119a02e460511afc5f`).
- `PREREGISTRATION.json` diff vs source is exactly 3 spots: study name, resources sentence (Lean note), 4 gate keys. Formatting otherwise byte-preserved.

## sha256sum verification

- `sha256sum -c SHA256SUMS` (regenerated over the final 50-file set): **50/50 OK**, exit 0.
- `sha256sum -c PREREGISTRATION.json.sha256`: OK.
- `sha256sum -c evidence/observations.sha256`: 8/8 OK.

## apros gate (`--dupes --strict`)

`python3 [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py <files> --dupes --strict`:

- `README.md` PASS, `REPORT.md` PASS, `THEOREM_A.md` PASS, `THEOREM_B.md` PASS, `THEOREM_C.md` PASS, `STAGING.md` PASS, PR title PASS, PR body PASS.
- **0 failures** everywhere (exit 0). Only A8 paragraph-length warnings (never failures per gate rules); zero A1-A7 findings (no em dashes, no spaced en dashes, no spaced double hyphens, no clichés, no hygiene leaks, no @-mentions, no duplicate URLs).

## Scrub verification

- `git grep -iE 'door.?62|door.?40|LPI-|SOP-|CS-[0-9]|Track S|KG-[0-9]|/home/|shahid|codex|astra|vibe|mistral|gemini|claude|opus' -- studies/observer-deconvolution-flock-consensus` on the committed tree: **0 hits** (exit 1).
- Additional sweeps, all 0 hits: em dash U+2014, spaced en dash U+2013, `@`-mentions in prose, `../` relative parent links, `EXP-Q`/`AUDIT-`/`Track S`, binary-file content scan (incl. `strings` over `spectra.npy`).
- Scrubbed items: study/gate renames; `LPI-327` relative link -> plain description; `../door40_...`, `../../weft_paired_rope_pr/...`, `../../holosphere_cdqi_pr/...`, `../../diffusion_convergence/...` links -> plain component descriptions; `Kalman_CSp1` -> "Kalman filter"; `$HOME/.venvs/...` and `$HOME/.cache/huggingface/...` paths -> plain descriptions; em dash in THEOREM_C title -> colon; verifier filename references updated.

## File inventory decisions

- **Excluded:** `astra_ultra_door62.log`, `Door62.zip`, `explore.html` (generated artifact; regenerable via `summarize.py` from the kept template), `vibe_math0_door62_pr.log`.
- **Kept:** `explore.template.html` (5.4 KB, scrubbed clean), `spectra.npy` (240 KB < 15 MB; hash-pinned fixture required by the exact verifier and benchmarks; not a build artifact).
- All 51 shipped files < 15 MB (largest: `evidence/coefficients.csv` 3.3 MB). Zero `__pycache__`/`.pyc`/`.lake`/logs/binaries other than the pinned `spectra.npy` fixture.
- Added: `README.md` (new concise), `lakefile.toml`, `lean-toolchain`, `.gitignore`, refreshed `R4.txt`, `evidence/parity.txt`, `evidence/observations.sha256`, `evidence/seal.txt`, `SHA256SUMS`.

## Cleanup confirmation

- `rm -rf $HOME/.cache/pr_stage/math0_observer_flock` executed after the PR opened and live-verified; directory confirmed absent (`test ! -d` -> CONFIRMED_ABSENT). Helper files `pr_body.md`/`pr_title.txt` in the staging parent also removed. No staging occurred in `/tmp` at any point (only transient stdout captures under `/tmp`, since deleted).
- Source directory left read-only/untouched except this receipt file.

## Result summary (preserved faithfully)

- Zero spin; exact preregistered verdicts: **1/4 gates passed** (Gate 3 PASS; Gates 1, 2, 4 KILL).
- Theorem A: phase-constrained observer +5.40 dB over raw INT8 (6/6 INT8 cells passed; 0/6 INT4 cells failed phase preservation); unconstrained blind complex linear adapter beat the constrained observer across all 60 paired trials.
- Theorem B: exact crossover m/M < 3 - 2*sqrt(2) with counterexamples to a universal size-only crossover and exact INT8 lattice obstruction (r = 254 mod N); N=4096 grids: critical damping 238 -> 80 rounds, 6.47 ms -> 2.83 ms median (2.35x-2.46x FLOP reduction); diffusion won on expanders at every tested size.
- Theorem C: arXiv:2411.14449v2 citation mismatch (model backdoors) with explicit two-coupling witness.
- Lean: 24 theorems, pure `Init`, compiled and kernel-verified on Lean v4.37.1.
