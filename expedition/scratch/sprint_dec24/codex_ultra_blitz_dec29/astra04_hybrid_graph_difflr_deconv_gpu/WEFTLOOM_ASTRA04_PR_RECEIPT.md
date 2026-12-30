# Weft-loom PR receipt: typed-order router, equal-clock expansion race, blind deconvolution

Date: 2025-12-29 (UTC). Operator: automated workflow on behalf of ahrazzle.
Target: Moissanite-Labs/weft-loom, PR #90
(https://github.com/Moissanite-Labs/weft-loom/pull/90), branch
`feat/typed-order-router-difflr-deconv`, base `main`, commit `665ae7f`.
Study directory: `studies/typed-order-router-difflr-deconv/` (35 files).

## Source

`$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra04_hybrid_graph_difflr_deconv_gpu`
All work ran strictly CPU-only (`CUDA_VISIBLE_DEVICES=""`). No GPU, lake or
leanchecker was touched at any point in this shipping workflow.

## Pre-ship verification (source directory)

- `verify_exact_identities.py` and `verify_results.py` each run under
  `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`: all rc=0,
  0-byte stderr, byte-identical stdout.
- Exact verifier stdout: 454 bytes, SHA-256
  `345eb124a86a7cb64e9c708966afcea2722626e962af3de8f7c77480801d1c3a`,
  matching `R4.json` in all three modes.
- `verify_results.py` output in all modes: "Checks passed. Maximum relative
  NVML trace integration error 2.7852541492068283e-06 / Gate outcomes PASS
  PASS PASS".
- `check_r4.py` rc=0; `R4.json` unchanged afterwards (SHA-256
  `47ec5e0716015957ab14beb25761f0a62c8a14e95cdcd29214a7c4981628aae4`).
- Zero bare `assert` statements and zero float/complex literals in
  `verify_exact_identities.py` (grep + `check_r4.py` AST audit).
- `PREREGISTRATION.json` SHA-256
  `bc764068d587c26bee249475b0dfb785817feeb78554fa8cc2efbf899523fe15`,
  byte-for-byte identical to the frozen seal; committed unchanged.

## Staged content decisions

Committed: `analysis.py`, `check_r4.py`, `deconvolution.py`,
`posthoc_order.py`, `race.py`, `run_guarded.sh`, `streams.py`,
`verify_exact_identities.py`, `verify_results.py`, `PREREGISTRATION.json`,
`PREREGISTRATION.sha256`, `R4.json`, all 21 `results/*.json`, `README.md`,
regenerated `SHA256SUMS` (34 entries, covers every file except itself).

Excluded: `ASTRA04_REPORT.md` and `build_report.py` (report prose replaced by
a fresh `README.md`; the report carries internal campaign IDs and would fail
the prose gate), `astra04.log` and `vibe_weftloom_ship.log` (logs, WEIGHTS=0
rule). No `.pt/.pth/.ckpt/.safetensors/.bin/.npy/.npz` files exist in the
source; none committed. Largest committed file is 35,124 bytes; every JSON is
far below the 500 KB cap.

Known, deliberate exception to the "zero internal IDs" sweep: `race.py`
(docstring and `ASTRA_LOCKS` env var) and `PREREGISTRATION.json` ("ASTRA-4" /
"ASTRA-3" strings) retain their original bytes. Both are hash-frozen:
`PREREGISTRATION.json` must match seal `bc764068...` (hard rule), and
`race.py`/`streams.py`/`analysis.py` must match the `race_sha256` recorded in
`results/gpu_verdict.json` or `verify_results.py` fails. Scrubbing them would
break the verification chain, so they ship byte-identical. All public prose
(`README.md`, PR body) is free of internal IDs, em dashes, @-mentions and
host paths.

## Prose gate (apros)

`python3 -I -B $HOME/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict`:

- `README.md` (staged): PASS, 0 failure(s), 0 warning(s).
- PR body (staged file): PASS, 0 failure(s), 0 warning(s).
- Live PR body re-fetched via `gh pr view 90 -R Moissanite-Labs/weft-loom
  --json body --jq .body`: PASS, 0 failure(s), 0 warning(s). Identical to the
  staged body except one trailing newline appended by GitHub.
- PR body ends with: "Posted via an automated research workflow on behalf of
  ahrazzle."

## Hygiene sweep (staged study directory)

- Zero literal `/home/` and `/Users/` paths in any staged file.
- Zero weight/log file extensions; zero files over 500 KB (or 1 MB).
- `sha256sum -c SHA256SUMS`: 34/34 OK, before and after `check_r4.py`.
- `sha256sum -c PREREGISTRATION.sha256`: OK.

## Fresh-clone verification

Cloned branch `feat/typed-order-router-difflr-deconv` into
`$HOME/.cache/pr_stage/weftloom_typed_router_difflr_verify` (since removed):

- `sha256sum -c SHA256SUMS`: 34/34 OK.
- `sha256sum -c PREREGISTRATION.sha256`: OK; `PREREGISTRATION.json` SHA-256
  `bc764068d587c26bee249475b0dfb785817feeb78554fa8cc2efbf899523fe15`.
- 3x R4 exact verification (`verify_exact_identities.py` +
  `verify_results.py` under `-I -B`, `-I -O -B`, `-I -B -W error`): all rc=0,
  0-byte stderr, stdout SHA-256
  `345eb124a86a7cb64e9c708966afcea2722626e962af3de8f7c77480801d1c3a`
  (454 bytes) each mode; `verify_results.py` prints "Gate outcomes PASS PASS
  PASS" each mode.

## Cleanup

`$HOME/.cache/pr_stage/weftloom_typed_router_difflr` and
`$HOME/.cache/pr_stage/weftloom_typed_router_difflr_verify` removed after
fresh-clone verification. No `weftloom_typed_router_difflr*` paths remain
under `$HOME/.cache/pr_stage/`.

## Scientific honesty checklist (carried into README.md and PR body)

- Router: 1.000 at held-out L=24/64/128/256 vs 0.500 pooled ceiling; hybrid
  algorithmic 1.000 vs 0.018-0.038 neural; nulls 0.493 / 0.021 / 0.008;
  margins 511/9680, 9/220, 3499/2420, 309/220; post-hoc serialization
  counterfactual 0.000 routing (convention, not untyped intent).
- Race: A 1.801105, B 1.745072, C 1.744713, D 1.740870 nats; D 1.000
  algorithmic at L=128/256 (+98.18 pp over A at L=256); +36.57% NVML
  GPU-board tok/J (11,103 vs 8,130) with the board-power-only scope note;
  0 max birth shock; Trap 5 did not materialize (B-A = -0.0560 nats,
  C-B = -0.000358 nats, 2/3 wins).
- Deconvolution: worst blind/oracle MSE ratio 1.001683 across 20 settings;
  affine lambda' = 2*lambda + 1 at least 166x worse at SNR 1000; blind
  shrinkage raised LM NLL in all 20 front-end combinations (MSE does not
  transfer to LM NLL).
