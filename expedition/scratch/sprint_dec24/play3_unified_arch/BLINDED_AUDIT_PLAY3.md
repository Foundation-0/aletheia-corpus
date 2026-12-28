# Blinded 7-Gate Audit — Play 3 Unified Adaptive-Depth & Exact Graph Memory Pilot

Auditor: independent, adversarial, read-only, CPU-only. No file inside `deliverable/` or `PR_BODY.md` was modified (post-audit `sha256sum -c SHA256SUMS` re-verified 109/109 OK after all runs). No PR pushed or opened. All Python run with `PYTHONDONTWRITEBYTECODE=1`; zero `__pycache__`/`.pyc` left behind (verified before and after).

Artifacts audited:
- `deliverable/` (109 files, 1.7 MB)
- `PR_BODY.md`

---

## Gate 1 — Manifest, Weight Hygiene & Cleanliness: PASS

- `sha256sum -c SHA256SUMS` inside `deliverable/`: **109/109 OK, exit 0**, zero failures.
- Census: 109 files on disk (excluding `SHA256SUMS`) vs 109 manifest entries — exact 1:1 match after normalizing the `./` prefix; nothing on disk uncovered, nothing in manifest missing.
- Weight files (`.safetensors`, `.bin`, `.pt`, `.pth`, `.gguf`, `.npz`): **0**.
- `__pycache__`/`.pyc`: **0** (before and after all test runs).
- Symlinks: **0**.
- Total size: **1.7 MB** (`du -sh`) — reasonable for a paper package with gzip raw receipts.

## Gate 2 — Leak, Secret, Host-Path & Internal-ID Scan: PASS (R1 = 0)

Recursively grepped `deliverable/` **and** `PR_BODY.md` for: `/home/`, `shahid`, `hf_`, `ghp_`, `sk-`, `AIza`, em dash (`—`), `Track S`, `EXP-Q`, `KG-`, `SOP-`, `CS-`, `AUDIT-`, `GPU_STRIKE`, `LPI-`, `PLAY1`, `PLAY2`, `PLAY3`, `ASTRA`, `#45`.

- Text files: **0 hits** for every pattern.
- Binary `.gz` receipts: additionally scanned with `zgrep -a` inside every one of the 62 gzip files: **0 hits**.
- `run.sh` references `$HOME/...` via environment variables (documented as rerun prerequisites in README), not hardcoded host paths — not a leak.

**R1 blockers: 0.**

## Gate 3 — Prose Gate (`verify_apros_gate.py --dupes --strict`): PASS

| File | Result | Errors | Warnings |
| --- | --- | --- | --- |
| `deliverable/README.md` | PASS | 0 | 0 |
| `deliverable/RESULTS.md` | PASS | 0 | 0 |
| `deliverable/M1_MAX_CONVERGENCE_DIRECTIVE.md` | PASS | 0 | 0 |
| `PR_BODY.md` | PASS | 0 | 0 |

## Gate 4 — Exact Numerical, Scorecard & Telemetry Reconciliation: PASS

Every claimed metric was cross-checked against primary receipts in `deliverable/results/`. All matched exactly (rounding as printed):

- **Scorecard honesty:** `scorecard.json` decisions = `replay.json` decisions = {accuracy PASS, auroc PASS, throughput PARTIAL, efficiency PARTIAL, residency PASS, null_gap PASS, rank PASS, alphabet KILLED} = **5 PASS, 2 PARTIAL, 1 KILLED**, exactly as reported in RESULTS.md. `src/verify.py` (read-only, exit 0) independently replays 1,248 records / 2,560 core histories / 29 telemetry windows / 202 codebooks and reproduces the identical decision vector with zero core-run changes. No cherry-picking detected: the two PARTIALs (0.899326 tok/s, 0.899775 tok/J, both between the 0.95 pass and 0.80 kill thresholds) and the KILLED alphabet gate (202/202) are reported prominently in RESULTS.md, PR_BODY.md, and the M1 directive.
- **Mixed arm table (RESULTS.md):** all 11 arms x {Hard %, Multi %, AUROC, F1, After-edits %, Routed, tok/s, tok/J} match `scorecard.json` per-arm records exactly (e.g. A hard 0.28125 = 9/32, D hard 1.0 = 32/32, random F1 0.96, S1–S5 abstentions 52/54/53/55/53 of 64). Null distribution 2.8125% ± 2.04 pp matches `multi_null` (mean 0.028125, sd 0.020373); D-minus-null gap 97.1875 pp matches. Interaction-order table (hops 1–5, 16 chains/row) matches per-arm `orders` exactly. D−B input-token difference computed from raw gzip rows = **13,824** exactly as claimed. Random-arm dispatch split computed from raw rows = **133 structured + 11 text = 144**, matching D's 144.
- **Core table:** all 9 arms x {All %, Hard % (n=711), Swap % (n=512), Exit-at-two %, tok/s, tok/J} match; orders 688+649+352+359 = 2,048 histories + 512 swaps; A swap 0.033203 = 17/512; five-pass swap 512/512; rewired multi-hop null 14.75% ± 0.55 pp matches `core.multi_null`.
- **Timing/energy table:** all 11 mixed windows' seconds, watts, J/token, Wh, Hz, max-gap match `scorecard.json` metrics to printed precision. Clopper-Pearson two-sided 95% lower limit for 32/32 independently computed = **89.11%**, matching the claimed 89.11%.
- **Algebra receipts:** `alphabet.json` (202 total, F1=202, F3=79, F4=6, N1=202, all others 0, failed=202) matches RESULTS.md and the KILLED decision; `serial.json` (258,560 pairs, 0 mismatches, offsets −6/−1/0/2/6) matches; `rank.json` 38 settings across d ∈ {3,4,8,12,16}; `walsh.json` (54 zero / 16 magnitude-16 minors, 16 blocks, 96 queries, 296 steps, 0 mismatches) matches; `refresh.json` (3.69552→2.95e-15 half-turn; 3.75847→1.65e-14 swap) matches; `corridor.json` (36 joint (b,h) combinations, all verified, 100 rounds, median 7,923.5 ns) matches; `replay.json`, `residence.json` (144 stores, 1,964 edges, gpu_delta 0, RSS 847,872 B = 0.809 MiB, heap peak 995,999 B = 0.950 MiB), `copy.json` (128 tokens, 20 blocks, 104 accepted, identical cache hashes), `prefill.json` (max logit difference 0.0, identical cache digests), `core-device.json`/`mixed-device.json` (`cleanup_bytes: 0`), `core-exit.json`/`mixed-exit.json` (`nvidia_smi_exit_mib: 2`) all match their prose claims. Workload seed 819603 and training seeds 11/1011/73611/74011 match README.
- **Energy disclaimer:** the verbatim sentence "Uncontrolled laptop. Board only, excluding CPU and RAM. Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits)." appears **exactly once in each of the four prose documents** (README.md, RESULTS.md, M1_MAX_CONVERGENCE_DIRECTIVE.md, PR_BODY.md), and the machine-readable status `UNCONTROLLED_LAPTOP_NOT_CLAIMED` is present in **all 20/20** telemetry windows in `scorecard.json`.
- **NVML windows:** 20 primary windows (11 mixed + 9 core). Measured Hz range [99.99909, 100.00050] — all within the required 99.9–100.1 Hz. Max sample gaps range [10.0846, 12.2282] ms — all < 50 ms. RESULTS.md's summary "99.999 to 100.001 Hz, max gaps 10.085 to 12.228 ms" is consistent with these (see Observation O1).
- **GPU teardown:** both device receipts record `cleanup_bytes: 0` (0 bytes allocated) and both exit receipts record 2 MiB post-exit (< 50 MiB); `run.sh` enforces `test "$used" -lt 50`.

## Gate 5 — Code Security & Python R4 Parity (CPU-Only): PASS

- Bare `assert` in production/library code (`src/`): **none** (the codebase uses an explicit `require()` that raises).
- Hardcoded host paths in `src/`, `tests/`, `run.sh`: **none** (only `$HOME` env references).
- Silent exception swallowing: **none**. The only two `except` blocks (`telemetry.py:127,142`) record the failure and re-raise it (`RuntimeError("Live telemetry failed")` / cleanup-and-reraise).
- Fake mocks masquerading as results: **none** — no `mock`/`fake`/`stub` anywhere in `src/` or `tests/`; `verify.py` genuinely recomputes decisions from raw receipts.
- Tests (no numpy/torch imports, so system `python3` used; `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1`):

| Mode | Result |
| --- | --- |
| `python3 -I -B -m unittest discover -s tests` | 25 tests, OK, exit 0 |
| `python3 -I -O -B -m unittest discover -s tests` | 25 tests, OK, exit 0 |
| `python3 -I -B -W error -m unittest discover -s tests` | 25 tests, OK, exit 0 |
| `python3 -I -B src/verify.py` | exit 0, decisions reproduced |

- `__pycache__`/`.pyc` after all runs: **0**. Post-run `sha256sum -c SHA256SUMS`: still 109/109 OK (audit left the deliverable byte-identical).

## Gate 6 — Honest Scope & Counterexample Verification: PASS

- **`weft#565` 3-edge cycle counterexample:** independently reproduced by running `src/corridor.py` from a temp copy outside `deliverable/`. Fresh output is byte-identical to the recorded `corridor.json` for `joint` (36 (b,h) combinations, all `width == min(b,h)`, all verified) and `cross_row` (certificate `["cycle", [[b,before,c],[c,before,a],[a,before,b]]]`, `verified: 2`, `width: 1`). The math is valid: pre-existing a→b plus two edits b→c, c→a forms a directed 3-cycle spanning rows, which a width-limited min(b,h) check misses but the full-graph return-path search catches — exactly as RESULTS.md states. (Fresh median 7,571.5 ns vs recorded 7,923.5 ns is expected wall-clock variance, not a claim discrepancy.)
- **`kernels#64` LUT4 finding:** `alphabet.json` records 202/202 books hitting F1 and N1 (79 F3, 6 F4, zero elsewhere); the gate is honestly reported **KILLED** in the scorecard, RESULTS.md table, PR_BODY limits, and M1 directive item 2. `serial.json` records 0/258,560 CUDA-vs-oracle mismatches, also as stated.
- **`weft-loom#63` zonotope check:** `rank.json` has exactly 38 settings (d ∈ {3,4,8,12,16}, all smaller positive ranks swept: 2+3+7+11+15 = 38). All 38 entries independently verified against the claimed formulas: re-encode ratio 1 everywhere; per-row = d−r and shared = d−r+1 for r ≥ 2; both = d−1 at rank one. Zero violations.
- **`math0#378` Walsh unimodularity check:** independently recomputed with numpy — rows 0–3 of the 8-column Sylvester Walsh matrix have exactly **54 zero and 16 magnitude-16 maximal 4x4 minors** (70 = C(8,4) total, no other values), matching `walsh.json` and RESULTS.md exactly. 16/16 binary blocks round-trip, 96 queries / 296 steps / 0 endpoint mismatches as recorded.
- **Self-disclosed limitations — all clearly stated:**
  - Typed input routing: RESULTS.md:3 ("This measures a system given typed facts and a query plan. It leaves extraction from natural language open."), README.md:39 ("A separate extractor would be needed for arbitrary documents."), PR_BODY.md Limits.
  - High random-route dispatch: RESULTS.md:48 ("The random schedule sends 133 structured and 11 text requests to the graph... This high base rate limits sensitivity.") — 133/11/144 independently confirmed from raw gzip rows.
  - 96-token prefill cost: RESULTS.md:5 and :26 disclose the exact confound (96 tokens per structured prompt; 13,824 extra input tokens in D "include evidence and padding"), and the affected throughput/efficiency decisions are reported as PARTIAL, not spun.

---

## Observations (non-blocking, R3 — no fix required for PASS)

- **O1:** RESULTS.md summarizes the NVML range as "99.999 to 100.001 Hz"; the actual maximum is 100.00050 Hz (core arm D), which prints as 100.001 only under round-half-up. All 20 windows are comfortably inside the 99.9–100.1 Hz gate either way.
- **O2:** The literal token `UNCONTROLLED_LAPTOP_NOT_CLAIMED` appears in the JSON receipts (all 20 windows) but not in the four markdown documents; the verbatim English disclaimer sentence does appear in all four. If the org convention requires the literal token in prose too, that would be a cosmetic addition.
- **O3:** The 96-token prefill confound is disclosed quantitatively but the docs do not explicitly state in words that the D/B throughput deficit cannot be decomposed between graph overhead and prefill cost; the honest PARTIAL decisions mitigate this.

## R-item summary

| Severity | Count | Items |
| --- | --- | --- |
| R1 (blocker: leak/secret/host-path/internal-ID) | 0 | none |
| R2 (blocker: numerical/scorecard/test failure) | 0 | none |
| R3 (minor/observation) | 3 | O1, O2, O3 above |

---

# VERDICT: PASS

R1 = 0 and R2 = 0. The package is manifest-complete and clean, leak-free (including inside gzip receipts), prose-gate clean on all four documents, numerically honest down to the last printed digit against primary receipts (with the 5 PASS / 2 PARTIAL / 1 KILLED scorecard reported without cherry-picking and the uncontrolled-laptop disclaimer verbatim in all four documents), secure and parity-clean under all three Python modes with no bytecode left behind, and its counterexamples and limitations were independently reproduced and confirmed mathematically valid. The three R3 observations are cosmetic and do not block the PR.
