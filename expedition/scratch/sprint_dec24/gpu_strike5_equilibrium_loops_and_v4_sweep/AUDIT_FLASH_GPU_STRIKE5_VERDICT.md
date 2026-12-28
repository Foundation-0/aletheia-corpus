# AUDIT FLASH — `GPU_STRIKE5` 7-Gate Blinded Verification Verdict

Target: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike5_equilibrium_loops_and_v4_sweep`
Mode: strictly CPU-only (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`,
`OMP_NUM_THREADS=2`). GPU untouched. All raw numbers re-parsed with auditor-written
zero-shared-code scripts; replay run with the deliverable's own `src/replay.py`.

## 7-Gate table

| Gate | Result | Evidence |
| --- | --- | --- |
| 1 — Hygiene, privacy, `WEIGHTS=0`, licenses, `apros` | **CONDITIONAL** | Zero weight/ELF/`.o`/`.so`/`__pycache__` anywhere in the tree incl. tarball (64 entries, clean). `verify_apros_gate.py --dupes --strict`: `README.md` PASS 0/0, `BENCHMARK.md` PASS 0/0, exit 0. Real 100 Hz NVML telemetry + uncontrolled-laptop disclaimer present in receipt (line 2), README (lines 28, 45), BENCHMARK (line 172) and every `.nvml.json`. **Hits (5):** internal env var and internal paths — see remediation R1–R2. |
| 2 — Raw JSON/CSV vs claims (zero fabrication) | **PASS** | Every headline number reconciled exactly: Dory bridge (5.273/21.875/64.648/67.773%, PPL 8094.334→16.349, oracle 1.758→48.730%, full PPL 11.178, margin 10.400/14.600%); loops A/B/C (val4/test4/test8 PPL, mean ratios, certified 0/2.7676/30.811 and 0/2.9062/27.344, 844/1024 exits, +3.66% tok/s, +2.65% tok/J, 1024/1024 SHA match, −4.09% B decode, all 18 gate cells × 3 arms); Qwen 5 arms and Gemma 4 arms (PPL/KL/Top-1/Top-5/bits/decode medians); all 7 stage rows (s, Hz, W, Wh, J/tok, tok/J, torch/board MiB, Exit MiB=2, `cleanup_bytes=0`); secondary claims (784 parity comparisons max 5.28e-07; Gemma mean rel-L2 0.09399/0.09052/0.08288; 4.34789 = 4.3364 payload + metadata bits; max sample gap 0.832 s / 10.13 ms). Zero discrepancies. |
| 3 — Zero-shared-code CPU replay + 3-mode parity | **PASS** | AST scan of all 16 `.py`: **0 bare `assert`**. `src/replay.py` under `-I -B`, `-I -O -B`, `-I -B -W error`: all exit 0, byte-identical stdout (md5 `788b6229…`), empty stderr: "CPU replay passed. All thresholds, envelopes, quality totals and energy intervals verified." (System python3 lacks NumPy; used the interpreter `reproduce_cpu.sh` itself defaults to, Python 3.12.16 + NumPy 2.5.5, CPU-only.) Independent Gate-2 parsing was done with auditor-owned code sharing zero files with the deliverable. |
| 4 — C++/CUDA static safety | **CONDITIONAL** | `project.cu` + `fit.cu` compile clean under the project's own flags (`nvcc -arch=sm_86 -std=c++17 -O3 -Xcompiler=-Wall,-Wextra,-Werror -Werror all-warnings`, exit 0 both). No signed/unsigned `int*int→size_t` widening hazards (all index products are `sz`-typed; `static_assert(sizeof(sz)==8)`). No shift-amount overflow. **But** an extra `-Wconversion` probe surfaces 4 implicit `size_t→unsigned` grid-dim narrowings (guarded, low severity) — remediation R3. CodeQL unavailable in this environment (receipt discloses this honestly). |
| 5 — `SHA256SUMS` integrity | **PASS** | `sha256sum -c SHA256SUMS`: **60/60 OK**, exit 0; zero missing, zero untracked; manifest SHA-256 `153a8d88…47ea63e` matches the receipt exactly. |
| 6 — Honest novelty & scope (Law 4) | **PASS** | All required caveats stated plainly in receipt and BENCHMARK.md: single-seed bundled A/B/C interventions ("changes several things together and uses one seed"); Arm A already contracted on average; Qwen kill-gate failure ("Qwen missed the joint target"); Dory estimate excludes prefix feedback & repeated output layers; Gemma BF16 185.37 > NF4 172.39 disclosed with the small-sample raw-text caveat. No overclaim found in either prose document. |
| 7 — SOP-27 why-peel + T1–T4 sieve | **PASS** | `SOP27_WHY_PEEL_GPU_STRIKE5.md` written: all three surprises peeled through T1–T4 with explicit per-surprise TRUE_BEDROCK / FALSE_BEDROCK_SUSPECT verdicts and 5 future-back unlocks. |

## Gate 1 hit list (every hit, with severity)

| # | Location | Hit | Severity |
| --- | --- | --- | --- |
| 1 | `deliverable/src/launch.py:35` | `ALETHEIA_RESOURCE_GUARD_ACTIVE` — internal `ALETHEIA_*` env var | Medium |
| 2 | `deliverable/stage.sh:7` | `$HOME/.venvs/aletheia-gpu/bin/python3` | Medium |
| 3 | `deliverable/stage.sh:8` | `$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py` | Medium |
| 4 | `deliverable/reproduce_cpu.sh:5` | `$HOME/.venvs/aletheia-gpu/bin/python3` (default `PYTHON`) | Medium |
| 5 | `deliverable/README.md:23` | `"$HOME/.venvs/aletheia-gpu/bin/python3"` in docs | Low (documentation) |

No hits for: `GPU_STRIKE*`, `LPI-*`, `SOP-*`, `Track S*`, `AUDIT-*`, `EXP-Q*`,
`CS-*`, `#45xx`, `/home/<user>` absolute paths, secrets, `Co-Authored-By`, or
agent/model/vendor names (outside legitimate upstream names Qwen/Gemma/Dory/
PyTorch/CUDA/NVIDIA/HF). Scans covered all plain files, all `.json`/`.mib`/`.csv`,
and decompressed `.csv.gz` contents. No LICENSE file is present, but no
third-party code is vendored either — all source is original, so no license
obligation is triggered; upstream models are referenced nominatively only.

## Gate 4 hit list

| # | Location | Hazard | Severity |
| --- | --- | --- | --- |
| 1 | `src/project.cu:105` | `const unsigned grid=(a.n+3)/4;` — implicit `size_t→unsigned` | Low (guarded: `n≤65536` ⇒ grid ≤ 16384) |
| 2 | `src/project.cu:109` | `dim3((a.k+255)/256, b)` — implicit narrowing ×2 | Low (guarded: `k≤65536`) |
| 3 | `src/project.cu:148` | `dim3(n/4, b)` in `w8` — implicit narrowing ×2 | Low (guarded: `n≤65536`, `b≤65535`) |
| 4 | `src/fit.cu:99` | `encode<<<(groups+3)/4, …>>>` — implicit narrowing | Low (guarded: groups ≤ 2^26 ⇒ grid ≤ 2^24 < 2^31) |

All four are bounded by entry-guard checks, so no exploitable overflow exists
today; they are latent hazards if the guards are ever relaxed.

## Remediation list (required for full PASS)

- **R1 (Gate 1, Medium):** neutralize internal identifiers in the deliverable —
  rename `ALETHEIA_RESOURCE_GUARD_ACTIVE` to a generic name (e.g.
  `RESOURCE_GUARD_ACTIVE`) in `src/launch.py:35`, and replace the hardcoded
  `$HOME/.venvs/aletheia-gpu` / `$HOME/.gemini/...` defaults in `stage.sh:7-8`,
  `reproduce_cpu.sh:5` and `README.md:23` with neutral placeholders
  (e.g. `${PYTHON:-python3}`, `${RESOURCE_GUARD:?set RESOURCE_GUARD}`).
  Re-run `sha256sum` manifest update afterwards.
- **R2 (Gate 1, Low):** documentation line `README.md:23` should use the same
  neutral placeholder as R1.
- **R3 (Gate 4, Low):** add explicit `unsigned(...)` casts (or `unsigned` loop
  variables) at `project.cu:105,109,148` and `fit.cu:99` so the grid-dim
  narrowing is visible and `-Wconversion`-clean.
- **R4 (optional, Gate 2 note):** no action required — the prose "4.348 bits"
  was independently reconciled as payload 4.3364 + runtime metadata
  (15,006,208 bits / 1,310,195,712 weights = 0.01145) = 4.34789, and
  BENCHMARK.md already discloses the payload-vs-total distinction.

## PR #106 readiness checklist

| Item | Status |
| --- | --- |
| Zero weights / binaries / caches in package | Ready |
| `apros` strict prose gate 0/0 on all `.md` | Ready |
| All headline numbers reconcile with raw JSON/CSV | Ready |
| 3-mode CPU replay byte-identical, exit 0, zero bare asserts | Ready |
| `SHA256SUMS` 60/60, manifest hash matches receipt | Ready (must be regenerated after R1–R3 edits) |
| Caveats / kill-gate failures stated honestly | Ready |
| Internal env vars and `$HOME` internal paths removed | **Blocked on R1–R2** |
| `-Wconversion`-clean grid dims | **Blocked on R3** (low severity) |
| SOP-27 why-peel with T1–T4 verdicts | Ready (`SOP27_WHY_PEEL_GPU_STRIKE5.md`) |
| CodeQL static scan | Unavailable in this environment; receipt discloses this — accept manual inspection record or run CodeQL in CI before merge |

## VERDICT: CONDITIONAL_PASS

The science package is numerically honest — every claim in
`GPU_STRIKE5_RECEIPT.md` and `deliverable/README.md`/`BENCHMARK.md` reconciled
exactly against raw data, the replay is 3-mode byte-identical, hashes are
60/60, and all Law-4 caveats are stated. The package is **not** ready to
publish as-is: five internal-identifier hits (R1–R2) breach the blinding
hygiene rules and four guarded implicit grid-dim narrowings (R3) should be
made explicit. All remediations are mechanical, local to five lines plus
three casts, and require a `SHA256SUMS` regeneration. After R1–R3 land and
the manifest is refreshed, this audit converts to PASS with no re-review of
the numerical content required.
