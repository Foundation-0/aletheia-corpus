# Blinded Verification Audit — GPU_STRIKE4 Dory-2.0-4B-SphereMap-v4-LUT4

**Auditor:** Independent blinded verifier (CPU-only: `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, `OMP_NUM_THREADS=2`)
**Date:** 2026-12-27
**Scope:** PR-ready source package (`WEIGHTS=0`) at `deliverable/` + staged local HF release at `[REDACTED_SECRET:unix_home_path]/hf-releases/dory-2.0-4b-spheremap-v4-lut4/` + parent `GPU_STRIKE4_RECEIPT.md` (claim reconciliation only)

---

## Gate 1 — Hygiene, Privacy, WEIGHTS=0, Upstream Licenses & apros

### WEIGHTS=0 Verification
- **Sprint directory** (`gpu_strike4_dory2_4b_spheremap_v4/`): **PASS** — zero `.safetensors`, `.bin`, `.pt`, `.pth`, `.ckpt`, `.gguf` files.
- **Entire `expedition/` tree**: `.bin` files exist only under `publish/aletheia-corpus/` (a separate published corpus, outside sprint scope). Sprint directory is clean.
- **Deliverable/**: zero `.o`, `.so`, ELF, or `__pycache__` — **PASS**.

### Internal ID / Privacy Scan — Deliverable
| File:Line | Hit | Severity |
|---|---|---|
| `src/launch.py:34` | `ALETHEIA_RESOURCE_GUARD_ACTIVE` env var | **CRITICAL** — internal env var name |
| `stage.sh:11` | `$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py` | **CRITICAL** — internal path + vendor name (`gemini`) + internal project name (`aletheia-research`) |

### Internal ID / Privacy Scan — Staged HF Release
**PASS** — zero hits for `/home/<user>` paths, internal IDs (`GPU_STRIKE*`, `LPI-*`, `SOP-*`, `Track S*`, `AUDIT-*`, `EXP-Q*`, `CS-*`), internal env vars, secrets, `Co-Authored-By`, or agent/CLI/LLM vendor names. (Benign English words like "local", "cursor", "trade secret" in LICENSE excluded.)

### Upstream Licenses
| Directory | LICENSE | LICENSE-APACHE-2.0.txt | NOTICE | Status |
|---|---|---|---|---|
| `deliverable/` | — | Present | `NOTICE.txt` | PASS (Apache-2.0 for bundled code; weights excluded) |
| HF staged | `LICENSE` (OpenMDW-1.1) | Present | `NOTICE_UPSTREAM_LICENSE.txt` | PASS |

### HF YAML Frontmatter (staged README.md)
- `base_model: nvidia/NVIDIA-Nemotron-Labs-Dory2.0-4B-BF16` — **PASS**
- `license_name: openmdw-1.1` — **PASS**
- `license: other` + `license_link: https://openmdw.ai/license/1-1/` — **PASS**

### NVML Telemetry & Disclaimer
- Real NVML board-power telemetry present in `interleaved.json` (100 Hz samples, `pynvml` source).
- Uncontrolled-laptop disclaimer present in all three documents (deliverable README, staged README, staged FINDINGS): *"Uncontrolled laptop thermals. The 100 Hz board readings exclude CPU and RAM. Energy readings are not guaranteed to be consistent..."* — **PASS**

### apros Gate (`verify_apros_gate.py --dupes --strict`)
| File | Failures | Warnings | Status |
|---|---|---|---|
| `deliverable/README.md` | 0 | 0 | PASS |
| staged `README.md` | 0 | 0 | PASS |
| staged `FINDINGS.md` | 0 | 0 | PASS |

### Gate 1 Verdict: **CONDITIONAL_PASS** — 2 critical hygiene hits in `deliverable/` must be fixed before PR.

---

## Gate 2 — Raw JSON/CSV vs. Claim Reconciliation (Zero Fabrication)

Independently parsed all raw JSON in `deliverable/results/` and staged `eval_nvml_receipt.json` / `quant_manifest.json` using `python3 -I -B`.

### Full 590-window (301,616 targets)
| Metric | Claimed | Raw JSON | Match |
|---|---|---|---|
| BF16 PPL | 15.591947 | 15.59194697 | OK |
| BF16 KL | 0.0 | 0.0 | OK |
| BF16 Top-1 | 100.0% | 100.0% | OK |
| v3 PPL | 16.095822 | 16.09582181 | OK |
| v3 KL | 0.05541897 | 0.05541897 | OK |
| v3 Top-1 | 88.31892% | 88.31892207% | OK |
| v4 PPL | 15.920562 | 15.92056194 | OK |
| v4 KL | 0.04565827 | 0.04565827 | OK |
| v4 Top-1 | 89.45116% | 89.45115644% | OK |
| KL reduction vs v3 | -17.61% | -17.61% | OK |
| KL delta (nats) | -0.00976070 | -0.00976070 | OK |
| PPL delta (abs) | -0.175260 | -0.175260 | OK |
| PPL excess reduction | -34.8% | -34.78% | OK (reduction in excess over BF16: (0.503875-0.328615)/0.503875) |
| Top-1 delta (pp) | +1.13223 | +1.13223 | OK |

### 32-window control (16,384 targets) — 4 ablation candidates
| Arm | Claimed PPL | Raw PPL | Claimed KL | Raw KL | Claimed Top-1 | Raw Top-1 | Match |
|---|---|---|---|---|---|---|---|
| Adaptive | 14.732219 | 14.73221858 | 0.06715684 | 0.06715684 | 87.41455% | 87.41455078% | OK |
| Six down | 14.726674 | 14.72667416 | 0.05728224 | 0.05728224 | 88.54980% | 88.54980469% | OK |
| Ranked | 14.484544 | 14.48454411 | 0.05475893 | 0.05475893 | 88.47656% | 88.47656250% | OK |
| Ranked+scale | 14.453300 | 14.45329973 | 0.04634506 | 0.04634506 | 89.59961% | 89.59960938% | OK |

### Interleaved decode (medians of 3 runs)
| Path | Metric | Claimed | Raw | Match |
|---|---|---|---|---|
| BF16 | tok/s | 3.173896 | 3.173896 | OK |
| BF16 | Board W | 43.271791 | 43.271791 | OK |
| BF16 | J/tok | 13.728036 | 13.728036 | OK |
| BF16 | tok/J | 0.072844 | 0.072844 | OK |
| BF16 | Wh/run | 0.488108 | 0.488108 | OK |
| v3 | tok/s | 13.549508 | 13.549508 | OK |
| v3 | tok/J | 0.179546 | 0.179546 | OK |
| v4 eager | tok/s | 14.643398 | 14.643398 | OK |
| v4 eager | tok/J | 0.191225 | 0.191225 | OK |
| v4 graph | tok/s | 19.470919 | 19.470919 | OK |
| v4 graph | tok/J | 0.255090 | 0.255090 | OK |
| v4 graph | Board MiB | 3479.19 | 3479.1875 | OK (rounding) |
| v4 graph | Allocator MiB | 2868.20 | 2868.1978 | OK (rounding) |

All MiB values match within 2-decimal rounding (< 0.003 MiB diff). All rate/energy values match to < 1e-6.

### Loop contraction table (test split, 512 positions)
| Loop | Claimed L2 | Raw L2 | Claimed ratio | Raw ratio | Claimed agreed/512 | Raw stable | Claimed KL | Raw KL | Match |
|---|---|---|---|---|---|---|---|---|---|
| 1 | 452.35442 | 452.35442293 | — | — | 0 | 0 | 7.9354129 | 7.93541289 | OK |
| 2 | 71.12071 | 71.12070650 | 0.15934 | 0.15934046 | 8 | 8 | 7.5409754 | 7.54097539 | OK |
| 3 | 129.27973 | 129.27972997 | 2.99887 | 2.99886976 | 27 | 27 | 6.3461787 | 6.34617868 | OK |
| 4 | 378.00253 | 378.00252736 | 3.82641 | 3.82640647 | 512 | 512 | 0.0 | 0.0 | OK |

Top-1% per loop (stable/512): 0.0%, 1.5625%, 5.2734%, 100.0% — all match.

### Gate tables (ClockGate / Margin / Entropy / Residual)
All 13 gate cells (held-out flips / KL / avg_loops / saved%) match `clock.json` raw data exactly. ClockGate shows 0 flips / 0% saved at all caps. `qualifying: []` (empty) confirms no gate met the 10% savings threshold.

### Hindsight oracle
- Claimed: 1.7578% at zero flips, 2.4902% at five flips
- Raw (`summary.json` → `clock.oracle`): `zero_pct: 1.7578125`, `five_pct: 2.490234375` — **OK**

### Calibration/test split disjointness
- Validation SHA-256: `365eb494...f3bb3e4` (512 tokens)
- Test SHA-256: `30784229...f41efd` (512 tokens)
- **DISJOINT: TRUE** — different token ID hashes confirm strict split separation.

### Scale search
- Claimed: 15.466% squared-error reduction across 202 four-bit projections
- Raw (`scale_search.json`): before=12463.83, after=10536.14 → 15.466% — **OK**

### Byte counts & architecture
| Claim | Raw | Match |
|---|---|---|
| 29/231 mixer projections in W8 | 29 w8 + 202 tables = 231 | OK |
| v4 model_bytes | 2949579424 | OK |
| v4 config_bytes | 94581 | OK |
| Weight SHA-256 | `58042494...dfccee` | OK (matches `build-ranked_multistart.json`, HF `quant_manifest.json`, and actual `model.safetensors`) |
| BF16 bytes | 8232405632 | OK |
| v3 bytes | 2947072704 | OK |
| Adaptive bytes | 2833826496 | OK |
| Six down bytes | 2947072704 | OK |

### Speedup claims
| Claim | Computed | Match |
|---|---|---|
| tok/s +43.7% (13.55→19.47) | +43.70% | OK |
| tok/J +42.1% (0.1795→0.2551) | +42.08% | OK |
| 66 MiB less board VRAM | 3545.19-3479.19 = 66.00 | OK |
| Graph 1.437× v3 tok rate | 1.4370 | OK |
| Graph 1.421× v3 tok/J | 1.4208 | OK |

### Outside-control (558 windows, 285,232 targets)
All values in FINDINGS.md match `summary.json` → `outside_control`: v3/v4 PPL, KL, Top-1, deltas, and 2.5%/97.5% bootstrap percentiles — **OK**.

### Parity
- 21 shape/format pairs, 0 FP32 bit diffs, 0 BF16 bit diffs — **OK**
- Max FP64 relative L2: 1.964e-07 (at 3072×12288) — **OK**

### Cold reload & graph-vs-eager
- `anchor_match: true`, cold reload bit-for-bit match on 2048 targets — **OK**
- `graph_token_differences: 0` (0 of 128 greedy IDs) — **OK**

### HF staged consistency
- `eval_nvml_receipt.json` == `deliverable/results/summary.json` — **IDENTICAL**
- `quant_manifest.json` matches `build-ranked_multistart.json` — **OK**
- `model.safetensors` SHA-256 matches manifest — **OK**

### Gate 2 Verdict: **PASS** — ~80/80 claims reconciled. Zero discrepancies > 1e-4 (MiB values within 2dp rounding). Zero fabrication detected.

---

## Gate 3 — SHA256SUMS Integrity

| Directory | Files in SHA256SUMS | OK | Failed | Status |
|---|---|---|---|---|
| `deliverable/` | 121 | 121 | 0 | **PASS** (100%) |
| HF staged | 42 | 42 | 0 | **PASS** (100%, incl. 2.95 GB `model.safetensors`) |

Zero `.o`/ELF/`__pycache__` in `deliverable/` — **PASS**.

---

## Gate 4 — Zero Bare `assert` & Python R4 Parity

### AST scan for `ast.Assert`
| Directory | `.py` files scanned | Bare asserts | Parse errors |
|---|---|---|---|
| `deliverable/` | 23 | **0** | 0 |
| HF staged | 3 | **0** | 0 |

### Unclosed file handles
2 `open()` calls found, both inside `with` blocks (properly closed):
- `src/common.py:38` — `with open(p, "rb") as f:`
- `src/select_candidate.py:23` — `with open(path, "rb") as f:`

### Compilation checks
| File | Command | Result |
|---|---|---|
| `src/ordered.cpp` | `g++ -fsyntax-only -std=c++17 -Wall -Wextra -Werror` | PASS (exit 0) |
| `src/project.cu` | `nvcc -std=c++17 -arch=sm_86 -O3 --shared -Xcompiler=-fPIC,-Wall,-Wextra,-Werror -Werror all-warnings -c` | PASS (exit 0) |
| HF `project.cu` | same | PASS (exit 0) |

All `/tmp/*.o` files deleted after each check.

### `reproduce_cpu.sh`
**Not present.** Only `reproduce.sh` exists, which requires GPU (CUDA). CPU-only unit checks could not be run as no CPU-specific repro script exists. The `src/portable.py` script is designed for CPU-only verification but was not executed (would require model weights, which are excluded from `deliverable/`).

### Gate 4 Verdict: **PASS** — 0 bare asserts, all file handles closed, all sources compile clean.

---

## Gate 5 — Honest Falsification & Scope Accounting (Law 4)

| Disclosure | Deliverable README | Staged README | Staged FINDINGS | Receipt |
|---|---|---|---|---|
| `Adaptive loops: Ineligible` | **MISSING** | Present (line 83) | Present (line 50) | Present (line 23) |
| ClockGate 0% savings | Shown in gate table (all zeros) | Shown in gate table | Shown in gate table | Shown in gate table |
| Hindsight max 1.7578% | Present (line 34) | Present | Present (line 74) | Present |
| Expansive ratios 2.999×/3.826× | Shown in loop table | Shown in loop table | Shown in loop table (line 72) | Shown in loop table |
| 512 test positions overlap control windows | Present (line 36) | Present | Present (line 80) | Present |
| Uncontrolled laptop NVML disclaimer | Present (line 52) | Present (line 71-73) | Present (line 52) | Present |
| Graph-vs-eager 0/128 diff | Present (line 54) | Present (line 63) | Present (line 96) | Present |
| No gate saved 10% at ≤5 flips | Present (line 46) | Present (line 65) | Present (line 92) | Present |

### Gate 5 Verdict: **CONDITIONAL_PASS** — All mandatory disclosures present except "Adaptive loops: Ineligible" is missing from `deliverable/README.md` (present in all other documents). The deliverable README uses a simplified decode table without the ineligible row.

---

## Gate 6 — Proactive CodeQL C++/CUDA Security Audit

### Files audited
- `deliverable/src/project.cu` (94 lines)
- `deliverable/src/ordered.cpp` (55 lines)
- `deliverable/src/dory_lut4_v4.py` (402 lines, embedded CUDA via `project.cu` compile)
- HF staged `project.cu` (identical to deliverable copy)

### Integer overflow analysis (signed/unsigned 32-bit → size_t/int64_t)

| Location | Pattern | Analysis | Risk |
|---|---|---|---|
| `project.cu:21` | `sz(blockIdx.x)*8` | Cast to `size_t` **before** multiplication. 64-bit result. | **SAFE** |
| `project.cu:59` | `sz(blockIdx.x)*4+threadIdx.x/32` | `sz(blockIdx.x)*4` is 64-bit. `threadIdx.x/32` is 32-bit division (max value 3 with blockDim=128), then zero-extended on addition. | **SAFE** (bounded) |
| `project.cu:24` | `group*64+lane*2` | All operands `sz` (64-bit). | **SAFE** |
| `project.cu:33` | `(row+r)*(k/64)+group` | All `sz`. Max value ~134M, fits in 64-bit. | **SAFE** |
| `project.cu:34` | `q[g*32+lane]` | `g` is `sz`, `g*32` is 64-bit multiplication. Max ~4.3B, fits in 64-bit. | **SAFE** |
| `project.cu:62` | `row*(k/4)+i` | All `sz`. | **SAFE** |
| `project.cu:88-93` | `<<<n/4,128>>>`, `<<<n/8,128>>>` | `n` is `sz` (64-bit param), `n/4` and `n/8` are `size_t` implicitly narrowed to `unsigned int` for grid dim. Values bounded by validation (`n≤131072` → `n/4≤32768`, `n/8≤16384`). | **SAFE** (bounded, but implicit narrowing pattern) |
| `ordered.cpp:17` | `x[j]*float(d[j])` | `j` is `sz`, loop bounded by `k≤65536`. | **SAFE** |
| `ordered.cpp:30` | `w[i*k+j]` | All `sz`. Max index ~8.6B, fits in 64-bit. Caller must allocate `n*k` elements. | **SAFE** (caller contract) |

### Bounds checks
- `launch()` (project.cu:85-86): validates `!x||!q||!s||!y||!n||n>131072||n%8||!k||k>65536||k%64` — **PASS**
- `ordered()` (ordered.cpp:8): validates `!k||k%64||k>65536||!n||n>131072` — **PASS**
- `ordered_direct()` (ordered.cpp:38): same validation — **PASS**

### Narrowing casts in dim3/cuBLAS calls
- Grid dimensions `n/4` and `n/8` use implicit `size_t`→`unsigned int` conversion in `<<<>>>` syntax. Values are pre-validated to fit. **No cuBLAS calls present.**

### Compilation cleanliness
- `project.cu`: `nvcc -std=c++17 -arch=sm_86 -O3 --shared -Xcompiler=-fPIC,-Wall,-Wextra,-Werror -Werror all-warnings -c` → **exit 0, zero warnings**
- `ordered.cpp`: `g++ -fsyntax-only -std=c++17 -Wall -Wextra -Werror` → **exit 0, zero warnings**
- HF staged `project.cu`: same nvcc command → **exit 0, zero warnings**

### Gate 6 Verdict: **PASS** — No integer-overflow, no out-of-bounds, no narrowing-cast vulnerabilities. All size_t arithmetic correctly promotes before multiplication. Input validation present at all entry points. All files compile clean with strict warnings. Zero pre-PR fixes required.

---

## Gate 7 — Dual Readiness Checklists

### (A) Org PR Checklist — `Moissanite-Labs/quant` (or `kernels`)

| # | Item | Status |
|---|---|---|
| 1 | WEIGHTS=0 (zero model files in package) | PASS |
| 2 | Zero `.o`/ELF/`__pycache__` | PASS |
| 3 | SHA256SUMS 100% OK | PASS (121/121) |
| 4 | Zero bare `assert` in Python | PASS |
| 5 | No internal IDs / paths / env vars | **FAIL** — `src/launch.py:34` (`ALETHEIA_RESOURCE_GUARD_ACTIVE`), `stage.sh:11` (`$HOME/.gemini/.../aletheia-research/...`) |
| 6 | No agent/CLI/LLM vendor names | **FAIL** — `stage.sh:11` (`gemini`) |
| 7 | Upstream license files present | PASS (`LICENSE-APACHE-2.0.txt`, `NOTICE.txt`) |
| 8 | apros gate clean | PASS (0/0) |
| 9 | All claims reconcile with raw data | PASS |
| 10 | C++/CUDA compiles clean, no security issues | PASS |
| 11 | Honest falsification disclosures | **PARTIAL** — "Adaptive loops: Ineligible" missing from README |
| 12 | `deliverable/` ONLY (no parent files) | PASS |

**PR Readiness: NOT READY** — 2 critical hygiene fixes required (items 5, 6) + 1 disclosure gap (item 11).

### (B) SOP-13 Public HF Checklist — `[REDACTED_SECRET:unix_home_path]/hf-releases/dory-2.0-4b-spheremap-v4-lut4/`

| # | Item | Status |
|---|---|---|
| 1 | HF YAML frontmatter (`base_model`, `license_name`) | PASS |
| 2 | Upstream license files (`LICENSE`, `LICENSE-APACHE-2.0.txt`, `NOTICE_UPSTREAM_LICENSE.txt`) | PASS |
| 3 | No internal IDs / paths / secrets | PASS |
| 4 | No agent/CLI/LLM vendor names | PASS |
| 5 | SHA256SUMS 100% OK (incl. model.safetensors) | PASS (42/42) |
| 6 | Weight SHA-256 matches manifest | PASS |
| 7 | NVML telemetry + uncontrolled-laptop disclaimer | PASS |
| 8 | Honest falsification disclosures | PASS (all present) |
| 9 | apros gate clean | PASS (0/0 on README + FINDINGS) |
| 10 | Zero bare `assert` | PASS |
| 11 | `project.cu` compiles clean | PASS |
| 12 | `config.json` contains centroids (94,581 bytes) | PASS |
| 13 | Tokenizer files present | PASS |
| 14 | Held awaiting PI sign-off | **PENDING** — DO NOT PUSH |

**HF Release Readiness: READY (pending PI sign-off)** — All technical checks pass. Release is staged locally and must NOT be pushed to HF until PI approval.

---

## Summary of Findings

### Critical (must fix before PR)
1. **`deliverable/src/launch.py:34`** — Internal env var `ALETHEIA_RESOURCE_GUARD_ACTIVE` must be removed or renamed.
2. **`deliverable/stage.sh:11`** — Internal path `$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py` contains vendor name (`gemini`) and internal project name (`aletheia-research`). Must be removed or replaced with a generic guard invocation.

### Minor (should fix before PR)
3. **`deliverable/README.md`** — Missing "Adaptive loops: Ineligible" row in decode table (present in all other docs).

### Informational
4. No `reproduce_cpu.sh` exists — CPU-only reproduction path is not available for verifiers without GPU.
5. Grid dimension computations in `project.cu` use implicit `size_t`→`unsigned int` narrowing in `<<<>>>` syntax. Values are pre-validated to fit, but explicit casts would be more defensive.

---

VERDICT: CONDITIONAL_PASS

The staged HF release is clean and ready for PI sign-off. The deliverable source package requires 2 critical hygiene fixes (internal env var and internal path/vendor name in `stage.sh` and `launch.py`) and 1 minor disclosure addition before it is PR-ready. All empirical claims reconcile perfectly with raw data — zero fabrication detected. All code compiles clean with zero security issues.