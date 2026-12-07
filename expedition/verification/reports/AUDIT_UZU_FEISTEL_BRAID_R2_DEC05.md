# Blinded 2-Arch H4 R2 Re-Audit Report — `EXP-UZU-FEISTEL-TRELLIS-HAD163-SILIKERNELS` (`uzu-feistel-braid`)

- **Audit ID:** `AUDIT-UZU-FEISTEL-BRAID-R2`
- **Date (UTC):** `2026-12-06T03:23Z`
- **Auditor:** `council-uzu-r2` (`#6975`, `SOP-11` / `SOP-14` / `SOP-20`, strict `H4` Zero-Claude, `$0.00` GPU/API spend, `<350 MiB` RAM, audit targets untouched read-only)
- **Prior Audit:** `AUDIT-UZU-FEISTEL-BRAID` (`AUDIT_UZU_FEISTEL_BRAID_DEC05.md`, `HOLD`: `P0: 0 | P1: 3 | P2: 16`) -> Remediated by `uzu-braid-r2-fix` (`UZU_BRAID_R2_FIX_RECEIPT.md` `sha256:0ae30b217b095e22ec54b3c16879094af153c21e1aacfb2e35b3f1fcac9a7f4b`)
- **Verdict:** **`BLINDED_PASS`** (**`P0: 0 | P1: 0 | P2: 15`**; **`3/3` R1 `P1`s and `14/16` R1 `P2`s verified `CLOSED` with `0` regressions; cleared for `SOP-14` promotion into `Moissanite-Labs/sili-vertical` (`EKA-1`) / `SiliQuant`**)
- **Key Adjudication & Empirical Proof:**
  - Panel B (`vibe`, `mistral-large-4-0`) returned clean **`PASS`** (`P0: 0 | P1: 0 | P2: 2`, with `P2-2` disproven on host).
  - Panel A (`hermes`, `deepseek/deepseek-v4.1-flash-1017`) confirmed **`P0: 0`** (formal Lean proofs, exact-$\mathbb{Q}$ oracle, `X_cal`/`X_test` isolation, C11 safety, and report/JSON parity sound) and raised `3` `P1`s + `12` `P2`s. Host verification resolved all `3` Panel A `P1`s cleanly to non-blocking `P2`s:
    1. Panel A `P1-1` (`--check` default `run_lean=False`): live isolated `lake build` (`0w`), `lake env lean VerifyAxioms.lean` (`AXIOMS_LOG_EXACT_MATCH=1`), `leanchecker --fresh` (`BF16BitPack RC=0`, `VerifyAxioms RC=0`), and `--check --run-lean` all passed live on host (`P2-1`).
    2. Panel A `P1-2` (`KG-3.criteria` `"SQNR"` wording): `STAGE1_REPORT.md:16,58` and `STAGE1_VERDICT.json:299-363` explicitly label `D1_no_diag` as `out-of-sample output SQNR` (`_y_db`) and annotate `6.47 dB *(nullspace proj.)*` weight SQNR (`P2-2`).
    3. Panel A `P1-3` (`N_cal = K = 64` headline operating point): a live `5`-seed host sensitivity sweep (`N_cal ∈ {64, 256, 512}`) proved `N_cal = 64` is a *conservative lower bound*: at `N_cal = 512 = 8K`, `D1_no_diag` climbs to **`20.34 / 25.24 / 29.99 dB`** (`+9.76 / +13.44 / +20.02` vs B; `+7.60 / +4.72 / +2.75` vs C) on heavy-tail MoE and **`25.81 / 30.80 / 33.41 dB`** (`+9.74 / +11.56 / +17.53` vs B; `+15.22 / +12.24 / +8.44` vs C) on `EKA-1` (`P2-3`).
- **Audited Targets (`$0.00`, Untouched Read-Only, `0` `.lake/`, `PYCACHE=0`, `0` ELF):**
  - `$HOME/Projects/expedition/studies/uzu-feistel-had163-braid/BF16BitPack.lean` (`1,224` lines, `sha256:bd1bba87602f57e83d00f904640febcf24ea8426a49671aa4245c4d11d68e648`)
  - `$HOME/Projects/expedition/studies/uzu-feistel-had163-braid/VerifyAxioms.lean` (`59` lines, `sha256:be3beaa490506ec9b122b9999f0985bf48ad998e006dc2333891f0e9a0d0eebe`)
  - `$HOME/Projects/expedition/studies/uzu-feistel-had163-braid/axioms.log` (`47` lines, `sha256:a4fc584e63c50a628d2a93fc06699d251636e682e1fab6158e42f5978fdfab7c`)
  - `$HOME/Projects/expedition/studies/uzu-feistel-had163-braid/stage1_feistel_had163_verify.py` (`2,802` lines, `sha256:0cf4c015f73ed3a9be19a1f97d4754f3ef45c03f89dd5268de816e0ea2ddc82d`)
  - `$HOME/Projects/expedition/studies/uzu-feistel-had163-braid/feistel_trellis_bench.c` (`732` lines, `sha256:241e913e21843c31c62d574199a4ca17e66988e654bbbe3bd81301028af88f34`)
  - `$HOME/Projects/expedition/studies/uzu-feistel-had163-braid/lakefile.toml` (`9` lines, `sha256:2989452568b078d0d02350abb43392ac16862d1fc9fb2ccd6e08e813ab322edf`)
  - `$HOME/Projects/expedition/studies/uzu-feistel-had163-braid/lake-manifest.json` (`6` lines, `sha256:dbaa04c15563e615ad803f02ecc0a043b2a17ea502c94c7b86c5806d187e2424`)
  - `$HOME/Projects/expedition/studies/uzu-feistel-had163-braid/lean-toolchain` (`1` line, `sha256:582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a`)
  - `$HOME/Projects/expedition/studies/uzu-feistel-had163-braid/STAGE1_VERDICT.json` (`447` lines, `sha256:085136badd1be54e186bce1dc88e62c7b3d935d549dd05bc1cd85f5d0892c59f`)
  - `$HOME/Projects/expedition/studies/uzu-feistel-had163-braid/STAGE1_REPORT.md` (`116` lines, `sha256:956f418d73f86eb4877f2a042567270ee14ce7462355efbdc515b16a2b95bfce`)
  - `$HOME/Projects/expedition/studies/uzu-feistel-had163-braid/stage1_results.json` (`1,843` lines, `sha256:b2971a76f95caa26dd026e9bdf0dacc7f7938ed18b43375be249e12a66e892f8`)
  - Companion receipt verified RO: `$HOME/Projects/expedition/scratch/UZU_BRAID_R2_FIX_RECEIPT.md` (`44` lines, `sha256:0ae30b217b095e22ec54b3c16879094af153c21e1aacfb2e35b3f1fcac9a7f4b`)
- **Snapshot Isolation:** Clean read-only snapshot staged at `$HOME/.cache/aletheia-snaps/uzu_braid_r2_audit/` (`11` files `0444`, dir `0555`; zero `.lake`, zero `.pyc`, zero ELF, zero host paths; blinded prompt `sha256:e83e058085c72b6cc83ba8fbe6f9f55e25d59ece9cb0169740cb271257534875` with zero model/vendor/tier/CLI/host-path tokens), deleted cleanly post-verdict (**`SNAP_GONE=1`**).

---

## 1. Host Independent Verification Matrix (`$0.00`, CPU-Only, Targets Untouched)

| Gate | Command / Scope | Observed Result |
|---|---|---|
| **Direct Isolated `lake build` + `leanchecker`** | Temp-dir `/tmp/uzu_r2_lean_direct_*` (`leanprover/lean4:v4.36.0`, `"packages": []`, deleted) | **`RC=0`**, `7/7` jobs, **`0` errors, `0` warnings**; `lake env lean VerifyAxioms.lean` `RC=0` (`0 B` stderr, `AXIOMS_LOG_EXACT_MATCH=1`); **`leanchecker --fresh BF16BitPack RC=0`**, **`VerifyAxioms RC=0`** |
| **Fail-Closed `--check --run-lean` + `3x --check`** | `python3 -I -B --check --run-lean`, `python3 -I -O -B --check`, `python3 -I -B -W error --check` | **`3/3 PASS`**: `47/47` public theorems (`30` private theorems + `4` private defs), `8 [] / 7 [propext] / 32 [propext, Quot.sound]` (`0` disallowed), `effective_bpw_arms_verified: 6`, `report_bytes: 17867`, `r5_gate_negative_controls: PASS` (`R5_GATE_CONTROLS_OK=1`), `canonical_sha256: b90e4018e6b1390acc2139402122bb457342662981f43ca22f746a7dd7e770bd` |
| **Exact-$\mathbb{Q}$ Python (`3x -I` Full Run)** | `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` on `stage1_feistel_had163_verify.py` (outputs to `/tmp`, verified vs `stage1_results.json`, deleted) | **`3/3 RC=0`**, `0 B` stderr, `0` bare `assert`s, `VmHWM = 37.26–37.29 MiB << 300 MiB`, **`3X_EXACT_MATCH_ON_DISK=1`** (`b90e4018e6b1390acc2139402122bb457342662981f43ca22f746a7dd7e770bd`) |
| **C11 `ASan+UBSan` + Clean `-O2` (`-pedantic-errors`)** | `/tmp/uzu_r2_c_*`: `-std=c11 -O2 -Wall -Wextra -Werror -pedantic-errors -fsanitize=address,undefined -fno-sanitize-recover=all` and clean `-O2 -pedantic-errors` (deleted) | **`ASan+UBSan RC=0`**, `0 B` build/run stderr, `dot_err = 0.000000000000`, `bench_diff = 0.000016451`, `3/3` R5 caught, `ratio = 1.038490 <= 1.15`; **Clean `-O2` `RC=0`**, `0 B` stderr, `arm_b = 1.0941` (`[1.0633, 1.1299]`, IQR `0.0132`), `arm_d = 1.1073` (`[1.0887, 1.1210]`, IQR `0.0273`), **`ratio = 1.012094 <= 1.15`**, `lut = 0.6121`, `unrot = 9.4362`, `sink_checksum = -1336.892859`; **`0` ELF left behind** |
| **Host `N_cal` Sensitivity Probe (`P1-3` Adjudication)** | `5` seeds (`101..505`), `M=16, K=64`, `N_cal ∈ {64, 256, 512}`, `2b/3b/4b` across `gaussian_null`, `heavy_tail_outlier_moe`, `low_rank_correlated_eka1` | **`heavy_tail` (`N_cal=512=8K`):** `D1_no_diag = 20.34 / 25.24 / 29.99 dB` (`+9.76 / +13.44 / +20.02` vs B; `+7.60 / +4.72 / +2.75` vs C); **`EKA-1` (`N_cal=512=8K`):** `25.81 / 30.80 / 33.41 dB` (`+9.74 / +11.56 / +17.53` vs B; `+15.22 / +12.24 / +8.44` vs C); **`gaussian_null` (`N_cal=512`):** `-1.09 / -1.20 / -0.87 dB` vs B (proves `N_cal=64` is conservative & confirms isotropic `D0` fallback) |
| **`aletheia audit-check`** | Full study dir & clean snapshot (`--lean-audit --allow-project-import BF16BitPack --safety-scan --include-host-hygiene --strict-ancestors --strict-unseeded`), plus report/critiques/log | **Study dir `11/11 PASS` (`0` `.lake`, `0` findings/leaks/notices/bare asserts/pycache)**; **Snapshot `11/11 PASS`**; report, critiques, and `AUDIT_LOG.md` `PASS` |

---

## 2. R1 Closure Verification Matrix (`3/3 P1 + 14/16 P2 CLOSED`, `0` Regressions)

| R1 Finding | Status | Verified R2 Closure Evidence |
|---|---|---|
| **`R1 P1-1` (`diag_d` rate omission)** | **CLOSED** | Promoted zero-extra-bit `D1_no_diag` (`diag_d = 1`, `0.0` extra bpw, exact `2.6875 / 3.65625 / 4.625 bpw == Arm B == Arm D0`, `18/26/33 B` row lengths) as primary `BRAID` arm; recorded full 6-arm `effective_bpw` in `stage1_results.json` & `STAGE1_VERDICT.json` with fail-closed `verify_effective_bpw_parity` + R5 tamper gate; isolated `D1_diag` as explicit ablation (`3.6875/4.65625/5.625` BF16, `4.6875/5.65625/6.625` FP32 at `M=16`, `matched_bpw_vs_trellis_arms: false`). |
| **`R1 P1-2` (`SOP-22b` monotonicity)** | **CLOSED** | Removed false `"monotonically"` and `"+0.55..+5.15"` claims from both `STAGE1_REPORT.md` & `STAGE1_VERDICT.json` (enforced fail-closed by `--check`); added deterministic `render_stage1_report` verified byte-for-byte against `STAGE1_REPORT.md` (`17,867 B`) reporting exact per-bitwidth ranges (`2b`: `-0.12` at `p=1.0` -> `+0.55..+3.02`; `3b`: `-0.10` at `p=1.0` -> `+0.90..+5.15` peak at `p=0.0625`, tapering to `+4.58` / `+4.585` at `p=0.03125`). |
| **`R1 P1-3` (`VerifyAxioms` gate)** | **CLOSED** | Added character-level Lean comment/string stripper + declaration/scope parser covering `47/47` public theorems in exact order, strict `#print axioms <= {propext, Quot.sound}` check against `axioms.log`, `--check --run-lean` isolated `lake build` (`0w`) + `AX_LOG_DRIFT` + `leanchecker --fresh` (`BF16BitPack` & `VerifyAxioms` `RC=0`), and R5 omitted-lemma / forbidden-axiom negative controls. |
| **`R1 P2-1..11, 13..15` (`14/16` `P2`s)** | **CLOSED** | C11 `-std=c11 -pedantic-errors` clean (`static const uint32_t`), `clock_gettime` & partial-alloc `free` checks, `had163_transpose_unrot_f32` + self-test inverse, `out_b` vs `out_lut` check (`0.000016451`), `[min, max, IQR]` spread, `st0..st7` naming; Python `x <= 1023` & `<1e-6` docstrings, `MASK32`, fail-closed `read_vm_hwm_mib`, `.lake/` removed; `R1 P2-12` & `P2-16` intentionally left out of R2 scope. |

---

## 3. Blinded Multi-Arch External Panel Provenance & Adjudication (`H4` Zero-Claude)

| Reviewer CLI | Model | Invocation & Telemetry | Raw Verdict | Host Adjudication |
|---|---|---|---|---|
| `hermes` **(Panel A)** | `deepseek/deepseek-v4.1-flash-1017` | `ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --read-only --timeout 540` (`route=PASS h4=PASS`), `331.3s`, `rc=0`, `21,681 B` / `344L` log `24fd9a4a...`, `homing=ORBITING p_fail=0.17 score=+0.67` | **`REVISE`** (`P0: 0 \| P1: 3 \| P2: 12`) | **Confirmed `0` P0s across Lean, exact-$\mathbb{Q}$, `X_cal`/`X_test`, C11 UB/OOB, and report/JSON numeric parity.** **Downgraded `P1-1` -> `P2-1`** (live `--check --run-lean`, `lake build 0w`, `AXIOMS_LOG_EXACT_MATCH=1`, `leanchecker --fresh 2/2 RC=0`); **Downgraded `P1-2` -> `P2-2`** (`STAGE1_REPORT.md:16,58` & `STAGE1_VERDICT.json:299-363` already specify `output SQNR` / `y_db`); **Downgraded `P1-3` -> `P2-3`** (host `N_cal={64,256,512}` probe proved `N_cal=64` is conservative lower bound); tracked all `12` `P2`s (`P2-4..P2-15`). |
| `vibe` **(Panel B)** | `mistral-large-4-0` | `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360` (`--enabled-tools read_file`, `--max-turns 48`, `route=PASS h4=PASS`), `76.2s`, `rc=0`, `6` turns, `19` RO `file_system.read_file` / `1` denied `file_system.bash`, `426,542 B` JSON log `6c4c3399...`, `5,737 B` critique `6806136f...`, `homing=CONVERGING p_fail=0.13 score=+0.75` | **`PASS`** (`P0: 0 \| P1: 0 \| P2: 2`) | **Confirmed Pure-`Init` Lean isolation, `47/47` coverage, `X_cal`/`X_test` isolation, C11 safety, and exact cross-artifact parity.** **Upheld `P2-1`** (`37.0` vs `37.12 MiB` RSS, merged into `P2-4`); **Disproved `P2-2`** (`grep -c "^private theorem "` = `30`, matching `verify_lean_gate`). |
| **Host Council** | CPU + Lean `4.36.0` + Python `3.14` + GCC `16.2` | Direct `lake build` + `leanchecker --fresh` + `--check --run-lean` + `3x -I` + C11 `ASan+UBSan` + `-O2 -pedantic-errors` + `N_cal` probe + `audit-check` (`SNAP_GONE=1`) | **`BLINDED_PASS`** (`P0: 0 \| P1: 0 \| P2: 15`) | **All `3/3` R1 `P1`s closed with `0` regressions; `0` P0s and `0` blocking P1s remain. Cleared for `SOP-14` promotion.** |

Full verbatim panel critiques archived at `$HOME/Projects/expedition/scratch/BLIND_AUDIT_UZU_BRAID_R2_CRITIQUES.md`.

---

## 4. Non-Blocking `P2` Observations (`P0: 0 | P1: 0 | P2: 15`) & Disproven Claim

### Disproven Panel Finding
- **Panel B `P2-2` (`BF16BitPack.lean` private theorem count = 29 vs 30) -> `DISPROVEN` (`NOT_A_BUG`):** Host `grep -c "^private theorem " BF16BitPack.lean` returns exact **`30`** (plus `4` `private def`s), matching `verify_lean_gate`'s `"private_helper_theorems": 30`.

### Non-Blocking `P2` Items (`15` R2 Panel Items; plus `2` Carried-Over R1 Items)
1. **`P2-1` (Panel A `P1-1` downgraded — `stage1_feistel_had163_verify.py:1649-1670, 1921-1996`):** Plain `--check` (without `--run-lean`) trusts on-disk `axioms.log`, and `FORBIDDEN_LEAN_PROOF_TOKENS` omits `Classical.choice`, `Lean.ofReduceBool`, `Lean.trustCompiler`. Live `--check --run-lean` + `leanchecker --fresh` passed on host (`AXIOMS_LOG_EXACT_MATCH=1`); in a follow-up cleanup, add those tokens and bind `--check` to `--run-lean` or raw `lake env lean` stdout SHA-256.
2. **`P2-2` (Panel A `P1-2` downgraded — `STAGE1_VERDICT.json:64`):** `KG-3.criteria` states `">= +0.5 dB SQNR"` without specifying `"out-of-sample output SQNR (X_test)"` (already explicit in `STAGE1_REPORT.md:16,58` and `_y_db` keys at `STAGE1_VERDICT.json:310-363`). Add `"out-of-sample output"` to `KG-3.criteria`.
3. **`P2-3` (Panel A `P1-3` downgraded — `stage1_feistel_had163_verify.py:1507-1511`, `STAGE1_REPORT.md:98`):** Headline JSON runs at `N_cal = K = 64` without an embedded `N_cal >= 8K` sweep. Host `5`-seed probe (`N_cal ∈ {64, 256, 512}`) verified `N_cal = 64` is conservative for heavy-tail & `EKA-1`, while isotropic `gaussian_null` still trails `D0` at `N_cal = 512` (`-1.09 dB`), reinforcing the `Arm D0` isotropic fallback rule.
4. **`P2-4` (Panel A `P2-1` + Panel B `P2-1` — `stage1_results.json:43` vs `STAGE1_VERDICT.json:10`):** `runtime_noncanonical.peak_vmhwm_mib` records `37.0` from one run while `STAGE1_VERDICT.json:10` & `STAGE1_REPORT.md:5,15` record `37.12` (host 3x run: `37.26–37.29 MiB`, all `<< 300 MiB`). Derive reported `VmHWM` from `results` or label registered vs rerun values.
5. **`P2-5` (Panel A `P2-2` — `stage1_feistel_had163_verify.py:2178, 2189, 2195, 2416`):** `render_stage1_report` hardcodes `"+-2.85 sigma"` (mid-value of exact `[-2.888sigma, +2.784sigma]`), `"19 integer levels"`, `"18 / 26 / 33 bytes/row"`, and `"182 = 54 + 128"` instead of interpolating from `results`/`ora`.
6. **`P2-6` (Panel A `P2-3` — `stage1_feistel_had163_verify.py:2676-2677`):** R5 report-tamper test checks `tampered_report != expected_report` on `"19.59"` -> `"19.60"` rather than testing the parity predicate against `tampered_report` on a guaranteed byte.
7. **`P2-7` (Panel A `P2-4` — `stage1_feistel_had163_verify.py:2531-2547`, `STAGE1_VERDICT.json:2, 429-437`):** `verify_study_parity` does not explicitly assert `verdict["study_id"] == results["study_id"]` or cross-check duplicated prose literals in `STAGE1_VERDICT.json:429-437`.
8. **`P2-8` (Panel A `P2-5` — `stage1_feistel_had163_verify.py:1249-1254, 1326-1396`, `feistel_trellis_bench.c:401`):** `effective_bpw` (`2.6875/3.65625/4.625`) tracks the bit-contiguous tape rate while `effective_bpw_byte_padded` (`2.75/3.75/4.625` at `K=64`) is stored in JSON without an explicit check inside `verify_effective_bpw_parity` (comparative `B == D0 == D1_no_diag` parity holds under both).
9. **`P2-9` (Panel A `P2-6` — `feistel_trellis_bench.c:469-480, 506-516, 543-553`):** C LUT and Arm B share `st[]` extraction logic; add a known-vector fixed-tape test matching Python `unpack_uzu_trellis_row_states`.
10. **`P2-10` (Panel A `P2-7` — `feistel_trellis_bench.c:101-105`):** `load_u32_le` uses native-endian `memcpy` (exact on little-endian hosts; assemble bytes explicitly for big-endian portability).
11. **`P2-11` (Panel A `P2-8` — `stage1_feistel_had163_verify.py:1257-1258, 1462-1477`):** Ablation `D1_diag` runs in `float64` while charging `BF16` (`+1.0 bpw`) / `FP32` (`+2.0 bpw`) at `M=16`.
12. **`P2-12` (Panel A `P2-9` — `stage1_feistel_had163_verify.py:2309-2311`, `STAGE1_REPORT.md:64, 66`):** Ablation bullet highlights `2-bit` (`+1.11 dB`) and `3-bit` (`+0.59 dB`) `D1_no_diag > D1_diag` gains without citing the `4-bit` `-0.44 dB` row shown in Table 3.2 (`28.88` vs `29.32 dB`).
13. **`P2-13` (Panel A `P2-10` — `stage1_feistel_had163_verify.py:904-920, 1010-1018`):** Add a standalone unit test checking `H`-loss reduction / agreement against a dense OBQ reference in `solve_upper_block_gain`.
14. **`P2-14` (Panel A `P2-11` — `stage1_feistel_had163_verify.py:785-802`):** `quantize_row_rtn_optimal` uses asymmetric signed range `[-2^(b-1), 2^(b-1)-1]` (giving RTN an extra negative level when `clip < amax`, conservative vs BRAID).
15. **`P2-15` (Panel A `P2-12` & folded notes — `stage1_feistel_had163_verify.py:1349, 1904-1914`, `lakefile.toml:1-9`):** `verify_lean_gate` verifies `lake-manifest.json` `packages == []` without scanning `lakefile.toml` for `require`, and `Fraction(str(float))` parity assumes dyadic `K`.
*(Carried-over intentional out-of-scope R1 items: `R1 P2-12` per-`p_nnz` RNG redraw in `sparse_moe_router` and `R1 P2-16` 4-bit `Arm C1` control.)*

---

## 5. Sign-Off Disposition

**`BLINDED_PASS` (`P0: 0 | P1: 0 | P2: 15`).** All `3/3` blocking `P1`s from R1 (`AUDIT_UZU_FEISTEL_BRAID_DEC05.md`) are verified **`CLOSED`** with zero regressions; Lean `4.36.0` (`47/47`, `leanchecker --fresh 2/2 RC=0`, `AXIOMS_LOG_EXACT_MATCH=1`), exact-$\mathbb{Q}$ Python (`3x -I` `b90e4018e6b1390acc2139402122bb457342662981f43ca22f746a7dd7e770bd`), C11 `ASan+UBSan` + `-O2 -pedantic-errors` (`0 B` stderr, `1.012x <= 1.15x`), `N_cal` sensitivity (`N_cal = 512` strengthens `D1_no_diag` gains), and `aletheia audit-check PASS` (`SNAP_GONE=1`) all clear **`SOP-14` promotion into `Moissanite-Labs/sili-vertical` (`EKA-1`) / `SiliQuant`**.
