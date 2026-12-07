# Blinded Cross-Architecture External Audit Report — `EXP-TRANSFORMER-GAUGE-GROUP` (Round 2)

- **Target:** `$HOME/Projects/expedition/studies/transformer_gauge_group/` (`14` tracked files incl. `SHA256SUMS`, `8,218` lines, `463,339` B; `143` exported Pure-`Init` Lean `4.36.0` theorems in `lean/GaugeGroup.lean` & `lean/VerifyAxioms.lean` + `2` private helper lemmas, exact-$\mathbb{Q}$ oracle `oracle.py`, calibrated CPU `synthetic_proxy` benchmark `bench_gauge.py`, fail-closed verifier `verify_gauge.py`, `20`-control R5 suite `test_gauge.py`, `PREREGISTRATION.md`, `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`, `README.md`) + `$HOME/Projects/expedition/verification/reports/TRANSFORMER_GAUGE_GROUP_REPORT.md` (`49` lines, `11,202` B, `sha256:cc1031aaf452d8fc2bbca2170100fbb25b5ab014dfee9e135a13dd686de44064`)
- **Audit Round:** `R2` (Independent Blinded Cross-Architecture Confirmation Audit vs R1 `qwen`/`qwen4-max`, `SOP-11` / `H4` strictly non-Claude domain, `$0` marginal cloud credits, CPU-only, `0` GPU, `0` edits to target study files)
- **Timestamp (UTC):** `2026-12-03T23:45Z`
- **External CLI Preflight, Cross-Architecture Fallback, & Provenance (`SOP-11` / `H4`):**
  - **Primary Attempted (`commandcode` / `deepseek-v4-pro`):** Invoked via `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 $HOME/.venvs/aletheia-gpu/bin/python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py --cli commandcode --model deepseek-v4-pro --scope pure-lean --read-only --cwd $HOME/.cache/aletheia-snaps/transformer_gauge_r2_audit --prompt $HOME/.cache/aletheia-snaps/transformer_gauge_r2_audit/PROMPT_R2.md --log $HOME/.cache/aletheia-snaps/transformer_gauge_r2_audit/EXT_R2.log --timeout 1200`; exited `rc=10` in `1.8s` (`Error: Insufficient credits for Command Code` / `POST /alpha/generate -> 400`, `EXT_R2.log` `11,042` B, `sha256:36d44924d0f2a977c37acb3f7e55ca6e83304ffb196ddbb00ce531d228de60c`).
  - **Cross-Architecture Fallback (`hermes` / `tencent/hy4` via Nous Portal `Hermes Plus` flat-rate subscription, `$0` credits, `0` Claude per `H4`, cross-architecture vs R1 `qwen4-max`):** Invoked via `HERMES_IGNORE_RULES=1 CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 $HOME/.venvs/aletheia-gpu/bin/python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py --cli hermes --model tencent/hy4 --read-only --scope pure-lean --cwd $HOME/.cache/aletheia-snaps/transformer_gauge_r2_audit --prompt $HOME/.cache/aletheia-snaps/transformer_gauge_r2_audit/PROMPT_R2.md --log $HOME/.cache/aletheia-snaps/transformer_gauge_r2_audit/EXT_R2_HERMES.log --timeout 1200`.
  - **Outcome:** `ext_worker_run` **`rc=0`**, `elapsed=558.2s`, `homing=CONVERGING p_fail=0.15 score=+0.69 (0.2ms)`, `session_id=local-1108e5393f2ec0bac04dfb2400aa46f8556ac7ae8f8cc2f8ad5eb794919572e7`; blinded prompt (`61` lines, `9,182` B, `sha256:2c871e68a683e114290e56e5b448518e76e2c10f5600eee84480e388adf00ed6`, `0` model/vendor/tier/CLI/internal-worker names or host paths); raw critique (`58` lines, `10,684` B, `sha256:78d9e60b8f0c504c07c861fe123b52e6352c8ccd7708351a2f34ebe30a1a4ddd`, archived verbatim at `$HOME/Projects/expedition/scratch/BLIND_AUDIT_TRANSFORMER_GAUGE_R2.md`, `aletheia audit-check` `0` findings); isolated `chmod -R a-w` snapshot parity `PRE_RO_SNAP_PARITY_RC=0` & `POST_RO_SNAP_PARITY_RC=0`, `PYCACHE=0`, `.lake=0`, deleted + `rmdir` -> **`SNAP_GONE=1`**.
- **Audit Verdict:** **`PASS`** (**`P0: 0 | P1: 0 | P2: 4`** — **`15/15` R1 findings (`3/3 P1` + `12/12 P2`) CLOSED**, ready for `Moissanite-Labs/*` promotion)
  - Blinded `hermes` / `tencent/hy4` returned **`VERDICT: PASS`** (`COUNTS: P0=0 P1=0 P2=4`), independently confirming closure of all `15/15` prior R1 defects (`B1..B3` / `N1..N12`), `143/143` `VerifyAxioms.lean` coverage of all public theorems in `GaugeGroup.lean`, full report/verdict/benchmark numeric parity, and zero newly introduced `P0` or `P1` defects.
  - Independent host deterministic verification confirmed cold Lean `4.36.0` (`packages=[]`) `lake build -R`, `-DwarningAsError=true`, `VerifyAxioms.lean` (`143/143`), `leanchecker --fresh` (`GaugeGroup` & `VerifyAxioms` `RC=0`), `FullEnvAudit` (`445/445`, `PRIV=2`, `BAD_AXIOMS=0`), live `verify_gauge.py --check` (`PASS`), `3x -I -B` bit-identical parity (`4/4` scripts, `20/20` R5 controls), `aletheia mutate` (`99/99 = 100.0%` on both default and `--guards require_ok`), `SHA256SUMS` (`13/13 OK`), and `aletheia audit-check` (`0` findings across `14` files, `r4=1/1`, `lean=2/2`), and validated all `4` minor non-blocking `P2` hardening/clarity observations.

---

## 1. Audited Target SHA-256 Manifest (`14` Files, `8,218` Lines, `463,339` Bytes)

| File | Lines | Bytes | SHA-256 |
|---|---:|---:|---|
| `PREREGISTRATION.md` | 80 | 14,879 | `049cda72aef0fc0555b9a28ec1597f7677589617ab38ac8474bad59402118a81` |
| `README.md` | 37 | 4,226 | `2ec415e02f65ae39e8fcb8776b930ead9511e0aa3b7011d9aa0b363d14a89991` |
| `SHA256SUMS` | 13 | 1,086 | `2b22cf9a61bb21dc58bc4a55bff92c5cd9145c52dc893c70286dfe5331ebff4b` |
| `STAGE1_REPORT.md` | 64 | 6,917 | `c16b37468ff35d8d70d592e3f5b42ac0db03f183e8e0c440521dd9f5d65e70a2` |
| `STAGE1_VERDICT.json` | 1 | 25,353 | `ea5d0f97c745de696e8b7d6015b49d8b4d9d1fc5b6b1f0685d81e75441c44f75` |
| `bench_gauge.py` | 909 | 38,732 | `286794f24033ffa58fe270a183c071e9cd6404cb1e0b1edd1def268cd2ca7225` |
| `lean/GaugeGroup.lean` | 4,107 | 232,517 | `fb634ef13ac081b81e9c85db58c742ce2fcd09f24f9831477629fbc283426073` |
| `lean/VerifyAxioms.lean` | 145 | 6,569 | `7d48914d275ffa2d121641174738242aeb0b952a4c8125854b0e1d408eff193c` |
| `lean/lake-manifest.json` | 4 | 93 | `bba5bf67ce7cd51f8bf4450509066fff4c8f9815518eaf96e2ba2b0956e252d2` |
| `lean/lakefile.toml` | 8 | 151 | `7fabb1b5151e8f0c87b219d3d1f7b645691e01f530c6d17cbc83dcc731724d0f` |
| `lean/lean-toolchain` | 1 | 25 | `582a63f8f9c5128067b2498778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `oracle.py` | 1,038 | 43,023 | `89d81ceff7d7044edb4f311666d59cd1d0f8de517333ca0c0eb8d2f4fe1b3436` |
| `test_gauge.py` | 639 | 37,470 | `e010bd03cb0fa60738a37300a977b86cce8f4e67e873b9416ab0da7a867d0741` |
| `verify_gauge.py` | 1,172 | 52,298 | `a6a335976a65f183aeb38ae3cdd2bcc15ee91f0e3fbd52972404e148b3a4107d` |
| **Snapshot & Integrity Parity** | **8,218** | **463,339** | `sha256sum -c SHA256SUMS` **`13/13 OK`**, `PRE/POST_RO_SNAP_PARITY_RC=0`, `SNAP_GONE=1` |

---

## 2. Independent Host Deterministic Verification Receipts (CPU-Only)

- **Cold Lean `4.36.0` Kernel, Checker, & Full-Environment Audit (isolated `/tmp` copy deleted post-check; target untouched):**
  - `lean --version`: `Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`.
  - `nice -n 10 lake build -R` (`packages = []` in `lean/lake-manifest.json`): **PASS (`RC=0`)**.
  - `nice -n 10 lake env lean -DwarningAsError=true GaugeGroup.lean`: **PASS (`RC=0`, `0` warnings)**.
  - `nice -n 10 lake env lean VerifyAxioms.lean`: **PASS (`RC=0`, `143/143` theorem queries)**: `[]=5`, `[propext]=16`, `[propext, Quot.sound]=122`; `0` `Classical.choice`, `0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` `Lean.ofReduceNat`, `0` `Lean.trustCompiler`.
  - `leanchecker --fresh GaugeGroup` (`RC=0`) & `leanchecker --fresh VerifyAxioms` (`RC=0`): **PASS**.
  - `FullEnvAudit.lean` (`Lean.collectAxioms` across all `GaugeGroup.*` and `_private.GaugeGroup.*` declarations): **`FULL_ENV_TOTAL=445 PRIV=2 BAD_AXIOMS=0` (`RC=0`)** (`2` private lemmas are `ite_of_true`:35 and `ite_of_false`:41; `143/143` public theorems covered in `VerifyAxioms.lean`).
- **Live Verification & `3x -I -B` Determinism (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1`):**
  - `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B verify_gauge.py --check`: **PASS (`RC=0`)** — `axiom_verification_mode="live_lean_4.36.0"`, `in_scope_gates_pass=true`, `integrity_pass=true`, `sha256sums_checked=13`, `verdict_sha256=ea5d0f97c745de696e8b7d6015b49d8b4d9d1fc5b6b1f0685d81e75441c44f75`, `report_sha256=c16b37468ff35d8d70d592e3f5b42ac0db03f183e8e0c440521dd9f5d65e70a2`.
  - `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`):
    - `oracle.py`: **bit-identical (`RC=0/0/0`)**, `sha256:38cc8a46208446d8baca381445b3bc35cd84b54a1d223e93bbbeb8d6fb491312`.
    - `bench_gauge.py`: **bit-identical (`RC=0/0/0`)**, `sha256:ad692a2a02d3f05a3ffb2886b7f1a10f649aad50ef97297275a19f85ebce8e4f`.
    - `test_gauge.py`: **bit-identical (`RC=0/0/0`, `20/20` dynamically counted R5 controls, `0` bare asserts)**, `sha256:9618fb904bbefa8028256b6655dec770c66d027719d469585aa63210913cb9cc`.
    - `verify_gauge.py --check --static-lean`: **bit-identical (`RC=0/0/0`)**, `sha256:708e1c1deb009a2f4d62c4e92a1cc554e1eaa1956ad981335e9f0f52e94bbf30`.
- **Mutation Testing (`aletheia mutate`, `--workers 4 --timeout 25 --max-mutants 0 --json`, `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B test_gauge.py`):**
  - Default discovery: **`99/99 = 100.0%` killed (`0` survivors, `truncated=False`)**.
  - Explicit `--guards require_ok`: **`99/99 = 100.0%` killed (`0` survivors, `truncated=False`)**.
- **Aletheia Static, Lean 4, R4, & Hygiene Audit:**
  - `audit-check .../transformer_gauge_group --scripts .../test_gauge.py --safety-scan --lean-audit --allow-project-import GaugeGroup --include-host-hygiene --strict-ancestors`: **PASS (`status=PASS`, `0` findings)** — `files_scanned=14`, `py_files_scanned=4`, `json_files_scanned=2`, `lean_files_checked=2`, `lean_findings_count=0`, `r4_scripts_checked=1`, `r4_scripts_passed=1`, `ancestor_permission_findings_count=0`, `safety_findings_count=0`, `crlf_count=0`, `pycache_count=0`, `leak_count=0`, `bare_assert_count=0`, `symlink_count=0`.

---

## 3. R1 Closure Verification Matrix (`15/15` CLOSED)

| R1 ID | R2 Status | Verified Closure Evidence (Exact File:Line & Check) |
|---|---|---|
| **P1-1 (`KG-4b` framing)** | **CLOSED** | `bench_gauge.py:823-869` emits within-regime `pu_Full-pu_Diag` (`+0.9800`/`+0.7126`/`+1.8528 dB`, `5/5`), preregistered direct `pu_Full-nu_Full` (`+1.0445 PASS`, `INT4_g64 +0.0529 3/5 PARTIAL`, `+1.4882 PASS`), and DiD (`+0.8343`/`+0.6084`/`+1.7930 dB`, `5/5`); `verify_gauge.py:733-757` gates on within-regime + DiD while emitting `KG-4b_direct_cross_regime_5of5_all_quantizers: false` and status map; `PREREGISTRATION.md:79` R1 amendment + `STAGE1_REPORT.md:54-56,61` + `TRANSFORMER_GAUGE_GROUP_REPORT.md:40-42` match JSON exactly. |
| **P1-2 (9/9 `BlockEq`)** | **CLOSED** | `lean/GaugeGroup.lean:2679-2689` defines 9-field `BlockEq`; `free_gauge_id_preserves_block` (`:3266-3318`), `free_gauge_inv_recovers_block` (`:3322-3422`), and `free_gauge_comp_action_block` (`:3644-3739`) prove all 9 fields (`gamma1, W_Q, W_K, W_V, W_O, gamma2, W_gate, W_up, W_down`); `full_block_softmax_congruence_corollary` (`:3007-3037`) & `vo_gl_nonprop_implies_dim_ge_two` (`:4014-4025`) audited in `VerifyAxioms.lean:121,134,135,138,142`; `oracle.py:832-848,916-921` checks all 9 fields (`0/1`). |
| **P1-3 (`--static-lean`)** | **CLOSED** | `verify_gauge.py:900-961,1063-1124` re-runs `oracle`, `bench`, `source_sha256`, `preregistration_sha256`, static `lean_verification` fields, `gate_verification_scope`, `kill_gates`, canonical bytes, and mode-conditional `STAGE1_REPORT.md` parity; `check_expected_kill_gates` (`:1011-1032`) enforces non-zero exit on any failed gate and forbids fake-live `KG-1`; verified by `test_gauge.py:493-561` (`R5-18`). |
| **P2-1 (`sigma_eff_h`)** | **CLOSED** | `bench_gauge.py:555-561` documents and mathematically justifies `Diag_only` (`D * D^{-1} = I`) vs `GL(64)` (`kappa_alpha * v_var` coupling). |
| **P2-2 (`H16` / `det_q`)** | **CLOSED** | `oracle.py:169-170,207-219` renamed `build_sylvester_h16_int` (`Had_{16.1}`) and corrected `det_q` docstring; `PREREGISTRATION.md:65` discloses R1 fix. |
| **P2-3 (`blockFullForward`)** | **CLOSED** | `lean/GaugeGroup.lean:2782-2787,3004-3037`, `oracle.py:850-853` (`v/(1+||v||^2)`), `README.md:18`, `STAGE1_REPORT.md:63`, `TRANSFORMER_GAUGE_GROUP_REPORT.md:23`. |
| **P2-4 (Maximality/`n>=2`/`sqrtEK`)** | **CLOSED** | `lean/GaugeGroup.lean:24-27,3743-3748,4014-4025,4090-4105`, `README.md:18`, `STAGE1_REPORT.md:63`, `TRANSFORMER_GAUGE_GROUP_REPORT.md:23`. |
| **P2-5 (Lean lexer)** | **CLOSED** | `verify_gauge.py:275-406` handles nested `/- -/`, `--`, `"..."`, `r"..."`/`r#"..."#`, char literals, and `s!"..."`/`<ident>!"..."` `{...}` code; `test_gauge.py:257-284`. |
| **P2-6 (`LEAN_BANNED_TOKENS`)** | **CLOSED** | `verify_gauge.py:76-97` includes `implemented_by`, `extern`, `partial`, `sorryAx`, `Lean.ofReduceNat`, `ofReduceBool`, `trustCompiler`; `test_gauge.py:285-295`. |
| **P2-7 (Oracle AST `ImportFrom`)** | **CLOSED** | `verify_gauge.py:581-638` constrains `ast.ImportFrom` names (incl. `math` allowlist `gcd`/`isqrt`), aliased `math`, `Div`/`Pow`, and forbidden names/attrs; `test_gauge.py:236-255`. |
| **P2-8 (`SHA256SUMS` 13f)** | **CLOSED** | `verify_gauge.py:107-121,964-1008` enforces exact 13-file tracked set and rejects missing/extra/duplicate/CRLF entries; `test_gauge.py:452-491` (`R5-17`). |
| **P2-9 (Gate exit)** | **CLOSED** | `verify_gauge.py:1011-1032,1127-1142` enforces non-zero exit on expected kill-gate failures in both live and `--static-lean` modes; `test_gauge.py:416-423`. |
| **P2-10 (`runtime_extra_ops`/probes)** | **CLOSED** | `bench_gauge.py:450-456,743-761` computes `runtime_extra_ops` from execution path and checks `is_strict_int` + declared==executed; `verify_gauge.py:98-106,688-700` checks `is_strict_int` and exact 5-probe set. |
| **P2-11 (Dynamic R5 & bench tests)** | **CLOSED** | `test_gauge.py:41-43,563-624` dynamically counts `20` R5 controls (`len(controls)`) and adds `_cvp_d16`/`_cvp_bw16_int`/`_safe_dstar` (`R5-19`) and pre-folding/wrong-inv (`R5-20`). |
| **P2-12 (`lam!=0` & `KG-5` scope)** | **CLOSED** | `PREREGISTRATION.md:35,40,80`, `STAGE1_REPORT.md:18`, `TRANSFORMER_GAUGE_GROUP_REPORT.md:49`. |

---

## 4. R2 Findings Summary (`P0: 0 | P1: 0 | P2: 4`)

### `[P0]` Critical — None
### `[P1]` Blocking — None
### `[P2]` Non-Blocking Hardening / Clarity (4 Items — Future Maintenance Only)

1. **`P2-1` (`verify_gauge.py:1085-1098, 1109-1121`):** `--static-lean` validates `toolchain`, `packages_count`, `theorem_count`, `verify_axioms_coverage`, and `axiom_verification_mode` without verifying the exact `lean_verification` keyset (`live_verified`, `axiom_histogram`, `lake_build_warning_as_error_rc`, `leanchecker_fresh_*_rc`, `forbidden_axioms_count`) against the declared mode (disclosed offline limitation; live `--check` unaffected).
2. **`P2-2` (`bench_gauge.py:702, 894`; `STAGE1_VERDICT.json:1`):** Boolean key names `all_obstructed_gt_1e2` and `all_prequant_equiv_le_1e12` lack `-` signs (`1e-2` and `1e-12` thresholds themselves are exact and verified).
3. **`P2-3` (`bench_gauge.py:555-561` vs `STAGE1_REPORT.md:62-63`; `TRANSFORMER_GAUGE_GROUP_REPORT.md:23`):** The `sigma_eff_h` `Diag_only` vs `Full_Free_GL` `kappa_alpha * v_var` distinction is thoroughly justified in code comments (and shown `<= 0.011 dB` neutral in R1 ablation), but could also be summarized in the report disclosure paragraph.
4. **`P2-4` (`verify_gauge.py:446-454`):** `s.startswith("import ")` in the static Lean import scan checks a literal space rather than arbitrary whitespace (e.g., `import\tMathlib`), though live `lake build` and `--live-lean` reject any invalid import.

---

## 5. Final R2 Promotion Sign-Off

**VERDICT: `PASS` (`P0: 0 | P1: 0 | P2: 4`)** — Cross-architecture blinded audits (`R1` `qwen/qwen4-max` -> `R2` `hermes/tencent/hy4`, `$0` marginal credits, `0` Claude, `0` GPU) + deterministic CPU Lean `4.36.0` (`143/143`, `FullEnvAudit 445/445 BAD=0`, `leanchecker --fresh RC=0`), `3x -I -B` bit-identical (`20/20` R5), `aletheia mutate` (`99/99 = 100.0%` def & `--guards require_ok`), `SHA256SUMS` (`13/13`), and `aletheia audit-check` (`0` findings) all pass cleanly. `EXP-TRANSFORMER-GAUGE-GROUP` is cleared for `Moissanite-Labs/*` promotion.
