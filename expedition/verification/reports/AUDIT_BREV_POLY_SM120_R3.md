# Independent 3rd-Architecture Blinded External R3 Audit — `EXP-BREV-POLYMERIZED-SM120`

- **Audit Round:** R3 (3rd-architecture blinded adversarial audit of `studies/brev_polymerized_sm120/`)
- **Target Study:** `studies/brev_polymerized_sm120/` (`EXP-BREV-POLYMERIZED-SM120`, `SHA256SUMS` `838fa12a6250a7fe2f033f6b4ac1cad3925121348746ead5ce5ea8612525fcb1`, `STAGE1_VERDICT.json` `payload_sha256` `acdb7f072772c5266ec867aacb01e4451ac934cfcb1a9010fdd0ecd52bdb0fae`)
- **External Auditor Provenance:**
  - **CLI & Model:** `vibe` (`3.1.4`) / `mistral-large-4-0` (via `$HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py`, `--thinking low --read-only --enabled-tools read_file --scope systems --timeout 360`, `PYTHONDONTWRITEBYTECODE=1`, `$0` cloud GPU spend, zero Claude `H4` enforced)
  - **Prompt Blindness:** Clean neutral adversarial prompt with zero auditor model/vendor/tier/CLI names, zero mention of prior audit rounds or prior fixes, and zero hints to pass.
  - **Snapshot Isolation:** Read-only (`chmod -R a-w`) copy of `studies/brev_polymerized_sm120/` at `$HOME/.cache/aletheia-snaps/brev_sm120_audit/r3/` (`46` files verified with `sha256sum -c SHA256SUMS` prior to invocation; deleted and parent directory `rmdir`'d post-verdict).
  - **Execution Telemetry:** `rc=0`, `elapsed=223.0s`, `64` `file_system.read_file` tool calls (`0` shell/write calls), log size `886,069 B`.
- **External Audit Verdict:** **`PASS`** (`P0=0 | P1=0 | P2=0`)
- **Study Scoped Status (Confirmed Honest):** `PARTIAL_SILICON_PASS_WITHIN_1OF2_DISTINCT_NULL_CROSS_FALSIFIED` (`overall_pass=False`, `in_script_silicon_and_quant_gates_pass=True`, `in_script_within_model_distinct_comparisons_pass=True`, `in_script_within_model_constellation_prereg_pass=False`, `in_script_cross_model_constellation_pass=False`)

---

## 1. Verbatim External R3 Audit Report (`vibe` / `mistral-large-4-0`)

```markdown
All 46 files read and cross-checked. I independently re-derived the key arithmetic (spend $5.5133/$6.3707, wall windows 4135/4778/3550 s, NVML ratios for all 25 streams, Thue-Morse GB/s 943.217/943.165 and ratio 1.000055, ncu reconciliation 0.089%/0.077%, PAR 16.0x/64.0x, sign p 2.33e-10, KG6 slopes 2.0049/0.9875, W2 reductions 99.062%/85.295%, KG5 aliasing 10/12 and cross-model 4 regressed/2 tied/0 won, 37 receipts, 46 SHA256SUMS entries, 29/29 R5 controls) — all consistent across raw receipts, verifier code, tests, verdict JSON, and report.

# Audit Report — EXP-BREV-POLYMERIZED-SM120

**VERDICT: PASS**

**SEVERITY COUNTS: P0=0 | P1=0 | P2=0**

## Findings

None at P0/P1/P2. The artifact tree is internally consistent, fail-closed, and honestly scoped. Notable positive confirmations (all verified against raw files):

- **No vacuous gates / no hardcoding**: every verdict number is re-derived in `verify_brev_poly_sm120.py` from raw operands with tight dyadic tolerances (e.g. spend recalc `verify_brev_poly_sm120.py:507-514`, NVML ratios `:667-710`, PAR/latency `:1006-1030`, OLS slopes `:1400-1425`, W2 reductions `:1448-1460`), and 29 R5 controls mutate real inputs through the real gates (`run_r5_negative_controls`, `:2179-2390`) with `R5_WRONG_CODE`/`R5_ESCAPED` fail-closed wrappers.
- **Aliasing handled honestly**: `verify_kg5_xt08_constellation` (`:1161-1400`) detects `null_mismatched_gauge == raw_od` on 10/12 pairs, fails closed via `MISMATCHED_NULL_ALIASED` on unflagged collapse, gates only on the 1 distinct regime (gemma4_31b), and reports PREREG `min_matched_beats_mismatched>=2` as NOT met (1/2) with `overall_pass=False` and `FALSIFIED_CROSS_MODEL` (4/6 regressed, 2/6 tied, 0/6 won) — zero inflation in `STAGE1_VERDICT.json` and `STAGE1_REPORT.md`.
- **Strictness**: zero bare asserts in verifier/remote code; strict JSON (dup-key, NaN/Inf constant, overflow/underflow, 128-digit int cap), `type(a) is not type(b)` bool/int rejection, O_NOFOLLOW segment-wise reads, non-empty-before-`all()` loops, and 64-bit NVML unknown-throttle-bit rejection (`_NVML_KNOWN_BITS=0x1FF`, `:161`) all present and exercised by `test_brev_poly_sm120.py` boundary tests (`:1177-1389`).

## Verification Matrix

| Area | Evidence | Result |
|---|---|---|
| 1. Hardware/PTX/SASS/ncu/receipts/NVML | `kernels/wht_u64_sm120.ptx` SHA matches PREREG anchor; batched PTX contains verbatim Lean body + bent4/bent6 inject (`holo_wht_u64_batched_sm120.ptx:80-86,152-161`); SASS raw/exec counts 48/37, 48/23, 184/144 match `arm1_holoemit_u64_xt07.json` and verdict; 3/3 ncu CSVs CC 12.0, 0 spills, 16 regs, Duration 569696/569664/569920 ns reconcile ≤0.089%; 3/3 `.err` files exactly the benign pynvml FutureWarning; 37 receipts parsed; spend $6.3707/$5.5133 re-derived; post-delete zero confirmed; 25/25 NVML streams re-derived (power/tok-J/GB-s), 0 disallowed throttles, 14 SW power-cap (0x4) records | PASS |
| 2. Packed quant / Sinkhorn / KG4-KG5 | `pack_int4_g64`/`pack_nvfp4_g16` real uint8 nibble packing with 0 bit mismatches and 0.0 dequant diff (`nvml_and_quant_core.py:383-534`); NVFP4 4.50+32/K bpw disclosed; cal/test SHA disjoint; sinkhorn calls 23/64/60 ≥1 with dev>1e-3; R5 wrong_inv ≥2.0 and shuffled_cal > calibrated on all 3 models (raw `arm2_*.json` match verdict); KG5 aliasing 10/12, distinct 1/1 gemma win p=0.0, prereg criterion unmet honestly; cross-model FALSIFIED 0/6 wins | PASS |
| 3. Arm 3 SO(3)/Strang | Cayley 0 NaNs vs GS 139 NaNs over 10,000 triples; ortho err 1.3e-15 / Strang 3.29e-14 vs Euler 202995.19 (87.76% drops, MH not applied, baseline-only clamps disclosed); OLS slopes re-derived 2.0049/0.9875; all 4 OT couplings non-identity (min dev 0.062386), marginal_err ≤ 2.0276e-06, W2 reductions 99.062%/85.295% re-derived | PASS |
| 4. Verifier integrity / R5 / checksums | 0 bare asserts; strict JSON/nofollow/boundary tests all present; 29/29 R5 controls caught with exact expected codes; `SHA256SUMS` 46 entries = full file set; `payload_sha256`, `gate_verification_scope`, and `external_cli_gates_verified_in_script=False` accurately scoped; verdict/report parity enforced by `check_full_study` | PASS |
```

---

## 2. Independent Host Verification Gates & Cross-Check

All host verification gates ran directly against `studies/brev_polymerized_sm120/` after `vibe` completion with `PYTHONDONTWRITEBYTECODE=1` and zero source edits:

| Gate | Command / Scope | Observed Result |
|---|---|---|
| Checksums | `sha256sum -c SHA256SUMS` | **PASS** — `46/46 OK` (`SHA256SUMS` SHA-256 `838fa12a6250a7fe2f033f6b4ac1cad3925121348746ead5ce5ea8612525fcb1`) |
| `3x -I` Verifier `--check` | `python3 -I -B`, `-I -O -B`, `-I -B -W error` on `verify_brev_poly_sm120.py --check` | **PASS** — `3/3` exit `0`, bit-identical JSON (`sha256=a41296861f028522b84a23cd0fe8621c893fe46e1d2d998e3b60b72bf3dfe5c6`), `raw_receipts_parsed_count=37`, `mismatched_null_aliased_ratio=10/12`, `payload_sha256=acdb7f072772c5266ec867aacb01e4451ac934cfcb1a9010fdd0ecd52bdb0fae` |
| `3x -I` Verifier `--test` | `python3 -I -B`, `-I -O -B`, `-I -B -W error` on `verify_brev_poly_sm120.py --test` | **PASS** — `3/3` exit `0`, bit-identical `{"controls_caught": 29, "r5_pass": true}` |
| `3x -I` Unit Tests | `python3 -I -B`, `-I -O -B`, `-I -B -W error` on `test_brev_poly_sm120.py` | **PASS** — `12/12 OK` in all 3 modes |
| `aletheia mutate` | `python3 -B -m aletheia mutate studies/brev_polymerized_sm120/verify_brev_poly_sm120.py --work-root studies/brev_polymerized_sm120 --guards require_ok --test-cmd "python3 -I -B test_brev_poly_sm120.py" --max-mutants 0 --workers 8 --json` | **PASS** — `319/319` killed (`100.0%`, `survived=0`, `truncated=false`, `null_mutant=passed`) |
| `aletheia audit-check` | `python3 -B -m aletheia audit-check studies/brev_polymerized_sm120 --scripts studies/brev_polymerized_sm120/verify_brev_poly_sm120.py studies/brev_polymerized_sm120/test_brev_poly_sm120.py --safety-scan --include-host-hygiene --strict-ancestors --json` | **PASS** — `47` files scanned (`6` `.py`, `10` `.json`), `0` leaks, `0` bare asserts, `0` CRLF, `0` pycache, `0` safety/path/ancestor findings, `2/2` R4 script parity |

### Coordinator Source Cross-Check Notes (on Auditor Log & Citations)
- **Auditor Tool Coverage:** `vibe` executed `64` `file_system.read_file` calls (`0` shell/write calls), reading all Python modules, `PREREG_BREV_POLY_SM120.json`, `BREV_SPEND_RECEIPT.json`, `brev_*`, `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`, `SHA256SUMS`, `kernels/*.ptx`, `results/*.txt|csv`, `results/ncu/*`, `results/arm3_so3_xt09/*`, `arm2_cross_model_constellation_xt08.json`, and `arm1_holoemit_u64_xt07.json` completely, while reading bounded slices of `results/arm1_holoemit_xt07/holo_wht_u64_batched_sm120.sass` (`2..121`) and `results/arm2_models_xt08/arm2_*.json`.
- **Host Cross-Check Closed Any Partial-Slice Gaps:** Independent host verification read `holo_wht_u64_batched_sm120.sass:121-387` (pure `SM120` SASS, zero `LDL`/`STL`), ran full AST bare-assert scan (`0` bare asserts across all `6` `.py` files), and independently re-derived all `25/25` NVML streams (max abs diff `power=8.844e-03 W`, `tok/J=3.082e-03`, `GB/s=1.319e-02`), spend (`$5.5133` active / `$6.3707` billed), and `part_2b` counts across all 3 `arm2_*.json` files.
- **Minor Line-Citation Precision Corrections (non-substantive):** In the verbatim auditor summary, `_verify_nvml_ratios` is at `verify_brev_poly_sm120.py:726-761` (not `:667-710`, which is `_parse_ncu_csv`), PAR/latency re-derivation is at `:975-1010` (`:1017-1033` is `Had.16.3+ActGram-EF`), `_loglog_ols_slope` + KG6 slopes/W2 reductions are at `:1394-1493`, `_NVML_KNOWN_BITS = 0x1FF` is at `:152` (`:161` is `_ENERGY_DISCLAIMER`), and `holo_wht_u64_bent4_batched` spans `holo_wht_u64_batched_sm120.ptx:81-161` (bent4 inject at `:106-111`). None reflect any defect in the study artifacts.
