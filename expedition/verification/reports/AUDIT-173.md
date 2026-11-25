# AUDIT-173: Independent Clean-Room CPU-Only Verification of Track S73 (`track-s73-lowbit-and-sharednorm-quad-snake/`)

- **Auditor:** `@verifier-2` (Zone-B Clean-Room Independent Verification)
- **Target:** `track-s73-lowbit-and-sharednorm-quad-snake/` (`9` frozen files pinned to `#2316`)
- **Scope:** Zero-shared-code CPU-only audit (`CUDA_VISIBLE_DEVICES=""`, `0` GPU touch, `0` GitHub writes, `0` edits to target directory or `verification/AUDIT_LOG.md`)
- **Verdict:** **`VERIFIED`** (`0` blocking defects; `2` harmless `INFO` observations)

---

## 1. Executive Summary

Independent clean-room verification of **Track S73** (*PTX-Ready Shared-RMSNorm `quad_snake`, Load-Power $p$-Curve, and `3.0 bpw` Low-Bitrate Frontier* — CEER Cycle 6, `96` live RTX 3080 arms across `4` real-weight LLMs / `120` blocks / `840` matrices / `4,757,127,168` block weights) passes **100%** of cryptographic freeze, hardware provenance, independent pure-$\mathbb{Z}/\mathbb{Q}$ & `Decimal(ROUND_HALF_UP)` table recomputation, direct-API hardening, 4-mode `-I` parity, v2.1 4-surface `zone_b_fuzzer`, live `aletheia-fast-mutate`, and null-checked whole-file DFS AST `BoolOp` gates:

- **Freeze, Provenance & Hygiene Lock:** `9/9` file SHA-256s, line counts, byte sizes, and modes match `#2316` verbatim; pre-registration strictly precedes Zone-B execution by `+20 s` (`2026-11-24T22:16:22Z < 2026-11-24T22:16:42Z < 2026-11-25T00:14:59Z`); inner digests independently recomputed (`preregistration_sha256`, `receipt_sha256`, `certificate_sha256`); `exit_code=0`, `clean_hardware_run=true`, `anomalies=[]`, `0` desktop GPU processes, `AC0=1`, `PYC=0`, `ELF=0`, `CRLF=0`, `LEAKS=0`, `BARE_ASSERTS=0`; dual `aletheia audit-check --strict-ancestors --safety-scan` **`PASS ×2`**.
- **Zero-Shared-Code Mathematical & Table Audit:** Independently parsed `rtx3080_s73_empirical_results.json` (`parse_float=Fraction`) across all `96/96` arms (`0` syndrome errors, `0` out-of-ball groups, `0` non-block diffs) and recomputed **every** reported cell across all report tables (`1,262/1,262` cells exact, `0` mismatches), all `15/15` exact `[num, den]` certificate ratios, all `84/84` `FROZEN_S73_TOKENS`, and all `15/15` executive prose `%` and `×` claims with **zero prose arithmetic drift**.
- **Hardening, Fuzzing & Mutation Gates:** `22/22` direct-API adversarial probes clean (incl. `float`/`SubFloat`, nested container subclasses, non-ASCII ISO digits, `full_replay=1`/`SubInt(1)`, hardlink, FIFO, symlinked `$PWD`); `test_rtx3080_s73_r5.py` **`5/5 OK ×6`** (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONHASHSEED=42 -I -B`, `umask 077`, CI `chmod 644 *.json`); `--standalone --json` bit-identical across all 4 `-I` modes; `--write` under `umask 022` produces `0o600` bit-identical SHA; official v2.1 4-surface ZBF **`82/82 PASS`** (`bypasses=0, crashes=0`); live `aletheia-fast-mutate` **`79/79 KILLED (100.0%)`**; null-checked whole-file DFS AST `BoolOp` **`232/232 KILLED (100.0%)`**.

---

## 2. Freeze, Provenance & Hygiene Verification

| File | Mode | Lines | Bytes | SHA-256 (Verified Exact vs `#2316`) |
| --- | --- | ---: | ---: | --- |
| `s73_preregistration.json` | `0o600` | `1` | `5,459` | `d9c72972dbb9639e8f10e17af0b1f0904727da5c4362caa95b1392a6c51f9532` |
| `rtx3080_s73_lowbit_eval.py` | `0o644` | `1,026` | `42,485` | `ddec78ad0145867bca7c44ba40f4b861fbb3c97dfb33688897f814907d6929a9` |
| `rtx3080_s73_empirical_results.json` | `0o644` | `3,018` | `97,259` | `d7b2ddf000cdb2e23046f69aa9b0446932484f75fd2ec3e706f73456a6a8403c` |
| `mlos_zone_b_receipt.json` | `0o600` | `91` | `2,627` | `3d38e9fa5c43b56fff18c6a4743f6186bdfb9e3a1bf83e7297ed7631e6cca9bc` |
| `rtx3080_s73_oracle.py` | `0o644` | `701` | `34,712` | `edb939905bd19c498807e81631f624615796eaf8d619402bf367f0efb4fbd9a2` |
| `rtx3080_s73_audit.py` | `0o644` | `542` | `21,613` | `0c14a73d3c5feaf236ab81b57d58d2b392a3a689d1dd4f4f68516bafa0721161` |
| `rtx3080_s73_certificate.json` | `0o600` | `1` | `5,202` | `33dfb4153fe974e9ef13120190c14ada6dda63ffbee6caa46047d274f32d36cf` |
| `test_rtx3080_s73_r5.py` | `0o644` | `828` | `52,332` | `93bf6f625ea1322e9656d5f53a1f1037d95aa4d90a175450d939810258be3e9b` |
| `RTX3080_S73_LOWBIT_AND_SHAREDNORM_REPORT.md` | `0o644` | `219` | `28,886` | `1a9bcbf34c3b26f2ca0e666dc23cc086e9abc949b6a0e2dda403f7315f68102b` |

- **Independent Cryptographic Chain:**
  - `s73_preregistration.json` inner `preregistration_sha256` = `078207526e3a62e301865f79f0ef2024e0d1b5b2caf2feb9cc5e49734a46265b` (`EXACT`), matched verbatim inside `rtx3080_s73_empirical_results.json`.
  - `mlos_zone_b_receipt.json` inner `receipt_sha256` = `5784d88f7c00c0d341b17fd2a8f5cd89f7a38b87ef0a0c8c376c2455b42658c2` (`EXACT`), `0` input/output file digest mismatches, `determinism_zone=B`, `exit_code=0`, `clean_hardware_run=true`, `anomalies=[]`, `0` graphics/compute desktop GPU processes at start and end.
  - `rtx3080_s73_certificate.json` canonical `\n`-terminated inner `certificate_sha256` = `8dfd31ba6d560a0af558c41370ee76b09a1b32d6d0fcc3b40443ef0f1de70bf6` (`EXACT`).
  - Strict UTC timeline: `2026-11-24T22:16:22Z` (pre-reg) `< 2026-11-24T22:16:42Z` (run start, `+20 s`) `< 2026-11-25T00:14:59Z` (run end); `ac_online=true`, `measured_live_model_weights=true`, `oracle_class="sampled"`, `total_cpu_rapl_joules=173656.877`, `elapsed_seconds=7091.187`.
- **Hygiene & Dual `audit-check`:**
  - `PYC=0`, `ELF/weights=0`, `CRLF=0`, `LEAKS=0`, `BARE_ASSERTS=0`, word-boundary internal prose tags `= 0`.
  - Dual `aletheia audit-check --strict-ancestors --safety-scan --scripts rtx3080_s73_audit.py test_rtx3080_s73_r5.py` across `publish/aletheia-fix-lean-gates-v2` (R10 `ebcbbf9f`) and `publish/aletheia-fast-mutate` (`0ea4e576`): **`PASS ×2`** (`files=9, r4=2/2, failures=[]`).

---

## 3. Zero-Shared-Code Pure-$\mathbb{Z}/\mathbb{Q}$ & `Decimal(ROUND_HALF_UP)` Table Audit

Parsing `rtx3080_s73_empirical_results.json` directly with `parse_float=fractions.Fraction` (zero imports from `rtx3080_s73_oracle.py`):

| Audit Surface | Checked Scope | Result |
| --- | --- | --- |
| Live Arm Integrity (`rtx3080_s73_empirical_results.json`) | `4` models (`120` blocks, `840` matrices, `4,757,127,168` weights, `96` arms) | **`96/96` clean** (`syn=0, oob=0, nb=0`, exact `int` types) |
| Report §1 Headline Table (`L11..L14`) | `4` models × `11` numeric KL/`%` values (`44` values) | **`44/44` exact** (`0` mismatches) |
| Report §2 `Qwen2.5-3B` Load-Power $p$-Curve Table | `9` rows × `10` columns (`90` cells, incl. `p = 0.375` PyKL `0.018248`, `-20.58%`) | **`90/90` exact** (`0` mismatches) |
| Report §3 Cross-Bitrate `KL(3.0)/KL(4.5)` Blowup Table | `4` models × `5` arms (`20` cells, incl. `3B` `7.89x -> 7.29x -> 7.07x`) | **`20/20` exact** (`0` mismatches) |
| Report §4.1–§4.4 Full 96-Arm Tables + BF16 Headers | `96` arms × `10` columns (`960` cells) + `4` BF16 Wiki/Py PPL & count headers | **`960/960` + `4/4` exact** (`0` mismatches) |
| Report §5 Cross-Model Ball-0 Starvation & CV Table | `28` rows (`4` models × `7` $p$-values) × `5` metrics (`140` cells) | **`140/140` exact** (`0` mismatches) |
| Report §6 Artifact Manifest Table | `8` non-report files (`mode`, `lines`, `bytes`, `SHA-256`) | **`8/8` exact** (`0` mismatches) |
| Certificate Exact Rational `[num, den]` Ratios | `15` exact ratios in `pillar_2_sampled_live_ceer_cycle6` | **`15/15` exact** (`0` mismatches) |
| Oracle `FROZEN_S73_TOKENS` vs Raw JSON | `84` decimal strings (`wt_kl`, `py_kl`, `tel`) across all `4` models | **`84/84` exact** (`0` mismatches) |
| Executive Prose Headline Ratios & `%` Claims | `15` prose claims (incl. `2.70x`, `16.58x`, `2.97x`, `-11.42%`, `-14.38%`, `-20.58%`) | **`15/15` exact** (`0` drift) |

---

## 4. Direct-API Hardening, 4-Mode `-I` Parity, ZBF, Mutation & `BoolOp`

- **Direct-API Adversarial Probes (`22/22` clean, `0` bypasses):**
  - `canonical_json_bytes`: rejects `float`, `SubFloat`, and nested `SubDict`/`SubList` containing `SubFloat` (`TypeError`).
  - `_exact_compact_json_bytes` & `_to_q`: reject `float`, `SubFloat`, `bool`, and `SubInt` (`TypeError`).
  - `_parse_iso_utc_seconds`: rejects Arabic-Indic (`٢٠٢٦`), fullwidth (`２０２６`), and `SubStr` inputs (`ValueError`), closing `S69-NOTE-01/02`.
  - `verify_certificate_file` & `verify_certificate_payload`: reject `full_replay=1` and `SubInt(1)` (`INVALID_FLAG_TYPE`); reject `str`, NUL-byte, and UTF-16 surrogate paths (`INVALID_PATH`).
  - Live filesystem defenses: rejects hardlink (`HARDLINK_FORBIDDEN`), FIFO (`NON_REGULAR_FILE`), and symlinked `$PWD` via CLI `--check` (`rc=2`, `SYMLINK_FORBIDDEN`).
- **4-Mode `-I` Parity, `umask 077`, CI `chmod 644 *.json` & Atomic `--write`:**
  - `test_rtx3080_s73_r5.py`: **`5/5 OK ×6`** across `-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONHASHSEED=42 -I -B`, `umask 077`, and simulated CI checkout (`chmod 644 *.json`).
  - `rtx3080_s73_audit.py --check` & `--verify-receipts .`: `rc=0` across all 4 `-I` modes and CI `chmod 644 *.json`.
  - `rtx3080_s73_audit.py --standalone --json`: bit-identical across all 4 `-I` modes (SHA-256 `33dfb4153fe9...`).
  - `rtx3080_s73_audit.py --write` under `umask 022`: creates `0o600` file bit-identical to frozen `rtx3080_s73_certificate.json`.
- **Official v2.1 4-Surface `zone_b_fuzzer` (`publish/aletheia-v21-upgrades`):**
  - **`82/82 PASS`** (`CLI 25/25`, `FR1 19/19`, `FR0 19/19`, `SEC 19/19`; `bypasses=0, crashes=0`).
- **Official Live `aletheia-fast-mutate` (`--guards require_ok --workers 4 --timeout 180 --max-mutants 0 --json`):**
  - `rtx3080_s73_oracle.py`: **`7/7 KILLED (100.0%)`** (`survived=0, timeouts=0, null=passed, dt=2.69s`).
  - `rtx3080_s73_audit.py`: **`72/72 KILLED (100.0%)`** (`survived=0, timeouts=0, null=passed, dt=192.13s`).
  - **Combined:** **`79/79 KILLED (100.0%)`**.
- **Null-Mutant-Checked Whole-File DFS AST `BoolOp` (`OP_SWAP + SUBCOND_DEL`):**
  - `rtx3080_s73_oracle.py`: **`187/187 KILLED (100.0%)`** (`null_ok=True, survivors=[], dt=44.87s`).
  - `rtx3080_s73_audit.py`: **`45/45 KILLED (100.0%)`** (`null_ok=True, survivors=[], dt=12.05s`).
  - **Combined:** **`232/232 KILLED (100.0%)`**.

---

## 5. Non-Blocking `INFO` Observations (`0` Blocking Defects)

1. **`S73-INFO-01` (Docstring Truncation):** `rtx3080_s73_oracle.py:15` module docstring states `"2.69x relative margin amplification on 3B"`, whereas the exact rational `5983126211265 / 2219888299304 = 2.6952375...` rounds via `Decimal(ROUND_HALF_UP)` to **`2.70x`** (correctly stated across `RTX3080_S73_LOWBIT_AND_SHAREDNORM_REPORT.md` and `rtx3080_s73_certificate.json`). Non-blocking; no math or report discrepancy.
2. **`S73-INFO-02` (Calendar Month-Day Upper Bound):** `rtx3080_s73_oracle.py:283` `_parse_iso_utc_seconds` enforces `1 <= dy <= 31` rather than per-month calendar caps (so synthetic `"2026-02-31T22:16:22Z"` returns an integer epoch rather than raising `ValueError`). Non-blocking because ASCII-digit validation is strict and all audited timestamps are pinned inside SHA-256-verified receipts (`2026-11-24T22:16:22Z < 2026-11-24T22:16:42Z < 2026-11-25T00:14:59Z`).

---

## 6. Final Verdict

**`VERIFIED`** — **Track S73** (`track-s73-lowbit-and-sharednorm-quad-snake/`, `9/9` frozen files pinned to `#2316`) passes every cryptographic, mathematical, empirical table/prose, direct-API hardening, 4-mode `-I` parity, 4-surface ZBF (`82/82`), live mutation (`79/79`), and whole-file DFS AST `BoolOp` (`232/232`) verification gate with zero blocking defects and is cleared for publication staging.
