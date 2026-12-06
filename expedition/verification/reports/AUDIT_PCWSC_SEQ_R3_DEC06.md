# Blinded 2-Arch H4 R3 Sign-Off Report — `EXP-PC-WSC-SEQ` (`studies/pc-wsc-seq/`)

- **Audit ID:** `AUDIT-PCWSC-SEQ-R3-DEC06`
- **Date (UTC):** `2026-12-06T07:53Z`
- **Auditor:** `council-pcwsc-seq-r3` (`#7033`, `SOP-11` / `SOP-17` / `SOP-20`, strict `H4` Zero-Claude, `$0.00` GPU/API spend, study target untouched read-only)
- **Audited Target:** `$HOME/Projects/expedition/studies/pc-wsc-seq/` (`18` files, `0 .lake/`, `PYCACHE=0`, `ELF=0`, `WEIGHTS=0`, `BARE_ASSERT=0`, `SYMLINK=0`)
  - Lean SHA-256s **unchanged since R2**: `lean/PCWSCSeqDepthCert.lean` (`27e84e0cf0b95e76b643fae4b3f7a11a88d9212f6c7530122a581170c65302ae`, `237/237 []`), `lean/VerifyAxioms.lean` (`dbb29fe6a76ecb3123385b225b1d377a27876f50fc80d24f0843778eb9ee8b78`), `artifacts/smollm2_seq_depth_cert.lean` (`01ae56256e5a05b7d2ebb3087c7a4be1a4f509da5ebc9577aac4cb11bc3956b8`, `29/29 []`).
  - R3 updated artifacts: `pcwsc_seq_verify.py` (`b4010fb00284023379cace05d10e95d08e2b147cd1a8e40e126ee10c3c86e2f7`), `test_pcwsc_seq.py` (`bf23c8662386a6b0d4e2591f7c48b26a94f54df9651a0bd1a1190d5db14b7d58`), `STAGE1_VERDICT.json` (`1a0e314f0dc03a9b13f5229639bf58449715c169d82909194d88dab6676a53f6`, `payload_sha256: 7dbb84f5adaa2960cb1ffb05e0d8c47207efab2cf1038b39f75bb37c221747c9`), `STAGE1_REPORT.md` (`6d33c25cb2225905852c3d8695ef7613bf6d61ab886adfae02188927a9f76b82`). *(Note: `scratch/PCWSC_SEQ_DEPTH_RECEIPT.md:68` has a 63-char typo `bf238662...` missing the 5th hex character `c` on `test_pcwsc_seq.py`; all other `17/18` file hashes in that receipt match byte-for-byte.)*
- **Overall Council Verdict:** **`HOLD` (`P0: 0 | P1: 1 | P2: 11`)**
  - **R2 `P1` Closures Verified (`2/3` Closed, `1/3` Partial -> Retained `P1-1`):**
    1. **`R2 P1-1` (`verify_cert_json_parity`) — CLOSED:** `pcwsc_seq_verify.py:1537-1657` parses all `14` concrete Lean arrays (`s3/s2` `LayerParams`, `CalRmsScaled`, `EmpiricalRmsScaled`, `EmpiricalOodRmsScaled`; `s1/s3Overfit` `LayerParams`, `CalRmsScaled`, `EmpiricalRmsScaled`), `20` scalar `Nat` defs (`certDepthL`..`s3IdKlScaled`), `4` `ComputedBounds` defs, `2` `ComputedBits` defs, and `4` `MedianSlackNum/Den` defs (independently recomputed via `_exact_ceil_median_slack`), rejects duplicate defs/malformed tokens (`[CERT_JSON_PARITY_MISMATCH]`), and enforces full deterministic byte parity against `emitter_mod.emit_smollm2_lean_cert` (`[CERT_EMIT_PARITY_MISMATCH]`). Verified by `test_r5_m18` (`test_pcwsc_seq.py:669-713`) and independent host run. *(End-to-end re-emission trust still depends on closing `R3 P1-1` in `audit_pure_q_ast` for `profile="emitter"`.)*
    2. **`R2 P1-2` (`_load_audited_study_modules`, `--study-dir`) — CLOSED:** Removed top-level static `from pcwsc_seq_oracle import ...`. `_load_audited_study_modules` (`pcwsc_seq_verify.py:1413-1476`) rejects parent escapes (`MOD_PATH_ESCAPE`) and symlinks (`MOD_SYMLINK_FORBIDDEN`), runs `audit_pure_q_ast` on `study_dir/pcwsc_seq_oracle.py` and `study_dir/pcwsc_seq_cert_emitter.py` BEFORE loading, loads both with `sys.dont_write_bytecode = True`, restores `sys.modules`/`sys.path` in `finally`, verifies resolved `__file__` parity (`MOD_PARITY_MISMATCH`), pre/post SHA parity (`MOD_SHA_CHANGED`), and `emitter_mod.q_verify_depth_certificate is oracle_mod.q_verify_depth_certificate` (`MOD_BINDING_MISMATCH`), and executes ONLY those study modules inside `_build_verdict_with_modules`. Verified by `test_r5_m19` (`test_pcwsc_seq.py:715-748`) and live host `--study-dir <RO_SNAP> --check` (`RC=0`, `0 B` stderr, `8098c8ecf469...`).
    3. **`R2 P1-3` (`audit_pure_q_ast`) — PARTIAL -> RETAINED `R3 P1-1`:** All `16` R2 cases in `test_r5_m20` (`test_pcwsc_seq.py:750-775`) are blocked. However, Panel B (`hermes`) caught and host probes live-reproduced a remaining **`profile="emitter"` module-traversal AST escape** (`import pcwsc_seq_oracle; pcwsc_seq_oracle.json.loads("1.5")`, `pcwsc_seq_oracle.sys.modules["builtins"].float("1.5")`, and `pcwsc_seq_oracle.sys.modules["subprocess"].run("id", shell=True)` all return `pure_q_ast_ok = True` and construct live `float(1.5)`), plus co-located `emitter` bypasses (`subprocess.run("id", **{"shell": True})`, `Path(".").stat().st_mtime`). *(Note: the shipped `pcwsc_seq_oracle.py` and `pcwsc_seq_cert_emitter.py` contain zero such bypasses or floats — this is a remaining AST-gate hardening defect, not a `P0` scientific/Lean flaw.)*

---

## 1. Host Independent Verification Matrix (`$0.00`, CPU-Only, Targets Untouched)

| Gate | Scope & Method | Observed Result |
|---|---|---|
| **Lean `4.36.0` Core + Concrete Cert** | SHA-256 parity vs R2 + standalone `/tmp` `lake build`, live `lake env lean` `#print axioms` vs `.axioms.log`, and `leanchecker --fresh` | **Unchanged SHAs (`lib 27e84e0cf0b9`, `cert 01ae56256e5a`), `266/266` Pure-`Init` (`0` axioms, `0` warnings, `packages = []`):**<br>- `PCWSCSeqDepthCert` (`237` thms): `lake build RC=0`, `VerifyAxioms.lean` diff `0`, `leanchecker --fresh` `PCWSCSeqDepthCert RC=0`, `VerifyAxioms RC=0`<br>- `SmolLM2SeqDepthCert` (`29` thms): `lake build RC=0`, `#print axioms` diff vs `.axioms.log` `0`, `leanchecker --fresh RC=0`<br>- Independent `verify_cert_json_parity` (`14` arrays + `20` scalar `Nat` + `4` bounds + `2` bits + `4` slack defs + exact re-emit): `OK` |
| **`3x -I` Python Parity & RO `--study-dir`** | `-I -B`, `-I -O -B`, `-I -B -W error` in isolated `/tmp` copy (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1`) + RO snapshot `--study-dir --check` | **All `3` modes bit-exact, `0 B` stderr (`0` warnings):**<br>- `pcwsc_seq_oracle.py`: `3/3 RC=0`, SHA-256 `c22de25486ff4cf4cef122fcfcd1ac09382a92842d4ceea29940a7a87b1a2af9`<br>- `pcwsc_seq_cert_emitter.py` (`--real-json artifacts/pcwsc_seq_real_results.json --out-lean out.lean`): `3/3 RC=0`, stdout `080a1229a0a63dca13fc5545f8359b8ea00ad3db0c9309d248ced9e037601844`, emitted `.lean` == disk `01ae56256e5a05b7d2ebb3087c7a4be1a4f509da5ebc9577aac4cb11bc3956b8`<br>- `pcwsc_seq_verify.py --static-lean`: `3/3 RC=0`, SHA-256 `47d796a77a3a69cb360288fbace8eb5375bf13c6586c72ff69beae29ba4877d1`; `--static-lean --write` refused `RC=1` (`[STATIC_WRITE_FORBIDDEN]`)<br>- `pcwsc_seq_verify.py --check` (live Lean): `3/3 RC=0`, SHA-256 `8098c8ecf469d7c01fdc3ec10ebecec58d3d11dd2ee86ac09607a4ae28efbecf`<br>- `pcwsc_seq_verify.py --study-dir <RO_SNAP> --check`: `RC=0`, `0 B` stderr, `8098c8ecf469d7c01fdc3ec10ebecec58d3d11dd2ee86ac09607a4ae28efbecf`<br>- `test_pcwsc_seq.py`: `3/3 RC=0`, `0 B` stdout, `27/27 x 3 = 81/81` `OK` (`0` warnings) |
| **`aletheia audit-check` & Snapshot Hygiene** | `--lean-audit --allow-project-import PCWSCSeqDepthCert --safety-scan --include-host-hygiene --strict-ancestors` + RO snapshot deletion | **`PASS` on `studies/pc-wsc-seq/` (`18/18` files, `6` `.py`, `4` `.json`, `3` `.lean`, `0` findings/notices, `PYCACHE=0`, `0 .lake/`, `ELF=0`, `BARE_ASSERT=0`, `LEAK=0`, `SYMLINK=0`)**, `PASS` on critiques/report/log tail, **`SNAP_GONE=1`** |

---

## 2. Blinded 2-Arch Panel Provenance & Adjudication (`H4` Zero-Claude)

| Reviewer CLI | Model | Telemetry | Raw Verdict | Host Adjudication |
|---|---|---|---|---|
| **Panel A (`vibe`)** | `mistral-large-4-0` | `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360`, `96.3s`, `rc=0`, `10` assistant turns, `37/37` RO `file_system.read_file` effects (`completed=37`, `0` failed), `647,944 B` raw (`sha256:9a871379...`), `5,561 B` extracted (`sha256:50765170...`), `homing=ORBITING p_fail=0.23 score=+0.55` | **`BLINDED_PASS`** (`P0: 0 \| P1: 0 \| P2: 0`) | **Verified `P1-1` & `P1-2` closures and parity math; missed residual `profile="emitter"` AST traversal hole.** |
| **Panel B (`hermes`)** | `deepseek/deepseek-v4.1-flash-1017` | `ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --read-only --timeout 720`, `307.8s`, `rc=0`, `15,787 B` output (`sha256:72b500e1...`), `homing=ORBITING p_fail=0.18 score=+0.64` | **`HOLD`** (`P0: 0 \| P1: 1 \| P2: 3`) | **Confirmed `P1-1` (trusted emitter) & `P1-2` (static dirs); caught & host-reproduced `P1-3` emitter `import pcwsc_seq_oracle` module-traversal escape (`R3 P1-1`) plus 3 new `P2`s (`P2-9..11`).** |
| **Host Council** | CPU + Python `3.14.8` | Standalone Lean `266/266 []` + `3/3 leanchecker`, `3x -I` (`oracle`/`emitter`/`verify-static`/`verify-live`/`81/81` UT), RO `--study-dir --check`, live AST/P2 repros, `audit-check PASS`, `SNAP_GONE=1` | **`HOLD`** (`P0: 0 \| P1: 1 \| P2: 11`) | **`0 P0`, `R2 P1-1` & `P1-2` closed; 1 retained `P1` (`P1-3` emitter AST bypasses) + 11 `P2`s (8 carried from R2 + 3 new).** |

---

## 3. Detailed R3 Findings

### Blocking `P1` (`1`, `pcwsc_seq_verify.py` — Zero GPU Re-Run Needed)

1. **`P1-1` (`R2 P1-3` Residual) — `audit_pure_q_ast` `profile="emitter"` Remains Escapable via `import pcwsc_seq_oracle` Traversal, `subprocess.run(..., **kw)`, and `Path.stat()` (`pcwsc_seq_verify.py:131,194-196,1007-1021,1047-1059,1196-1277`):**
   - `Q_EMITTER_ALLOWED_MODULES` (`:131`) admits `"pcwsc_seq_oracle"`, and `ast.Import` (`:1047-1059`) allows `import pcwsc_seq_oracle` (or `import pcwsc_seq_oracle as o`). Because `pcwsc_seq_oracle.py` imports `json` (`:22`) and `sys` (`:24`), and `audit_pure_q_ast` checks only `base_key in allowed_attrs` (no `"pcwsc_seq_oracle"` entry) and exact ref tuples (`("json", "loads")`, `("sys", "modules")`, `("subprocess", "run")`), while `Q_RESTRICTED_MODULE_ROOTS` (`:194-196`) is defined and never referenced:
     - **Live Host Repro (`audit_pure_q_ast(..., profile="emitter")` -> `pure_q_ast_ok=True`):**
       - `import pcwsc_seq_oracle; pcwsc_seq_oracle.json.loads("1.5")` -> constructs live `float(1.5)` (`type == float`).
       - `import pcwsc_seq_oracle; pcwsc_seq_oracle.sys.modules["builtins"].float("1.5")` -> constructs live `float(1.5)` (`type == float`).
       - `import pcwsc_seq_oracle; pcwsc_seq_oracle.sys.modules["subprocess"].run("id", shell=True)` -> bypasses `AST_SHELL_EXEC`.
       - `import subprocess; subprocess.run("id", **{"shell": True})` -> bypasses `:1266` (`all(kw.arg != "shell" ...)` ignores `kw.arg is None`).
       - `from pathlib import Path; Path(".").stat().st_mtime` -> constructs live `float` (`Path` methods have no allowlist beyond `Q_BANNED_ATTRS`).
       - `_is_allowed_json_loads_call` (`:1007-1021`) checks negative exclusions only (`parse_float=pf` custom func passes) and `alias.asname` is not checked against `Q_STDLIB_MODULE_NAMES` (`from hashlib import sha256 as os` passes).
   - *(Context: Shipped `pcwsc_seq_oracle.py` and `pcwsc_seq_cert_emitter.py` contain zero such bypasses or floats.)*
   - *Fix:*
     1. Ban bare `import pcwsc_seq_oracle` in `ast.Import` (`profile == "emitter"`), permitting only explicit `from pcwsc_seq_oracle import <fn>` allowlisted/non-stdlib names.
     2. Wire `Q_RESTRICTED_MODULE_ROOTS`: reject any `_resolve_dotted_ref` starting with a stdlib/oracle root that is not explicitly permitted, and allowlist `Path` attributes (`read_bytes`, `read_text`, `write_text`, `is_file`, `home`) while banning `.stat` / `.lstat` / mutators on `Path`.
     3. Ban `kw.arg is None` (`**kwargs`) on `subprocess.run` and `json.loads`, require `parse_float=parse_exact_rational_str` and `parse_constant=reject_json_constant` by exact name in `_is_allowed_json_loads_call`, and reject `alias.asname in Q_STDLIB_MODULE_NAMES`.
     4. Add regression probes to `test_r5_m20` in `test_pcwsc_seq.py`.

### Non-Blocking `P2` (`11` Total: `8` Carried from R2 + `3` New R3 Findings)

- **Carried Unchanged from R2 (`P2-1`..`P2-8`, see `AUDIT_PCWSC_SEQ_R2_DEC06.md`):**
  1. **`P2-1`:** Synthetic OOD `0/10` (`L4/L8/L16`) & `L16` `cert_all_seeds_slack_within_3x = False` (`3.926x..4.271x`) omitted from `STAGE1_VERDICT.json` / `STAGE1_REPORT.md`.
  2. **`P2-2`:** `L=4` non-discriminative synthetic cert (`S1` `8/10`, `S4` `9/10`) excluded via `depth >= 8` and `S4` omitted in report.
  3. **`P2-3`:** Stale all-arms BPW docstrings in `pcwsc_seq_real.py:17` / `pcwsc_seq_lab.py:6` and hard-coded strings in `render_stage1_report` (`pcwsc_seq_verify.py:2089-2092,2099`).
  4. **`P2-4`:** `24/24` calibration triangle soundness holds by construction.
  5. **`P2-5`:** `median_slack_within_3x` ungated on soundness / `>= 1/3`.
  6. **`P2-6`:** Line-based `lakefile.toml` parser (`pcwsc_seq_verify.py:755-761`) & `set_option autoImplicit false` ban.
  7. **`P2-7`:** Underscore/bare-`ValueError` in `parse_exact_rational_str` (`pcwsc_seq_oracle.py:100-113`) & `-0` integer token sign coercion.
  8. **`P2-8`:** Carried R1 technical notes (`opt_alpha` FP32/FP64, `S2==S3` `rfl`, multi-knob `S3_overfit`, unnormalized `S4` `e_rand`, 6-dec `0.000977` rounding).
- **New R3 `P2`s (`pcwsc_seq_verify.py`, All Host-Verified):**
  9. **`P2-9` (Panel B `P2-A`):** `_get_default_oracle` (`pcwsc_seq_verify.py:62-71`) returns any pre-registered `sys.modules["pcwsc_seq_oracle"]` without AST-auditing it, and `audit_lake_config` (`:750`) calls `load_strict_json(mf_path)` without `oracle_mod`. Host-reproduced in an embedding process: pre-loading a permissive `reject_duplicate_keys` caused `audit_lake_config` to return `packages_count: 0` (`RC=0`) on `{"packages": [{"name": "mathlib"}], "packages": []}`. Fix: pass `oracle_mod` into `audit_lake_config` and always audit/load `_SCRIPT_DIR/pcwsc_seq_oracle.py` in `_get_default_oracle`.
  10. **`P2-10` (Panel B `P2-B`):** Synthetic gate logic (`pcwsc_seq_verify.py:1743-1804`) reads `bd["depth"] >= 8` and `bd["num_seeds"]` from the JSON instead of enforcing `bd["depth"] == int(d_key[1:])` and fixed seed count `10 == len(bd["seed_runs"])`. Host-reproduced: editing `L8`/`L16` to `depth=4, num_seeds=0` with degraded metrics and recomputed `payload_sha256` kept `KG-SEQ-SYNTH=True`, `KG-CERT-SYNTH=True`, and `KG-CERT-INTEGRITY=True`. Fix: enforce `bd["depth"] == int(d_key[1:])` and `bd["num_seeds"] == len(bd["seed_runs"]) == 10`.
  11. **`P2-11` (Panel B `P2-C`):** AST audit (`read_text` at `:1038`) and module execution (`spec.loader.exec_module` at `:56`) are separate filesystem reads (guarded only by pre/post file SHA checks at `:1439-1440, 1469-1470`) rather than executing the exact audited in-memory source string/code object atomically.

Verbatim external reviewer transcripts archived at `$HOME/Projects/expedition/scratch/BLIND_AUDIT_PCWSC_SEQ_R3_CRITIQUES.md`.
