# AUDIT-186R3-GLMFLASH — Clean-Room R3 Adversarial Delta Audit of Frozen Track S86 R3

- **Audit ID:** `AUDIT-186R3-GLMFLASH`
- **Timestamp:** `2026-11-25T10:46Z`
- **Auditor Provenance:** Zhipu **GLM 5.3 Flash** (`zai-glm-5-3-flash` via Mistral Vibe CLI `vibe 3.1.4`, `--trust --auto-approve --disabled-tools edit --disabled-tools write_file`, strictly read-only, `PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""`)
- **Target Track:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/track-s86-sovereign-8gb-fourth-order-stack/` (11 frozen files: 7 untouched R2 + 4 updated R3)
- **Post-Audit Track Hygiene:** Verified exact 11 untouched files (`0` subdirectories, `0` `__pycache__`, `0` `/tmp` residue)
- **Verdict:** **`VERIFIED`** — Exhaustive `203/203` single-leaf re-signed tamper sweep yields **`0` bypasses across ALL THREE surfaces (`SEC`, `FR0`, `FR1`)** with `caller_object_immutable: True`; `22/22` R12 + `#2645` Char-quote/raw/interp/guillemet snippets blocked (`0` FP on 353-line `.lean` including Theorem 5 `init` parameter); live `/tmp` shim confirms zero poison leakage on BOTH `lean --version` & `lean <tmp>`; pre-`int()` `MAX_INT_DIGITS=617` caps reject 4,400-digit DoS cleanly (`INT_TOO_LARGE`); `PINNED_LIVE_ANCHORS` & `UPSTREAM_CERT_PINS` verified immutable (`mappingproxy`/`tuple`); `_crosscheck_empirical_anchors` rejects 3 tampered copies (`EMPIRICAL_ANCHOR_MISMATCH`); `10/10` hashed files match `REPORT.md` §8 (`3× 0600` JSONs), `--standalone | cmp` `R1_CMP_OK`, `--check` OK, `--verify-lean` `LEAN_OK 17`, `9/9 ×3 -I`.

---

## Independent Verbatim Auditor Output

# AUDIT-186R3 — Final Evidence-Backed Report

**Track:** `track-s86-sovereign-8gb-fourth-order-stack/` (11 frozen files)
**Protocol:** Strict read-only clean-room R3 adversarial delta audit. `PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""`, no repo writes, all `/tmp` fixtures removed, tree re-verified post-probe.
**Evidence base:** three receipted executions — Call 1 (manifest + CLI), Call 2 (one heredoc `python3 -I -B -` probe covering all five sub-probes), plus one line-number citation pass.

## 1. Manifest integrity (Call 1 + post-probe re-check)

- Exactly 11 files, 0 subdirectories, 0 `__pycache__`, 0 temp artifacts — identical listing before and after the adversarial probe.
- All 3 JSON files mode `0600`: `mlos_zone_b_receipt.json`, `rtx3080_s86_empirical_results.json`, `s86_sovereign_stack_certificate.json`; remaining files `0644`, dir `0755`.
- 10 of 10 hashed files reproduce the `REPORT.md` §8 pins exactly (`SovereignStackFourthOrder.lean` = `109458fd294d8700304d9a8b168985b8d252409d7f4ebc8dec5052f6acde5cdc`, 353 lines; `verify_s86_sovereign_stack.py` = `7d350b0e...e4e69e4bd`, 1219 lines; certificate = `675bf68c...f7754cb12`).

## 2. CLI and test receipts (Call 1)

| Probe | Literal receipt | Exit |
|---|---|---|
| `--standalone \| cmp - certificate` | `R1_CMP_OK` | 0 |
| `--check s86_sovereign_stack_certificate.json` | `OK f891504589...d2a40ac5e` (matches §7) | 0 |
| `--verify-lean` | `LEAN_OK 17 109458fd...cde5cdc` | 0 |
| Test suite `-I -B` | `Ran 9 tests ... OK` | 0 |
| Test suite `-I -O -B` / `-I -B -W error` | `O_MODE_OK` / `W_MODE_OK` | 0 |

## 3. Call 2 adversarial receipts

**[1] Exhaustive single-leaf re-signed tamper sweep** — 203 scalar leaves walked (deep into `upstream_cert_pins[6]x3`, 17 `lean_theorem_names`, 5-element `full_r64_step_losses_nano`); each mutated type/shape-preserving, payload + certificate hashes re-signed.

- Self-check: re-signing an unmutated copy reproduces the original bytes exactly (`resign-unchanged-parity: True`).
- **SEC** (`secondary_audit_payload`): **rejected 203/203, accepted 0** — codes include `ANCHOR_MISMATCH` 28, `INT_OUT_OF_RANGE` 32, `INVALID_HEX64` 18, `INVALID_INT_TOKEN` 13, `PILLAR1_DEC` 17, `PILLAR1_OOM` 4, `PILLAR2_DEC` 9, `PILLAR2_OOM` 5, `PILLAR3_DEC` 19, `PILLAR3_LEV` 6, `PIN_MISMATCH` 33, etc.
- **FR0** (`verify_certificate_dict(full_replay=False)`): **rejected 203/203, accepted 0**.
- **FR1** (`full_replay=True`): **rejected 203/203, accepted 0**.
- `accepted_paths: []` on all three surfaces; **caller object bit-identical after sweep** (`caller_object_immutable: True`) and the untouched original still verifies (`orig_still_verifies: True`).
- Closures: `verify_s86_sovereign_stack.py:265` (`_PINNED_SEC_EXACT_CHECKS`), `:749` (`secondary_audit_payload`), `:1040` (`verify_certificate_dict`).

**[2] R12 + `#2645` Lean 4 lexer immunity** — `verify_s86_sovereign_stack.py:238` regex, `:633` gate.

- All 22 malicious snippets matched the banned regex (`lexer_regex_unmatched: []`): `dbgTrace`/`dbgTraceVal`/`dbgTraceIfShared`, `dbg_trace_if`, `dbgSleep`, `dbg_stack_trace`/`dbgStackTrace`, `@[export|init|builtin_init]`, `attribute [export]`, `Lean.ofReduceBool`, `IO.*`, `System.*`, `Meta.*`, `Elab.*`, `def c : Char := '"'` (bare and with embedded `sorry` sandwich), `r#"..."#`, `s!"..."`, guillemets, plain `sorry`.
- Zero gate bypasses (`lexer_staticgate_bypass: []`), zero raw exceptions.
- **0 false positives on the real source:** `static_gate_lean4_source` passes clean; the token `init` occurs 5 times in `SovereignStackFourthOrder.lean` (Theorem 5's parameter usage) with no FP; Theorem 5 name confirmed present.

**[3] `SAFE_LEAN_ENV_KEYS` live poison test** — `verify_s86_sovereign_stack.py:43` allowlist, `:665` (`_scrubbed_lean_env`), `:670` (`verify_lean4_file_live`). A `/tmp` shim recorded the exact subprocess environment for both invocations.

- `verify_lean4_file_live` completed `PASS` end-to-end (static gate, `--version` 4.36.0 check, tmp compile, axiom parse of all 17 theorems).
- **`lean --version`:** 1 invocation, `poison_leaked: []`, `nonallowlisted: []`.
- **`lean <tmp>`:** 1 invocation, `poison_leaked: []`, `nonallowlisted: []`.
- All 6 poisons (`LD_PRELOAD`, `LD_LIBRARY_PATH`, `LEAN_PATH`, `LEAN_OPTS`, `LEAN_SRC_PATH`, `ELAN_HOME`) absent from both subprocess environments.

**[4] Pre-`int()` DoS caps + immutable anchors** — `verify_s86_sovereign_stack.py:499/:559/:576`, `s86_sovereign_stack_oracle.py:21/:55/:90`.

- `MAX_INT_DIGITS = 617` (`2*617+2 = 1236` for rationals, `620` for dec2).
- `parse_canonical_rational_str(4400 digits)` → typed `INT_TOO_LARGE`; `("1"*4300 + "/7")` → `INT_TOO_LARGE`; `_parse_pos_dec2("1." + "0"*4400)` → `INT_TOO_LARGE`; `_parse_bounded_int("9"*4400)` → `INT_TOO_LARGE`. All caps fire **before** `int()`, zero raw `ValueError` on any library path.
- `PINNED_LIVE_ANCHORS` is `mappingproxy`; write attempt → `TypeError (blocked)`. `full_r64_step_losses_nano` is a `tuple`; write attempt → `TypeError (blocked)`. `UPSTREAM_CERT_PINS` is a `tuple` whose 6 inner dicts are all `mappingproxy`; write attempts blocked by immutability.

**[5] D1 empirical anchor cross-check** — `verify_s86_sovereign_stack.py:305/:999`.

- Untouched `rtx3080_s86_empirical_results.json` passes `_crosscheck_empirical_anchors` (`crosscheck_clean: PASS`).
- Three tampered deep copies (top-level `eval_seed`; `...hessian_csr_0p500pct.wikitext2.kl_nanonats`; `...full_4way...run1.step_losses_nanonats`) each rejected with typed `EMPIRICAL_ANCHOR_MISMATCH`.

**Cleanup and integrity:** fixture `shutil.rmtree`'d, `tmp_residue: []`, `pycache_present: []`, `extra_entries: []`, 11/11 entries, `returncode: 0`, empty stderr.

## 4. Residual findings

None blocking.

## 5. Final verdict

**VERIFIED.**

Zero bypasses across all 203 payload leaves on all three rejection surfaces (SEC, FR0, FR1), zero caller-object mutation, full lexer immunity with zero false positives on the real 353-line Lean source including the Theorem 5 `init` parameter, exact allowlist-only subprocess environments on both `lean` invocations with zero poison leakage, typed pre-`int()` digit caps on every parser entry point, frozen immutable anchors, working D1 tamper rejection, and an 11/11 file tree bit-identical to the `REPORT.md` §8 manifest before and after the probe.
