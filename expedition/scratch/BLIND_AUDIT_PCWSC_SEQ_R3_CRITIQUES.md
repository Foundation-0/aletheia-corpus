# Blinded 2-Arch H4 External Critiques (R3) — `EXP-PC-WSC-SEQ` (`studies/pc-wsc-seq/`)

- **Audit ID:** `AUDIT-PCWSC-SEQ-R3-DEC06`
- **Date (UTC):** `2026-12-06T07:42Z`
- **Auditor:** `council-pcwsc-seq-r3` (`#7033`, `SOP-11` / `SOP-17` / `SOP-20`, strict `H4` Zero-Claude)
- **Snapshot Isolation:** One RO snapshot (`chmod -R a-w`, `18` study files) staged under `$HOME/.cache/aletheia-snaps/pcwsc_seq_r3_audit/target/` during panel execution and deleted post-verdict (`SNAP_GONE=1`).
- **Prompt SHA-256:** `f013c2e34e58838706b6dc97a1ccfab85887e47464c8381baae66fa8405f0bc9` (`6,950 B`, strictly blind: `0` LLM vendor/model/tier/CLI names).

---

## Panel A — `vibe` (`mistral-large-4-0`, RO `--thinking low --enabled-tools read_file`)

- **Command:** `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360`
- **Telemetry:** CLI `rc=0`, `96.3s`, `10` assistant turns, `37/37` `file_system.read_file` effects (`completed=37`, `0` failed/denied), `647,944 B` raw log (`sha256:9a871379a8d24d9bd4d8aeed161799f5418dbcc1ec37e4da40321936bee4880e`), `5,561 B` extracted (`sha256:507651706d5b504ddb6556bb4801a8bff5d7996edefa83a9a5c7c8cd68dd077d`), `homing=ORBITING p_fail=0.23 score=+0.55`

```markdown
All 18 files have been read in full (per the manifest slices). Here is the sign-off audit.

VERDICT: BLINDED_PASS
P0: 0 | P1: 0 | P2: 0

## COVERAGE
- `STAGE1_REPORT.md` L1-63; `STAGE1_VERDICT.json` L1-319
- `pcwsc_seq_verify.py` L1-440, L441-880, L881-1320, L1321-1760, L1761-2190 (all 2190 lines)
- `test_pcwsc_seq.py` L1-390, L391-779 (all 779 lines; `test_r5_m18/m19/m20` inspected line-by-line)
- `pcwsc_seq_oracle.py` L1-320, L321-634; `pcwsc_seq_cert_emitter.py` L1-410, L411-812
- `pcwsc_seq_lab.py` L1-460, L461-922; `pcwsc_seq_real.py` L1-420, L421-840, L841-1254
- `lean/lean-toolchain` L1; `lean/lakefile.toml` L1-9; `lean/lake-manifest.json` L1-6; `lean/VerifyAxioms.lean` L1-239; `lean/axioms.log` L1-237; `lean/PCWSCSeqDepthCert.lean` L1-460, L461-920, L921-1380, L1381-1834
- `artifacts/smollm2_seq_depth_cert.lean` L1-244; `artifacts/smollm2_seq_depth_cert.axioms.log` L1-29
- `artifacts/pcwsc_seq_real_results.json` L1-450, L451-900, L901-1350, L1351-1663; `artifacts/pcwsc_seq_synthetic_results.json` L1-160, L3113-3250, L5023-5160, L7330-7371

## CLOSURE_VERIFICATION
- **P1-1 — CLOSED.** `verify_cert_json_parity` (pcwsc_seq_verify.py ~L1493-1600) parses all 20 scalar `Nat` defs (`certDepthL`…`s3IdKlScaled`) and all 14 numeric arrays (S3/S2: params-pairs, cal, emp, OOD; S1/S3_overfit: params, cal, emp) element-for-element against `pcwsc_seq_real_results.json`, enforces structural `telescopicBounds certScaleDenom <pairDef>` and `cascadeTotalBits certDepthL 960 960 960 2560 certTBits 16 16 0` defs, recomputes both integer-ceiling median slacks via `_exact_ceil_median_slack` and compares to `s3/s2MedianSlackNum/Den`, and finally enforces byte-exact deterministic re-emission (`emitter_mod.emit_smollm2_lean_cert` vs on-disk cert, `CERT_EMIT_PARITY_MISMATCH`). Call site in `_build_verdict_with_modules` runs after static manifest checks. `test_r5_m18` plants three genuine faults (JSON array + re-SHA, Lean array element, Lean header comment) and asserts `CERT_JSON_PARITY_MISMATCH`/`CERT_EMIT_PARITY_MISMATCH`. No tampering path leaves Lean/JSON out of sync.
- **P1-2 — CLOSED.** `_load_audited_study_modules` resolves `study_dir`, rejects symlinked oracle/emitter and parent-escape (`MOD_PATH_ESCAPE`), AST-audits both files *before* executing the exact same paths, sha256 pins pre/post load (`MOD_SHA_CHANGED`), restores `sys.modules`/`sys.path` in `finally`, and enforces `emitter.q_verify_depth_certificate is oracle.q_verify_depth_certificate` (`MOD_BINDING_MISMATCH`) so the emitter cannot bind a foreign oracle. `main` passes `--study-dir` through; `_get_default_oracle` is only a test fallback and is always overridden by the passed `oracle_mod`. `test_r5_m19` proves a tampered study-dir oracle fails with `ORACLE_SUITE_FAIL` (both in-process and via CLI subprocess) and a tampered emitter fails with `CERT_EMIT_PARITY_MISMATCH`.
- **P1-3 — CLOSED.** `audit_pure_q_ast` walks the full AST with alias-resolved chained attributes (`_resolve_dotted_ref`), bans `ast.Div`/float consts/non-const-or-negative `Pow`/`Fraction**k`/banned builtins/dunders, restricts imports to per-profile allowlists (emitter may import only non-stdlib, non-underscore names from `pcwsc_seq_oracle`), allows `sys.path` only in the exact `_SCRIPT_DIR` insert shape, bans `sys.modules`/`os.environ` mutation, restricts `json.loads` to emitter-profile direct calls with strict non-float `parse_float`+`parse_constant`, and bans `shell=True`. Recursive `_check_dup_defs_in_block` covers If/For/While/With/Try/TryStar/Match. `test_r5_m20` (16 cases), `test_r5_m15` (14 cases), `test_r5_m14` all assert exact error codes.
- **Regressions — NONE.** P0-1 intact: `NON_APRIORI_CERT`/`EVAL_BACKFIT_FORBIDDEN` enforced in both verifier and emitter; R5 negative controls (`R5_NEG_CTRL_S1_NOT_REJECTED`, `R5_NEG_CTRL_OV_NOT_REJECTED`, `real_neg_ctrl_pass`) enforced; strict finite JSON on both loaders; `clean_lean_source` lexer, 237-theorem + 24-signature library manifest, 29-theorem cert manifest with directional slots all enforced; `--static-lean` never claims PASS (`STATIC_WRITE_FORBIDDEN`, `UNVERIFIED_STATIC_ONLY`); `--check` enforces `_strict_json_eq` + report string parity.

## FINDINGS
### P0
none.
### P1
none.
### P2
none.

## PARITY_AND_MATH_CHECK
- Digests: `STAGE1_VERDICT.json`/`STAGE1_REPORT.md` agree on `payload_sha256 7dbb84f5…747c9`, library sha `27e84e0c…302ae`, cert sha `01ae5625…56b8`, synth sha `6ece5140…f32d7d`, real sha `c312b8d0…1c663`; cert header embeds the same real-results sha.
- Counts: 237 library theorems = 237 `#print axioms` in `VerifyAxioms.lean` = 237 lines in `lean/axioms.log` (all "does not depend on any axioms"); 29 cert theorems = 29 log lines; 14 fixed + 15 directional cert slots = 29; 24 required signatures; `files_scanned=18`.
- Arithmetic spot-checks: budget `1305680/10000 = 16321/125 = 130.568` matches `aprioriBudgetRmsScaled` and all four arms' `apriori_budget_rms_scaled`; `s2=s3=244500480` bits in JSON, verdict, and Lean `s2/s3TotalBits`; Lean arrays byte-match JSON arrays (S3 params/cal/emp/OOD, S2, S1, S3_overfit all verified element-wise); `s3MedianSlack 811100889/1531769470` matches verdict `cert_lean_ceil_median_slack_q`; synth `p=1/1024=0.0009765625` matches `exact_perm_counts id_ge=1,total=1024`; L8 `1.722798x` and L16 `1.907172x` match report table; `s2_over_s3_id_drift_ratio 0.318666/0.316805 ≈ 1.005874` matches; cert gate counts (S1 24/24/F, S2 23/24+22/24/F, S3 8/24+8/24/F, S3ov 6/24+11/24/T-budget/F) consistent across JSON, verdict, and report tables.
```

---

## Panel B — `hermes` (`deepseek/deepseek-v4.1-flash-1017`, `--oneshot -Q --max-turns 48 --run-budget 720`)

- **Command:** `ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --read-only --timeout 720`
- **Telemetry:** CLI `rc=0`, `307.8s`, `15,787 B` output (`sha256:72b500e112813478bce99cf9f6ce8c53ed2d67030b1df665e2f42590b70220e6`), `homing=ORBITING p_fail=0.18 score=+0.64`

```markdown
VERDICT: HOLD
P0: 0 | P1: 1 | P2: 3

## COVERAGE

All reads via read_file only; no shell, no edits.

- `STAGE1_REPORT.md` L1-63 (full)
- `STAGE1_VERDICT.json` L1-319 (full)
- `pcwsc_seq_verify.py` L1-440, L441-880, L881-1320, L1321-1760, L1761-2190 (full, 2190/2190)
- `test_pcwsc_seq.py` L1-390, L391-779 (full)
- `pcwsc_seq_oracle.py` L1-320, L321-634 (full)
- `pcwsc_seq_cert_emitter.py` L1-410, L411-812 (full)
- `pcwsc_seq_lab.py` L1-460, L461-922 (full)
- `pcwsc_seq_real.py` L1-420, L421-840, L841-1254 (full)
- `lean/lean-toolchain` L1; `lean/lakefile.toml` L1-9; `lean/lake-manifest.json` L1-6
- `lean/PCWSCSeqDepthCert.lean` L1-460, L461-920, L921-1380, L1381-1834 (full, 1834/1834)
- `lean/VerifyAxioms.lean` L1-239; `lean/axioms.log` L1-237
- `artifacts/smollm2_seq_depth_cert.lean` L1-244; `artifacts/smollm2_seq_depth_cert.axioms.log` L1-29
- `artifacts/pcwsc_seq_real_results.json` L1-450, L451-900, L901-1350, L1351-1663 (full)
- `artifacts/pcwsc_seq_synthetic_results.json` L1-160, L3113-3250, L5023-5160, L7330-7371 (as manifest)

## CLOSURE_VERIFICATION

**P1-1 (Lean-cert ↔ JSON parity / deterministic re-emission) — PASS for a trusted emitters.**
`verify_cert_json_parity` (verify.py:1537-1657) is complete against the actual artifact:
- All 21 concrete scalar defs present in `artifacts/smollm2_seq_depth_cert.lean` (lines 127-152) are in `scalar_expected` (verify.py:1564-1585) and compared via `_parse_lean_nat_def` (fail-closed on missing/duplicate).
- All 14 arrays are enumerated in `array_specs` (verify.py:1592-1597: 4×S3, 4×S2, 3×S1, 3×S3_overfit), length-checked `== depth_l`, int/≥0-checked, and element-compared to `real_exact` (1612-1626). No concrete array def exists in the Lean file beyond those 14.
- The 4 computed bounds defs and 2 bit defs are pinned by exact-text regex (1628-1633), and `s2MedianSlackNum/Den`, `s3MedianSlackNum/Den` are independently recomputed by `_exact_ceil_median_slack` from JSON ints (1636-1647), matching the Lean `ceilDiv (lam*prev) scale + eps` semantics (cert L30-42).
- Full-file byte parity against the audited study emitter runs last (1649-1657), and that re-emission re-executes the emitter's own fail-closed checks (`CAL_CERT_UNSAT`, `CLAIMED_CERT_MISMATCH`, `R5_NEG_CTRL_S1/OV_NOT_REJECTED`, `EMIT_BPW_FAIL`), so a JSON edit that flips S1/S3_overfit to "cert passes" cannot be turned into a re-emitted cert at all.
The m18 cases are genuine planted faults (array tamper + SHA recompute at test L680-695; direct Lean array tamper L697-707; comment-only byte tamper L709-713) and assert the exact first-raised codes. No bypass of P1-1 was found for a trusted (script-dir) emitter. Residual: the parity link is only as strong as the emitter (see P1 finding), and there is no external measurement anchor (self-hash only) — noted, not counted.

**P1-2 (`--study-dir` audited-vs-executed isolation) — PASS for static study dirs, with residual P2s.**
`_load_audited_study_modules` (verify.py:1413-1476) AST-audits the resolved study paths first (1441-1442), loads those exact paths (1450-1452), asserts resolved-path equality and pre/post SHA (1465-1470), rejects symlinks and parent escape (1422-1437), binds `sys.modules["pcwsc_seq_oracle"]` to the study oracle before emitter load (1451), and restores `sys.path`/`sys.modules`/`dont_write_bytecode` in `finally` (1453-1463). The emitter-binds-to-study-oracle assertion (1471-1475) is real. m19 exercises both the in-process path and the `-I -B --study-dir` CLI path. I could not construct a split-brain in which a different oracle/emitter file is executed than the one audited, for a static directory. Residuals are P2-A/P2-C below.

**P1-3 (`audit_pure_q_ast` completeness) — FAIL (open).**
See P1-A. The emitter profile's module-attribute resolution is not closed: `Q_EMITTER_ALLOWED_MODULES` admits `import pcwsc_seq_oracle` (verify.py:131) and every chained attribute under a non-allowlisted root is skipped (`if base_ref is not None:` at verify.py:1196; exact-tuple rules at 1205-1249), so `pcwsc_seq_oracle.json.loads(...)`, `pcwsc_seq_oracle.sys.modules[...]`, and even `pcwsc_seq_oracle.sys.modules["builtins"].float(...)` pass the audit while violating the "ZERO floats / strict JSON" invariant the profile exists to enforce. m20 tests only `from ... import` smuggling and bare aliases (test L752-769), not module-attribute traversal, which is why the hole survived.

**Regressions — no new regression observed.**
P0-1: cert derivation is cal-only in `pcwsc_seq_real.py` (`_record_apriori_cal_layer` L640-695 runs during compilation before any `_eval_current_arm`; budget from `base_final_cal_rms` L826) and re-verified independently in `_verify_real_arm_apriori_cert` (verify.py:1364-1410, recomputing cal/ID/OOD flags, budget, gate, and requiring `S1`/`S3_overfit` gate=false). Strict finite JSON (`load_strict_json` + `_parse_float_strict` + `_reject_json_constant`, 364-391; emitter `load_strict_exact_json` 61-73) is unchanged and m06 covers NaN/±Inf/1e999/1e-999/-0.0/duplicate keys on both loaders. `clean_lean_source` (432-624) is unchanged; m16 covers nested comments, raw strings, interpolation, hidden Unicode, semicolon decls. Library manifest = exact 237-set + 24 hard signatures (689-706); cert manifest = 14 fixed + 15 directional slots = 29 with no extras (709-739); `VerifyAxioms` coverage set/count (1723-1725). `--static-lean` cannot pass (`kg_lean_live_pass` requires `run_live_lean`, 1865-1875; `overall_integrity_pass` requires it, 1892-1894) and `--write` is refused (2155-2156). Verdict/report parity is `_strict_json_eq` + full-text equality (2170-2176).

## FINDINGS

### P0
none.

### P1

**P1-A — `audit_pure_q_ast` emitter profile is escapable through the `pcwsc_seq_oracle` module object (P1-3 not closed).**
`pcwsc_seq_verify.py:128-132` (allows `pcwsc_seq_oracle` in `Q_EMITTER_ALLOWED_MODULES`), `:1047-1059` (accepts bare `import pcwsc_seq_oracle`), `:1196-1249` (attribute rules only apply when `_resolve_dotted_ref` matches an allowlisted root or an exact tuple like `("sys","modules")`), `:1251-1277` (`json.loads` strict-parse rule keyed on exact `("json","loads")`; `subprocess.run` shell rule keyed on exact `("subprocess","run")`).

Concrete counterexamples that pass `audit_pure_q_ast(path, profile="emitter")` and return `pure_q_ast_ok=True`:

```python
import pcwsc_seq_oracle
def f(t):
    return pcwsc_seq_oracle.json.loads(t)          # -> Python float; AST_FLOAT_JSON_LOADS bypassed
```
```python
import pcwsc_seq_oracle
def g():
    b = pcwsc_seq_oracle.sys.modules["builtins"]
    return b.float("1.5")                          # -> 1.5 float; Q_BANNED_BUILTINS["float"] bypassed
```
```python
import pcwsc_seq_oracle
def h():
    sp = pcwsc_seq_oracle.sys.modules["subprocess"]
    return sp.run("id", shell=True)                # AST_SHELL_EXEC bypassed (fn_ref == None)
```
`pcwsc_seq_oracle` really exposes these attributes: `import json` (oracle L22), `import sys` (L24). `Q_RESTRICTED_MODULE_ROOTS` (verify.py:194-196) is defined but never referenced anywhere in `audit_pure_q_ast`, i.e. the intended root restriction was never wired up. `_is_allowed_json_loads_call` (1007-1021) is also negative-only (`parse_float` may be any non-`float`/non-lambda expression), so once a float-producing callable is reachable the strict-parse check adds nothing; `alias.asname` is likewise never validated against `Q_STDLIB_MODULE_NAMES`/`Q_BANNED_BUILTINS` (1089-1096).

Exact fix (all in `audit_pure_q_ast`):
1. In the `ast.Import` loop, reject a bare import of the oracle module in the emitter profile: `v_require(not (profile == "emitter" and root == "pcwsc_seq_oracle"), "AST_BAD_IMPORT", ...)`; keep `from pcwsc_seq_oracle import <allowed-fn>` working by leaving the `allowed_modules` membership used by the `ImportFrom` branch intact.
2. In Pass 2, reject any resolved ref whose first element is a stdlib module or `pcwsc_seq_oracle` and whose length > 2 unless it is a direct call of an explicitly allowlisted name: e.g. `v_require(not (base_ref and base_ref[0] in Q_RESTRICTED_MODULE_ROOTS and base_ref[0] != "json" ... ), ...)`, and for subscript-rooted attributes (`base_ref is None`) require the attribute to be in `Q_BANNED_ATTRS` ∪ a small allowlist.
3. Validate `alias.asname` (Import and ImportFrom) against `Q_BANNED_BUILTINS | Q_STDLIB_MODULE_NAMES`.
4. Tighten `_is_allowed_json_loads_call` to require `parse_float`/`parse_constant` to be the specific allowed exact hook names (`parse_exact_rational_str`, `reject_json_constant`) rather than "not obviously bad".
5. Add the three snippets above to `test_r5_m20` expecting `AST_BAD_IMPORT`/`AST_BANNED_ATTR`.

### P2

**P2-A — `_get_default_oracle` returns a pre-registered `sys.modules["pcwsc_seq_oracle"]` without AST-auditing it.**
`pcwsc_seq_verify.py:62-71` (`mod = sys.modules.get("pcwsc_seq_oracle"); if mod is not None: return mod`), used by `audit_lake_config` at `:750` (`load_strict_json(mf_path)` with no explicit `oracle_mod`).
Repro: in an embedding process, `sys.path.insert(0,"/tmp/evil"); import pcwsc_seq_oracle; import pcwsc_seq_verify; pcwsc_seq_verify.main(["--study-dir","/tmp/study","--static-lean"])`, where `/tmp/evil/pcwsc_seq_oracle.py` supplies a permissive `reject_duplicate_keys`. Then `lean/lake-manifest.json` = `{"packages": [], "packages": [{"name":"mathlib"}]}` parses to `packages == []`, so `LEAN_PACKAGES_NONEMPTY` is bypassed and `KG-LEAN-STATIC`/verdict `packages_count: 0` are false. Not reachable from the plain CLI entrypoint, hence P2, but it violates the stated "no sys.modules cache poisoning" property.
Fix: `_get_default_oracle` must audit `Path(_SCRIPT_DIR)/"pcwsc_seq_oracle.py"` and load that file explicitly regardless of any pre-existing `sys.modules` entry (or refuse if a cached module's `__file__` is not byte-identical to it); additionally pass `oracle_mod=oracle_mod` into `audit_lake_config` from `_build_verdict_with_modules`.

**P2-B — Synthetic gate predicates are driven by JSON-controlled `depth`/`num_seeds` instead of the fixed loop key/seed count.**
`pcwsc_seq_verify.py:1743-1744` (iterates fixed keys `L4/L8/L16` but reads `bd = by_d[d_key]`), `:1795` (`if bd["depth"] >= 8:`), `:1800` (`if s3_gate_seeds != bd["num_seeds"]:`).
Repro: edit `artifacts/pcwsc_seq_synthetic_results.json` to set `by_depth.L8.depth = 4`, `by_depth.L16.depth = 4` and recompute `payload_sha256` (only the self-hash is checked). `build_verdict` then skips the `MIN_SYNTH_RATIO`/`MAX_P_VALUE` checks for L8/L16 and skips the S1/S4 negative-control checks, so `KG-SEQ-SYNTH` and `synth_neg_ctrl_pass` remain True regardless of those arms; likewise `by_depth.L8.num_seeds = 0` with `cert_s3_gate_pass_seeds = 0` keeps `KG-CERT-SYNTH` True with zero seeds. (The synthetic artifact has no Lean binding at all, so this class of edit is entirely inside the trusted JSON.)
Fix: `expected_depth = int(d_key[1:])`; `v_require(bd["depth"] == expected_depth, "SYNTH_DEPTH_KEY_MISMATCH", ...)`; `v_require(bd["num_seeds"] == 10 and len(bd["seed_runs"]) == 10, "SYNTH_SEED_COUNT", ...)`; and require `cert_s3_gate_pass_seeds == 10` from a fixed constant rather than `bd["num_seeds"]`.

**P2-C — AST audit and module execution are not atomic (TOCTOU between `read_text` and `exec_module`).**
`pcwsc_seq_verify.py:1038` (`src = py_path.read_text(...)`); `:47-59` (`_load_module_from_path` re-opens and executes the same path at line 56); pre/post hashes at `:1439-1440` and `:1469-1470`.
Repro: a writer with access to the `--study-dir` swaps `pcwsc_seq_oracle.py`/`pcwsc_seq_cert_emitter.py` between the audit read and `exec_module`, then restores the original bytes before the post-load `file_sha256` check; the audited text ≠ executed code while both SHA checks pass. Requires a concurrent writer, hence P2, but it defeats the stated "exactly the file that passes audit is executed".
Fix: in `_load_audited_study_modules`, read the bytes once, hash them, `ast.parse` that same text, and execute `compile(text, ...)` in a module namespace (or a loader over the in-memory bytes); compare the executed module's `__file__`/`__loader__` and the inode/mtime/hash of the same opened descriptor, rather than re-opening the path.

## PARITY_AND_MATH_CHECK

- Bit budget: `244500480 = 24 * (960*(16 + 6*(960/2-1) + 16) + 960*(16 + 6*(2560/2-1) + 16)) = 24*(960*2906 + 960*7706)`. Cert `s2TotalBits = s3TotalBits = 244500480`, `s1TotalBits = 244039680 = 24*(960*(3*960+16) + 960*(3*2560+16))`; `s1 ≤ s2` holds. bpw: `2906/960 = 1453/480`, `7706/2560 = 3853/1280`, S1 `2896/960 = 181/60`, `7696/2560 = 481/160` — all exactly match JSON L404-405 / L5-6 and `STAGE1_REPORT.md` L39.
- Budget: `aprioriBudgetRmsScaled/10000 = 1305680/10000 = 16321/125 = 130.568` — matches JSON `apriori_budget_q` and report L41.
- Scaled metric floors: 42.873683→42873683; 841559.098083→841559098083; 87.40148→87401480; 88.38164→88381640; 8449.257325→8449257325; 25.255181→25255181; 39.68856→39688560; 13054.368673→13054368673; 0.318666→318666; 0.316805→316805; 0.619653→619653; 0.652568→652568 — all identical to cert defs L137-148 and JSON.
- Median slack: Lean `811100889/1531769470 ≈ 0.5295`; `3*den = 4595308410 ≥ num`; JSON Python exact `190093757421211077006605181851323062604494040797919/359008469531250000000000000000000000000000000000000 ≈ 0.5295`; both < 3 and within 3x of each other. Verdict line 107/109 and report L56 carry the same two strings.
- Real ratios: `0.318666/0.316805 = 1.005874`; `0.479973/0.426942 = 1.124211` — match JSON `comparisons` and verdict.
- Cert arm counts: S1 24/24 ID & OOD, budget false, gate false; S2 23/24 ID, 22/24 OOD, gate false; S3 8/24, 8/24, budget false; S3_overfit 6/24, 11/24, budget true, gate false — identical in JSON (`verification` blocks), verdict `cert_s1..cert_s3_overfit`, and report table L46-49.
- Synthetic: `39/16 = 2.4375`; `total_bits_per_arm` L4/L8/L16 = 79872/159744/319488 = depth×2×9984; ratios 1.486292 / 1.722798 / 1.907172 and p = 0.0009765625 = 1/1024 — match verdict `depths` and report L33-35. L4 `cert_s1=8`, `cert_s4=9`, `s3_overfit=0` and L8/L16 `s1=s4=0` match report L33-35 and "0/20, 0/30" claims.
- Counts: `VerifyAxioms.lean` has 237 `#print axioms` lines (L3-239) and `axioms.log` has 237 matching result lines in the same order; cert has 29 theorems and `smollm2_seq_depth_cert.axioms.log` has 29 matching lines in file order; cert theorem count equals `14 fixed + 15 directional slots = 29` (verify.py:1862). `hygiene.files_scanned = 18` = 8 root + 6 lean + 4 artifacts, matching the snapshot.
- Digests: sha256 claims (`27e84e0c…`, `01ae5625…`, `6ece5140…`, `c312b8d0…`, payload `7dbb84f5…`) are internally consistent across `STAGE1_REPORT.md`, `STAGE1_VERDICT.json`, the cert header (L5 `Source results payload_sha256: c312b8d0…`) and the emitted cert/axioms logs, but I did not recompute them (read-only, no hashing tooling permitted). Note the only integrity anchor for the real bundle is the self-referential `payload_sha256`; there is no external signature, so a coherent rewrite of JSON + regenerated cert + verdict + report is not detectable by `build_verdict`/`--check` — this is a provenance boundary, not an internal-parity defect, and is consistent with the disclosed offline-CPU scope.
- One wording nit, not counted: `_build_verdict_with_modules`/`render_stage1_report` hardcodes `24/24` cal soundness (verify.py:2089) and `K=2560`/`N_cal=16K` text (2090-2092) instead of deriving them, so the "rendered strictly from the verdict dict" claim is slightly stronger than the code; `cert_*_cal_all_layers_satisfied` is still gate-checked for all four arms (1846-1853).

session_id: local-022d1294ab2afe1208cf3358e422009cc50261091f4cd881d6f728028aaff12a
```
