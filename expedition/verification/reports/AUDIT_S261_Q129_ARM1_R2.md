# Blinded External Audit Report — Track S261 / EXP-Q129 Arm 1 (Round 2 Confirmation)

- **Target:** `track-s261-transverse-interpretability/arm1_smooth_dag_theory/` + `PREREG_Q129.md` + `PRIOR_ART_AND_GAP_AUDIT_Q129.md`
- **Audit Round:** `R2` (Independent Blinded Confirmation & Regression Audit, `SOP-11`)
- **Timestamp (UTC):** `2026-12-02T13:00:12Z`
- **Auditor Harness / Model:** `muse` / `muse-wonder-full-1.0` (invoked via `ext_worker_run.py --cli muse --model muse-wonder-full-1.0 --scope pure-lean --timeout 1200`, `rc=0`, `elapsed=357.7s`, `13` model calls [`0` failed, `0` cancelled, `children_included=false`], `30` read-only tool calls: `24 read_file + 5 search + 1 list`, `0` shell/write/workflow calls, read-only isolated snapshot `chmod -R a-w`, `PYTHONDONTWRITEBYTECODE=1`, 100% blinded prompt with `0` model/vendor/tier/CLI names)
- **Audit Verdict:** **`PASS`** (**`P0: 0 | P1: 0 | P2: 2`** — ALL `6/6` R1 findings (`P1-1`, `P2-1..P2-5`) **CLOSED**; `0` soundness/regression/PREREG defects; passes `PREREG_Q129.md` `0 P0 / 0 P1` R2 gate)
- **Note on Raw Reviewer Header & P2 Scope:** The blinded reviewer printed `VERDICT: CONDITIONAL` strictly due to the prompt's formatting instruction (`PASS — DEFECTS: NONE` only if `P2 == 0`) while verifying `0 P0`, `0 P1`, `6/6` R1 closures, and `0` regressions; the `2` remaining `P2` items are strictly defense-in-depth hardening nits (`notation`/`deriving`/`ofReduceBool` + `where`-aux enumeration; `mask_literals=True` column-width padding) whose triggers are verified absent from the current tree and cannot taint any checked theorem.

## 1. Audited Snapshot SHA-256 Manifest (14 Files)

| File | SHA-256 |
| :--- | :--- |
| `PREREG_Q129.md` | `6bde60c6e17cd03fa931ae68c4a3d83d4daf5486a6bfb2636e43e8b9e30b0d55` |
| `PRIOR_ART_AND_GAP_AUDIT_Q129.md` | `d808ca3bb43ca40b9ecb4627f09f6b9ba730d643e8213b815bca1d0c4ee8518c` |
| `arm1_smooth_dag_theory/STAGE1_REPORT.md` | `1bc67751180e487faf76642e1d7a1c5f6f543cf81d55e12751ba4a599f4dcb32` |
| `arm1_smooth_dag_theory/STAGE1_VERDICT.json` | `03e98ddbe9a81c8609546457580769e2cc62af253255d9ae99d5b2fd1ba4d181` |
| `arm1_smooth_dag_theory/arm1_verify.py` | `62a3ef9991e7819c288914cf8b9448227491d3731f0956cc282fd7fce5b4c9dd` |
| `arm1_smooth_dag_theory/lean/lean-toolchain` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `arm1_smooth_dag_theory/lean/lakefile.toml` | `05976f7706e6237e3b893897157d45125a42bbb371254208a184bb18329099b0` |
| `arm1_smooth_dag_theory/lean/lake-manifest.json` | `dbc9eeb06927a1d32ef1804b7869a2141449b1d22ca9325fd500251479d8de0b` |
| `arm1_smooth_dag_theory/lean/TransverseDAG.lean` | `131f22f250a9116bc545f1f099f74b00d636dada7d85b00fe5dc24b225bdbbb9` |
| `arm1_smooth_dag_theory/lean/VerifyAxioms.lean` | `917f5373314d5d3f94a17fb24fde183d8ce66ea7db4285006b9ef11190d8d39e` |
| `arm1_smooth_dag_theory/lean/TransverseDAG/FieldQ.lean` | `ec8e62f906a87e329a024420a9d88a4d033bbfb179020c89bbec61615e64a4bc` |
| `arm1_smooth_dag_theory/lean/TransverseDAG/DirectedDAGCumulant.lean` | `1cd647763ccab1be9417e27d7b42d6a12e5ac7f7a3999105744c5929e00ed916` |
| `arm1_smooth_dag_theory/lean/TransverseDAG/BilinearCurl.lean` | `19f8fc11167f7d9d49d9b0e4bba8dd534aa7184ffb318b84132b3c8aedd6cd08` |
| `arm1_smooth_dag_theory/lean/TransverseDAG/GaugeObstructions.lean` | `51f9b96bbf99127248221f7ed32c06c930f635824475e564db91b76763e9bdda` |

## 2. Independent Router Local Execution Receipts

- **Workspace Hygiene (`arm1_smooth_dag_theory/`):** `LAKE=0`, `PYC=0`, `ELF=0`, `CRLF=0`, `SYMLINKS=0`.
- **Isolated Live Lean 4.36.0 Build & `#print axioms` Replay (`/tmp/s261_arm1_r2_audit_run`):**
  - `lean --version`: `Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`
  - `lake build`: **PASS** (`RC=0`, `Build completed successfully (12 jobs).`)
  - `lake-manifest.json`: `packages=[]`
  - `lake env lean VerifyAxioms.lean`: **PASS** (`RC=0`, `0` stderr lines, `191` explicit declarations printed: `151` zero-axiom, `6` `[propext]`, `34` `[propext, Quot.sound]`; **`0` `Classical.choice`, `0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` `Lean.ofReduceNat`, `0` `Lean.trustCompiler`**). New declarations vs. R1 (`189 -> 191`): `TransverseDAG.finSum_kronDelta_mul` and `TransverseDAG.bilinearGate_directional_deriv_exact`.
- **`3x -I` R4 Parity (`arm1_verify.py --check`):**
  - `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`: **3/3 PASS** (`RC=0`), byte-for-byte identical output (`CMP_1_2=IDENTICAL`, `CMP_1_3=IDENTICAL`, `overall_stage1_pass=true`, `KG_1_1..KG_1_4=true`, `KG_1_5_in_script_hygiene=true`, `lean_decls=191`, `report_sha256=1bc67751180e487faf76642e1d7a1c5f6f543cf81d55e12751ba4a599f4dcb32`, `verdict_sha256=03e98ddbe9a81c8609546457580769e2cc62af253255d9ae99d5b2fd1ba4d181`).
- **Tamper & R5 Test Suite (`python3 -I -B arm1_verify.py --test`):**
  - **PASS** (`RC=0`: `adversarial_tamper_controls_passed=23`, `scientific_r5_controls_passed=6`, `status=PASS`).
- **Deterministic Static & Safety Verifier (`aletheia audit-check`):**
  - `arm1_smooth_dag_theory/` directory AND all `9` individual Python/JSON/Markdown/Lean files with `--safety-scan --include-host-hygiene --strict-ancestors --lean-audit --allow-project-import TransverseDAG`: **10/10 PASS** (`files_scanned=12`, `lean_files_checked=6`, `lean_findings_count=0`, `safety_findings_count=0`, `leak_count=0`, `bare_assert_count=0`, `pycache_count=0`, `crlf_count=0`, `ancestor_permission_findings_count=0`).
- **Router Source Cross-Check:**
  - Directly verified R1 closures in bounded source slices: `FORBIDDEN_LEAN_TOKENS` / `tokenize_lean_code` / `scan_lean_decls` / `_audit_lean_tokens_fail_closed` / `tomllib` `lakefile.toml` whitelist (`arm1_verify.py:110-161, 1111-1493`), state-machine `strip_lean_comments` (`arm1_verify.py:840-960`), ancestor `O_DIRECTORY|O_NOFOLLOW` + 5-field `fstat` + `O_EXCL` atomic write + `fsync(dir_fd)` (`arm1_verify.py:186-305`), `bilinearGate_directional_deriv_exact` (`BilinearCurl.lean:215-325`), `exact_q_twin` computed `Fraction` diffs (`arm1_verify.py:463-545, 2881-2885`), 5-crossing FD-in-`eps` (`arm1_verify.py:1920-1990`), `R5_1` FD `F2` (`arm1_verify.py:2459-2491`), `radial_norm_composition_blindness` demotion (`GaugeObstructions.lean:411-421`), and `WORK_PREC=96`/`PREREG_PREC_FLOOR=80` parity (`arm1_verify.py:57-58, 2950-2965`).
  - Directly verified both residual R2 `P2` nits: `notation`/`infix*`/`prefix`/`postfix`/`deriving`/`ofReduceBool`/`ofReduceNat`/`trustCompiler` are absent from `FORBIDDEN_LEAN_TOKENS` and `where`-aux definitions from `scan_lean_decls`, while confirming `0` occurrences in current `lean/` code (`deriving` appears only in comment `BilinearCurl.lean:222`, `ofReduce*`/`trustCompiler` only in comments `VerifyAxioms.lean:8-9`, `where` only on `structure`/`inductive`/record definitions, `0` string/char literals in `lean/`).

---

## 3. Blinded External Auditor Report (`muse / muse-wonder-full-1.0`, snapshot-root links made relative)

VERDICT: CONDITIONAL
P0: 0 | P1: 0 | P2: 2

## 1. R1 Defect Closure Verification Table

| ID | Status | Evidence |
|---|---|---|
| P1-1 | CLOSED | All R1-enumerated constructs blocked file-wide on masked tokens: `FORBIDDEN_LEAN_TOKENS` incl. `partial, noncomputable, private, protected, opaque, unsafe, extern, implemented_by, axiom, elab/elab_rules, syntax, macro/macro_rules, declare_syntax_cat, run_cmd/run_meta, addDecl, set_option, Grind.BVDecide/BVDecide, Classical, native_decide, attribute, instance, open, section, local, scoped, example, mutual, class` at `arm1_smooth_dag_theory/arm1_verify.py:118`; dotted/guillemet segment check `arm1_smooth_dag_theory/arm1_verify.py:1274` catches `_root_.Classical`, `Classical.propDecidable`, `«Classical.choice»`; `@[...]` banned `arm1_smooth_dag_theory/arm1_verify.py:1223`; `decide (config:=…)`/`decide +…` banned, plain `decide` allowed `arm1_smooth_dag_theory/arm1_verify.py:1282`; tab/indent/mid-file/chained `import` rejected token-wise `arm1_smooth_dag_theory/arm1_verify.py:1307`; any `#eval/#reduce/#check/#print` outside VerifyAxioms rejected `arm1_smooth_dag_theory/arm1_verify.py:1246`; depth-0 scanner extracts indented/semicolon/attribute-prefixed decls and static audit then rejects them `arm1_smooth_dag_theory/arm1_verify.py:1111`, `arm1_smooth_dag_theory/arm1_verify.py:1451`; `tomllib` exact key/lib whitelist `arm1_smooth_dag_theory/arm1_verify.py:1401`; scanner↔`VerifyAxioms.lean` set equality (191) `arm1_smooth_dag_theory/arm1_verify.py:1475` plus live-output set equality `arm1_smooth_dag_theory/arm1_verify.py:1619`; generated projections/recursors disclosed `arm1_smooth_dag_theory/STAGE1_REPORT.md:28`, `arm1_smooth_dag_theory/lean/VerifyAxioms.lean:4`. Residual exotic enumeration gap downgraded to new P2-1 below |
| P2-1 | CLOSED | State-machine lexer handles nested `/- -/` incl. `/-!`/`/--`, `--`, escaped `"…"`, `r"…"`/`r#"…"#` (hash-counted close, backslash non-escape), `ident!"…{…}…"` mode stack with comments/strings/chars correctly nested inside `{…}`, char literals incl. `'"'`, `'\''`, `'\x..'`, `'\u….'`, identifier primes preserved via predecessor test, `«…»`, EOF guards `block_depth==0 ∧ ¬in_str ∧ mode_stack==[code]` `arm1_smooth_dag_theory/arm1_verify.py:809`–`arm1_smooth_dag_theory/arm1_verify.py:1011`; exercised by T20–T22. Residual column-preservation flaw = new P2-2 |
| P2-2 | CLOSED | Ancestor walk from `/` with `O_DIRECTORY|O_NOFOLLOW|O_CLOEXEC`, per-segment `S_ISDIR`, all error paths close the live fd `arm1_smooth_dag_theory/arm1_verify.py:186`; pre/post 5-field `fstat` + length TOCTOU check, `O_NONBLOCK`+`S_ISREG` `arm1_smooth_dag_theory/arm1_verify.py:216`; atomic write `secrets.token_hex`+`O_EXCL|O_NOFOLLOW`, `fsync(fd)`, `os.replace(dir_fd)`, `fsync(dir_fd)`, temp unlink + fd cleanup on failure `arm1_smooth_dag_theory/arm1_verify.py:271`; search confirms 0 `Path.read_text/write_text/read_bytes/write_bytes` in the verifier |
| P2-3 | CLOSED | `finSum_kronDelta_mul` proved by genuine `Fin` induction `arm1_smooth_dag_theory/lean/TransverseDAG/BilinearCurl.lean:139`; `bilinearGate_directional_deriv_exact` universally quantified over any `OrderedCharZeroField`, zero extra hypotheses, derives `bilinearGateJac` from `bilinearGateMap` by exact Taylor algebra (linear coefficient isolated via Kronecker contraction, quadratic remainder explicit), order axioms unused hence compatible `arm1_smooth_dag_theory/lean/TransverseDAG/BilinearCurl.lean:222`–`arm1_smooth_dag_theory/lean/TransverseDAG/BilinearCurl.lean:321`; scope honestly narrowed: arbitrary finite `List` laws + arbitrary-depth/width `SPNeuralDAG` induction, `FiniteDAG` only concrete witnesses via `edgeDist`, explicitly not a general non-SP topology theorem `arm1_smooth_dag_theory/STAGE1_REPORT.md:32`, `arm1_smooth_dag_theory/lean/TransverseDAG/DirectedDAGCumulant.lean:277`; stipulated `tiedMlpHessian/mlpJac/mlpHess/gatedBlockJac/projTensorGrad` labelled stipulated in Lean docstrings and report, bridged by true-map FD in R5_3–R5_6/§4 `arm1_smooth_dag_theory/STAGE1_REPORT.md:33` |
| P2-4 | CLOSED | `exact_q_twin` emits `_frac_str` of computed `Fraction` maxima from `build_s259_exact_8_hyperplane_twin`, no hardcoded zeros `arm1_smooth_dag_theory/arm1_verify.py:463`, `arm1_smooth_dag_theory/arm1_verify.py:2881`; multi-crossing check does genuine 5-point Richardson FD in `eps` of two scalar probes at `eta∈{0.1,0.5,1,2,5}` against independent closed forms `phi_sp_transfer` and full smooth-pole formula, thresholds `1e-35` `arm1_smooth_dag_theory/arm1_verify.py:1920`; `R5_1` computes genuine FD-in-`eps` `f2_fd_norm` and `e_delta_f2_fd_norm` `arm1_smooth_dag_theory/arm1_verify.py:2459`; `radial_norm_composition_blindness` (1-line `rw`) demoted to `COROLLARY_NOTES`, 22 substantive core theorems `arm1_smooth_dag_theory/arm1_verify.py:80`, `arm1_smooth_dag_theory/lean/TransverseDAG/GaugeObstructions.lean:411`, verdict/report agree |
| P2-5 | CLOSED | `WORK_PREC=96`, `PREREG_PREC_FLOOR=80` `arm1_smooth_dag_theory/arm1_verify.py:57`; search confirms 0 `REPORT_PREC`; verdict `decimal_work_prec:96`/`prereg_decimal_prec_floor:80` and report `Decimal(96)` (floor `80`) consistent throughout. One renderer sentence hardcodes `Decimal(96)` instead of the variable `arm1_smooth_dag_theory/arm1_verify.py:2964` — currently consistent, fragility only, not counted |

## 2. New-Code & Regression Verification Matrix

| Area | Result |
|---|---|
| `bilinearGate_directional_deriv_exact` | PASS — non-vacuous exact algebra, no limits/hypotheses/axiom smuggling; downstream curl/collinearity/hyperplane/cross-diff theorems derive from the derived `bilinearGateJac` |
| Lexer / tokenizer / scanner | PASS for all R1 cases; file-wide token audit means even unenumerated code cannot contain banned tokens; live transitive `#print axioms` (only `propext`/`Quot.sound` permitted `arm1_smooth_dag_theory/arm1_verify.py:109`) backstops any enumerated theorem. Two residual P2s below |
| Ancestor walk + atomic write | PASS — no fd leak found on success/`VerificationError`/`OSError` paths; symlinked ancestor rejected on read and write (T23) |
| 5-crossing FD & R5_1 FD F2 | PASS — numerically independent FD route vs closed forms; R5_1 FD quantities genuinely computed (exactly zero for the single-linear-layer net, as required) |
| 23 tamper + 6 R5 controls | PASS — every control drives production code on copied trees/real verdicts (`static_audit_lean_tree`, `extract_public_lean_decls`, `parse_json_strict`, `build_stage1_verdict(static)`, `verify_verdict_and_report_parity`, lexer/audit, ancestor IO) and asserts the exact `VerificationError.code` via `_expect_error` `arm1_smooth_dag_theory/arm1_verify.py:3040`, `arm1_smooth_dag_theory/arm1_verify.py:3078`; no self-throwing/tautological tests; sub-cases exceed the 23-group count |
| JSON / Decimal / N0 parity | PASS — dup keys, `NaN/Inf`, overflow-to-`inf`, nonzero-mantissa underflow rejected `arm1_smooth_dag_theory/arm1_verify.py:317`; `strict_json_eq` separates `bool`/`int` and `-0.0`/`0.0` `arm1_smooth_dag_theory/arm1_verify.py:360`; canonical-byte + report parity enforced; anchor SHAs fail-closed; `N0` locked identically in prereg, prior-art audit, verdict, and report, with no novelty overclaim vs `2608.06631/2606.09899/2512.15987` etc. |

## 3. Remaining Defects

**P0:** None.

**P1:** None. No path was found by which an enumerated/core theorem can depend on `Classical.choice`, `sorryAx`, `ofReduceBool`, or Mathlib while `--check` still passes: kernel checking plus transitive live axiom auditing catches every used dependency, and static-only mode honestly reports `KG_1_1=KG_1_2=False`.

**P2:**

1. **Declaration-enumeration gap for exotic declaration channels** — `arm1_smooth_dag_theory/arm1_verify.py:110`, `arm1_smooth_dag_theory/arm1_verify.py:118`, `arm1_smooth_dag_theory/arm1_verify.py:1111`. `notation/infix/infixl/infixr/prefix/postfix`, `deriving`, `ofReduceBool/ofReduceNat/trustCompiler` are absent from `FORBIDDEN_LEAN_TOKENS`, and `where`-auxiliary definitions (`def f … where aux := …`, elaborated as `f.aux`) are not enumerated by `scan_lean_decls`. An *unused* auxiliary/derived declaration using a Classical-dependent tactic with no banned token (e.g. `by_cases`) would evade both coverage equalities and never be `#print`-audited, falsifying the `191/191` enumeration claim (it cannot taint any checked theorem undetected). Verified absent from the current tree: every `where` is structure/inductive/instance syntax, zero `deriving`/`notation`/`by_cases` in Lean code. Minimal fix: add the notation family, `deriving`, and `ofReduceBool/ofReduceNat/trustCompiler` to `FORBIDDEN_LEAN_TOKENS`; enumerate or reject `where`-auxiliary identifiers; add tamper controls for each.
2. **Masked-source column drift** — `arm1_smooth_dag_theory/arm1_verify.py:848`, `arm1_smooth_dag_theory/arm1_verify.py:916`, `arm1_smooth_dag_theory/arm1_verify.py:946`. With `mask_literals=True`, an interpolated-string escape pair emits 1 character for 2 consumed, and string/raw literals collapse to `""` plus newlines; lines are preserved but columns are not. A declaration sharing a line with a multiline literal's tail can therefore appear at masked column 1 with `same_line_prev=False`, evading only the indentation rule at `arm1_smooth_dag_theory/arm1_verify.py:1451` (it is still enumerated and axiom-checked). No literals exist in the current Lean tree. Minimal fix: pad masked literals/escapes to their original per-line widths.

## 4. Concise Summary

Inspected all 14 snapshot files in full: `PREREG_Q129.md`, `PRIOR_ART_AND_GAP_AUDIT_Q129.md`, `arm1_smooth_dag_theory/STAGE1_REPORT.md`, `arm1_smooth_dag_theory/STAGE1_VERDICT.json`, `arm1_smooth_dag_theory/arm1_verify.py:1` (3479L, all sections), toolchain/lakefile/manifest/root module, `arm1_smooth_dag_theory/lean/VerifyAxioms.lean:1` (191 lines), `arm1_smooth_dag_theory/lean/TransverseDAG/FieldQ.lean:1` (1017L), `arm1_smooth_dag_theory/lean/TransverseDAG/DirectedDAGCumulant.lean:1` (675L), `arm1_smooth_dag_theory/lean/TransverseDAG/BilinearCurl.lean:1` (570L, derivative proof line-by-line), and `arm1_smooth_dag_theory/lean/TransverseDAG/GaugeObstructions.lean:1` (422L), cross-checked against the supplied live receipts. Every R1 finding (P1-1, P2-1…P2-5) is genuinely closed with no soundness regression; the artifact is held at CONDITIONAL solely by the two defense-in-depth P2s above, neither present in the current tree nor capable of falsifying any checked theorem.
