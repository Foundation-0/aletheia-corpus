# Blinded External Audit Report — Track S262 / EXP-Q130 (Round 2)

- **Target:** `track-s262-sass-everystate-verifier/` (`152` Pure-`Init` Lean `4.36.0` declarations + `sm_86_sass_audit.py` + Stage-1 artifacts)
- **Prior R1 Report:** `$HOME/Projects/expedition/verification/reports/AUDIT_S262_Q130_R1.md` (`sha256:45b9bfc84014487bd72c817a70593f09e132d0e0672f20d735210bfb8fcbbe59`, verdict `NEEDS-FIX`, `P0: 0 | P1: 1 | P2: 7`)
- **Audit Round:** `R2` (Independent Blinded External Adversarial Re-Audit, `SOP-11` / `H4`, strictly CPU-only / `0` GPU launches / `0` model weights)
- **Timestamp (UTC):** `2026-12-02T20:22:47Z`
- **Auditor Harness / Model:** `vibe` / `mistral-large-4-0` (invoked via `PYTHONDONTWRITEBYTECODE=1 python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py --cli vibe --model mistral-large-4-0 --prompt $HOME/.cache/aletheia-snaps/q130_r2_audit/PROMPT_R2.md --log $HOME/.cache/aletheia-snaps/q130_r2_audit/VIBE_R2.log --cwd $HOME/.cache/aletheia-snaps/q130_r2_audit/track-s262-sass-everystate-verifier --timeout 600 --scope pure-lean`, `rc=0`, `elapsed=211.6s`, `8` assistant turns, `26` tool effect events [`24` parallel `file_system.read_file` slice calls + `2` `vibe.todo` calls, `0` bash/write calls], `homing=CONVERGING p_fail=0.15 score=+0.69 (0.2ms)`; `prompt_sha256=526bbb8b34ad5c7cd8662c41a856286c1ea6bd4a515491a4bdb491b4550d2639` (`7,394 B`), `raw_log_sha256=eafc0472a482395ef911f5d62a432ba7253da422d87f0ebd13043b87005422fc` (`361,195 B`), `extracted_critique_sha256=e5032229681129cfc5813ceaa7a04a3e95257b9745f88b65c872f86f8e2666bb` (`9,206 B`); isolated read-only snapshot `chmod -R a-w` with `PYTHONDONTWRITEBYTECODE=1`, strictly blinded prompt with `0` model/vendor/tier/CLI names).
- **Audit Verdict:** **`PASS`** (`P0: 0 | P1: 0 | P2: 1` — all `8/8` Round-1 findings `P1-1` and `P2-1..7` verified **`CLOSED`**; `1` non-blocking minor `P2-N1` precision edge on headerless PTX vector braces reproduced by router).

---

## 1. Audited Snapshot SHA-256 Manifest (14 Files, `0` `.lake` / `__pycache__` / ELF / Symlinks / CRLF)

| File | Lines | Bytes | SHA-256 |
| :--- | :---: | :---: | :--- |
| `PREREG_Q130.md` | 71 | 10,426 | `67668ac6513cb7f71b732feb03ce9d9d4b202fb73d0df4af1cdd45251039dc9b` |
| `PRIOR_ART_Q130.md` | 62 | 7,873 | `d71eec25b50e0c1fe32ed2570c53ab9c5db090c188f1c07db5a02eea7db902bd` |
| `STAGE1_REPORT.md` | 47 | 3,686 | `6e0457159e4021322ff77ab2b358dc47df433316a4401035753cbab6db1a8fe0` |
| `STAGE1_VERDICT.json` | 1 | 6,633 | `c15ea77ecc46c1dd8b8eecaab6137013e9a7514dc30f12f3c39abc4ba61f62ee` |
| `sm_86_sass_audit.py` | 2,740 | 121,475 | `b7c254b5f47dc7b65798f1b6e0d00157006c752f91228f1125a6d360c8db774f` |
| `lean/lean-toolchain` | 1 | 25 | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `lean/lakefile.toml` | 7 | 158 | `9f9412230ed1a0905963360bd1ad545123cd1e638ea127adf1e7947e84a4c9f9` |
| `lean/lake-manifest.json` | 6 | 145 | `0a9e40ef6231de7d86bf6165584bd1941532ae017d8b31b3d4dc629a43830b03` |
| `lean/S262WorkQueue.lean` | 10 | 347 | `34c888c233ac262d2295f074cce6d7fcf9e6f62b8ad666769611be0644f023f8` |
| `lean/VerifyAxioms.lean` | 171 | 8,296 | `2783ff524b794015a6d95aaee2a36dd2e18cd19b6db7a8c813a007e177b5c8be` |
| `lean/S262WorkQueue/Model.lean` | 745 | 25,670 | `8f67807bc941fc80ff9c019a3a19329203b35f46fbac5eb43f08dcc6a349cb7e` |
| `lean/S262WorkQueue/Invariants.lean` | 573 | 26,238 | `1e8e8565c19e65914939cd77993eecd6ad877492eb2c0a1a8c10a861d118ea95` |
| `lean/S262WorkQueue/FiniteExhaustive.lean` | 475 | 18,174 | `81adb4f60dc92ac1d1a2f18f9d711b2cb03f6283cbeaa48306695ebc9a664864` |
| `lean/S262WorkQueue/Mutations.lean` | 342 | 12,579 | `97b3dc1e5a437381fa4802e802d49ff56140ce64cc274f1838e8e92b4ed0390f` |
| **Parity:** Source-vs-snapshot SHA-256 check | 14 | — | `SOURCE_SNAPSHOT_SHA_PARITY_OK files=14` |

---

## 2. Independent Router Deterministic Verification Receipts (CPU-Only)

- **3x Isolated Python Parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` on `sm_86_sass_audit.py --check --test`):**
  - **PASS (`RCs: 0 0 0`)**, **`3X_PARITY=EXACT`** (byte-identical canonical stdout JSON `sha256:39d059579b03e439936a932ee5b38b93fcb448ff9a316b404270a6baaa69254b` across all 3 runs; internal `_verify_on_disk_receipts` also verified exact strict-JSON + canonical-byte parity against `STAGE1_VERDICT.json` and text parity against `STAGE1_REPORT.md`).
  - Summary: `schema="s262_q130_stage1_verdict.v1"`, `overall_in_script_pass=true`, `axiom_verification_mode="live_lean_436"`, `r5_passed=23`, `r5_total=23`, `lean_public_decls=152`, `lean_broken_mutations=6`, `lean_broken_mutations_reachable=6`, `lean_axiom_buckets={"Quot.sound,propext":30,"none":31,"propext":91}`, `hygiene_ok=true`, `payload_sha256="a4171b846a7b083a7b28af29ccf4e29894aa9f7823ab6352e486268857250760"`.
  - Fail-closed `--static-lean --check` check: **`RC=1`** (`overall_in_script_pass=false`, `axiom_verification_mode="static_only"`).
- **Live `/tmp` Lean `4.36.0` Replay & Full-Env `Lean.collectAxioms`:**
  - `lake build`: **`RC=0`** (`12 jobs`, `packages = []`, `0` Mathlib).
  - `lake env lean VerifyAxioms.lean`: **`RC=0`**, `152` lines (`none=31`, `propext=91`, `Quot.sound,propext=30`; `0` forbidden axioms, `0` unparsed lines).
  - Full-environment `Lean.collectAxioms` across `S262WorkQueue.*`: **`S262WorkQueue_constants=423` (`non_internal=299`), `forbidden=0`**.
- **Aletheia Static & Lean Audit (`PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/track-s262-sass-everystate-verifier --lean-audit --allow-project-import S262WorkQueue --safety-scan --include-host-hygiene --strict-ancestors`):**
  - **PASS (`status=PASS`, `passed=True`):** `files_scanned=14`, `py_files_scanned=1`, `json_files_scanned=2`, `lean_files_checked=6`, `lean_findings_count=0`, `lean_notices_count=0`, `ancestor_permission_findings_count=0`, `safety_findings_count=0`, `crlf_count=0`, `pycache_count=0`, `leak_count=0`, `syntax_error_count=0`, `bare_assert_count=0`, `json_error_count=0`, `symlink_count=0`.
- **Aletheia R4 `--scripts` Integration (`... audit-check ... --scripts .../sm_86_sass_audit.py --lean-audit --allow-project-import S262WorkQueue --safety-scan --include-host-hygiene --strict-ancestors`):**
  - **PASS (`status=PASS`, `passed=True`):** `r4_scripts_checked=1`, `r4_scripts_passed=1`, `0` findings across all hygiene/Lean/safety/ancestor counters.

---

## 3. R1 Finding Closure Matrix (`8/8` Closed)

| R1 ID | Status | R2 Verification Evidence (`file:lines`) |
| :--- | :---: | :--- |
| **P1-1** | **CLOSED** | `lean/S262WorkQueue/Mutations.lean:210-255` proves `mut5_reachable_from_init : Reachable (initState 1 2) mut5_readyAtEpoch1` via 7 explicit `step?_sound _ _ _ rfl` steps (`Reachable.tail` chain); `all_six_everystate_mutations_caught` (`:318-340`) explicitly requires all `6/6` reachability + counterexample/deadlock proofs; `verify_lean_package` (`sm_86_sass_audit.py:1600-1627`) parses `strip_lean_comments_and_strings(mutations_src)` and enforces 1-to-1 `mutN_reachable_from_init` vs `mutN_(caught_by_checker|causes_total_deadlock)` parity (`KG-3` verifies `6/6` caught and `6/6` reachable). |
| **P2-1** | **CLOSED** | `sm_86_sass_audit.py:2569-2586,2605-2608` sets `KG-5.pass=False` (`status="PENDING_3X_CLI"`, `in_script_hygiene_pass=hygiene["hygiene_ok"]`), separates `gate_verification_scope` into `in_script: ["KG-1","KG-2","KG-3","KG-4"]` vs `external_cli_gates_required: ["KG-5","KG-6"]`, and refuses receipt sealing in `--static-lean` mode (`:2696-2698`, verified `RC=1`). `STAGE1_VERDICT.json`, `STAGE1_REPORT.md:13-20`, and `PREREG_Q130.md:33-40` are fully synchronized. |
| **P2-2** | **CLOSED** | `_analyze_gpr_banks` (`sm_86_sass_audit.py:552-615`) counts distinct non-reused source GPR bank collisions per instruction; `audit_sass_and_ptx` (`:854,858-859,1095-1096`) exposes fail-closed `max_bank_conflicts` gating emitting `REGISTER_BANK_CONFLICT`; `PREREG_Q130.md:17,35` specifies advisory default vs fail-closed `--max-bank-conflicts` budget; verified by `R5_07` & `R5_21`. |
| **P2-3** | **CLOSED** | `audit_sass_and_ptx` classifies `.release.gpu`/`.release.sys` & `STRONG.GPU`/`STRONG.SYS` ordering scopes orthogonally from `.cg`/`.wt` / `.CG`/`.WT` cache hints across both PTX (`sm_86_sass_audit.py:926-936`) and SASS (`:1007-1016`). Verified by 4-way cross-ISA parity in `R5_23` (`:2323-2374`). |
| **P2-4** | **CLOSED** | `_tokenize_top_level_space`, `_looks_like_sass_opcode`, `_split_dual_issue_segment`, and `_extract_raw_instructions` (`sm_86_sass_audit.py:618-722,793-803`) unpack `{ ... }` bundles and split missing-`;` fused instructions (including predicated `@P0` second instructions), flagging `MALFORMED_BUNDLE` as verified by `R5_10` and `R5_22` (`:2301-2321`). |
| **P2-5** | **CLOSED** | `idle_worker_claim_enabled` (`lean/S262WorkQueue/Invariants.lean:518-524`), `claimed_worker_can_finish` (`:526-530`), `epoch_drain_within_workMeasure` (`:532-557`), `PREREG_Q130.md:23-24`, and `PRIOR_ART_Q130.md:62` accurately state 1-step enabledness and bounded existential (`EF`) drain (`<= 3*cap + 1`) with explicit notes that fair-scheduled per-CTA starvation freedom is not assumed. |
| **P2-6** | **CLOSED** | `SafeInv.completedLeCount` (`Invariants.lean:29`) & `workMeasure_le_three_cap : workMeasure s <= 3 * s.capacity` (`:440-447`); `_LEAN_DECL_RE` (`sm_86_sass_audit.py:1266-1271`) covers attributes/modifiers/`class`/`instance`/`abbrev`/`structure`/`inductive`; `strip_lean_comments_and_strings` (`:1282-1448`) handles nested comments, `r#"..."#` raw strings, `s!"{...}"` `interp_stack`, and prime-safe char literals; `scan_lean_source_static` (`:1463-1464`) enforces `Init` / `Init.`; `verify_lean_package` (`:1593-1603`) checks `VerifyAxioms.lean` 1-to-1 (`152/152`) and comment-stripped `Mutations.lean`; verified by `R5_18..20`. |
| **P2-7** | **CLOSED** | `_GPR_TOKEN_RE` & `_expand_gpr_tokens` (`sm_86_sass_audit.py:351-353,514-549`) + `_analyze_gpr_banks` (`:552-615`) expand `.64` (`span=2`), `.128` (`span=4`), `_WIDE_64_MODS`, `_WIDE_128_MODS`, `_FP64_ALU_ROOTS`, and `LDSM` `.2`/`.4` dests with `r <= 255` clamping (excluding `RZ`, `UR*`, `c[...]`, `.reuse`). Verified by `R5_21` (`:2255-2299`: `[R2.64], R7` conflict, `[R254.64]` `max_gpr_id=255`, `STG.E.64` `max_gpr_id=9`, `STG.E.128` `max_gpr_id=11`). |

---

## 4. New / Regression Findings

### `[P0]` Critical — None
### `[P1]` Significant — None

### `[P2]` Minor / Precision Hardening (1 Non-Blocking Note)

| ID | File:Lines | Evidence & Cause | Impact | Minimal Fix |
| :--- | :--- | :--- | :--- | :--- |
| **P2-N1** | `sm_86_sass_audit.py:730-803` (`_extract_raw_instructions`) | **Headerless-PTX brace edge.** `is_ptx_doc` is only set on `.version`, `.visible .entry`, or `.entry` header lines (`:736-738`). Router reproduced directly: on headerless PTX (`{\n ld.global.v4.u32 {r1, r2, r3, r4}, [rd1];\n st.global.v4.u32 [rd2], {r1, r2, r3, r4};\n}` -> `dual_issue_ops=2`; single-line `st.global.v4.u32 [rd2], {r1, r2, r3, r4}` -> `dual_issue_ops=1`), lines `779-801` enter SASS dual-issue brace stripping before `is_ptx` falls back to `opcode.islower()` at `:841`. | Low / non-blocking: real `ptxas`/disassembly inputs and all R5 PTX fixtures carry `.version`/`.entry`, and per-record `opcode.islower()` still preserves PTX classification counts (`weak_global_stores`, etc.); only `dual_issue_ops` / `body[:-1]` can mis-tag headerless PTX snippets containing `{` or trailing `}`. | Gate `{`/`}` dual-issue unpacking on non-lowercase SASS lines (or also mark `is_ptx_doc=True` when a lowercase PTX instruction line is observed). |

---

## 5. Axis Checklist Summary

- **(a) `sm_86` SASS/PTX & `23/23` R5 Controls:** All `23/23` R5 controls (`R5_01`–`R5_23`) run non-tautological positive/negative assertions (`ptxas` V13.4.92 reference fixture, `STG.E.STRONG.GPU`/`.SYS`, `ATOMG`/`HMMA`/`mma.sync`, `LDL`/`STL` + banner contradiction, 4-bank `.64`/`.128` expansion & `--max-bank-conflicts`, `LDSM`/`LDGSTS`/`TMA`, `BAR`/`MEMBAR`/`SYNCS`, malformed dual-issue bundle splitting, `@!PT` filter vs live `@P0 BAR.SYNC`, orthogonal `.cg`/`.wt` vs ordering scope parity, and `#54/#55` exact-`Fraction` Pareto gate).
- **(b) `152`-Decl Pure-`Init` Lean `4.36.0` Package:** `leanprover/lean4:v4.36.0`, `packages = []` (`0` Mathlib), `step? <-> Step` equivalence, inductive `SafeInv` + `3T+1` Lyapunov `epoch_drain_within_workMeasure` (`workMeasure_le_three_cap : workMeasure s <= 3 * s.capacity`), `stepFast_eq_step?` + `checkStateSafeBool_sound` + `6` `by decide` BFS suites, `6/6` reachable broken/deadlock mutations (`mut1`–`mut6`), and `152/152` 1-to-1 `VerifyAxioms.lean` + `423/423` full-env `Lean.collectAxioms` (`0` forbidden axioms).
- **(c) `O_NOFOLLOW`, Strict JSON, Static Scanner & Receipts Parity:** Ancestor-walked `O_NOFOLLOW` + `O_NONBLOCK` + pre/post `fstat` (`R5_14`, `R5_15`), `O_CREAT | O_EXCL | O_NOFOLLOW` atomic writes, strict JSON (`R5_16`, `R5_17`), comment/raw-string/interp-aware Lean lexer (`R5_18`–`R5_20`), `3x -I` exact parity (`0/0/0`), `aletheia audit-check --lean-audit --scripts` `PASS`, and strict-JSON + canonical-byte + report parity enforced by `_verify_on_disk_receipts`.
