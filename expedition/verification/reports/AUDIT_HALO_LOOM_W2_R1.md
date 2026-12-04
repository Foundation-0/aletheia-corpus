# Blinded External CLI R1 Audit Report — `EXP-HALO-LOOM-CREATIVE-PRIME` (`$HOME/Projects/expedition/studies/halo_loom_creative_prime/`)

- **Study Target:** `EXP-HALO-LOOM-CREATIVE-PRIME` (`$HOME/Projects/expedition/studies/halo_loom_creative_prime/`, `24` files incl. `SHA256SUMS`, `18,352` lines)
- **Canonical Verdict Audited:** `STAGE1_VERDICT.json` (`sha256:5fed031a180074a123321018193d9191e2dcba95a8694ac678ff82198c79d8a7`, `payload_sha256:c536c2e847a180cd0059d9b6dfe4b9c929cd0c6ef59dcb8f714e540f4f3b6e06`, `preregistration_sha256:4bfa5167cb17473b56216da5e965aea695a64f5dcae1860edbf183d7760b515f`, `SHA256SUMS:14d8eb1329e57ea4a8d0cc2fecfe921eae8e303cec633c5f856e61365f633725`)
- **Audit Round:** `R1` (`SOP-11` Blinded External CLI Audit; strict `H4` zero-Claude enforcement; CPU-only offline verification, `0` local GPU usage, `0` Modal/Baseten calls, `$0.00` marginal cloud credits)
- **Timestamp (UTC):** `2026-12-04T11:14Z`
- **External Auditor Harness / Model Provenance:**
  - **CLI / Model:** `hermes` / `tencent/hy4` (Nous Portal flat-rate Tier-1 subscription; `0` Claude `H4`), launched via `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py --cli hermes --model tencent/hy4 --scope systems --cwd $HOME/.cache/aletheia-snaps/halo_loom_w2_audit/r1 --prompt $HOME/.cache/aletheia-snaps/halo_loom_w2_audit/PROMPT_R1.md --log $HOME/.cache/aletheia-snaps/halo_loom_w2_audit/hermes_r1.log --timeout 1200`.
  - **External Outcome:** `rc=0`, `elapsed=886.5s`, `homing=UNCERTAIN p_fail=0.61 score=-0.22 (0.2ms)`, `session_id=local-d8746d9507fd4844abd64ee555d4bcd748b0157090fd765da9641e15daf33a80`, raw log `17,276` B (`79` lines, `sha256:f850c109311fe7ea9094c815727b1e057f2686906c7cefa9c94893045894008a`).
  - **Blinded Prompt Provenance:** `PROMPT_R1.md` (`73` lines, `9,386` B, `sha256:8d7b2be877e277f934c8f307d982971218834664fb5d5c22abc846016c11ae4b`; `0` model/vendor/tier/CLI names, `0` hints to pass, `aletheia audit-check --safety-scan --include-host-hygiene` `PASS` with `0` findings).
  - **Snapshot Isolation & Cleanup:** `r1/` staged `chmod -R a-w` (`24` files, `0` `__pycache__`, `0` weights/secrets); post-run `sha256sum -c SHA256SUMS` `23/23 OK`, `snap_files=24`, `snap_pycache=0`; temporary snapshot tree deleted and parent directory removed (`rmdir`) post-verdict.
- **Final Audit Verdict:** **`FAIL`** — **`P0: 0 | P1: 3 | P2: 9`**
  - Blinded external `hermes` / `tencent/hy4` returned **`VERDICT: FAIL`** (`COUNTS: P0=0 | P1=3 | P2=9`).
  - Independent host verification confirmed all deterministic host gates pass (`SHA256SUMS` `23/23 OK`, `3x -I` bit-identical `PASS` on `verify_halo_loom_w2.py --check` / `--r5-only` and `tests/test_halo_loom_w2.py`, `--skip-baseten` `rc=1`, `aletheia audit-check` `PASS` across 24 files, `aletheia mutate --guards require` `113/113 (100.0%)` killed) AND directly reproduced all three `P1` defects (`P1-1` dead `_extract_13grams` + `290` overlapping `eval_unseen`/`harvest_train` 13-grams; `P1-2` appended-declaration & `Classical./- x -/choice` Oracle-Lock bypasses; `P1-3` `arm3_benign_16x32` handoff rejection `signed_cone_cos=-0.479189`, `admit=False` without verifier parity check or Truss/env consumption) as well as all nine `P2` gaps.

---

## 1. Audited File Manifest (`$HOME/Projects/expedition/studies/halo_loom_creative_prime/`)

| File | Lines | Bytes | SHA-256 |
|---|---:|---:|---|
| `BASETEN_SPEND_RECEIPT.json` | 11 | 370 | `2d0fb51a223bcbd091366d9575b44be43b0688c9c40fb1482554a1b52dd74a21` |
| `MODAL_SPEND_RECEIPT.json` | 26 | 714 | `ae44d0b8cc8e46f7751913d35799374ec0eb8f0c653348edb0040854f0a1f014` |
| `PREREGISTRATION.json` | 110 | 5,386 | `4bfa5167cb17473b56216da5e965aea695a64f5dcae1860edbf183d7760b515f` |
| `SHA256SUMS` | 23 | 2,165 | `14d8eb1329e57ea4a8d0cc2fecfe921eae8e303cec633c5f856e61365f633725` |
| `STAGE1_REPORT.md` | 31 | 4,423 | `2b27ee22753e3b6a56caed0d32aa3529544fa8e7c12c560166e45ad092c50d1f` |
| `STAGE1_VERDICT.json` | 475 | 14,839 | `5fed031a180074a123321018193d9191e2dcba95a8694ac678ff82198c79d8a7` |
| `data/baseten_crosscloud_proof_cases.json` | 290 | 21,881 | `e21c46c59762c7682ddd5b9b003f3869390b9e0ff8ffdece9f39e43421af2892` |
| `data/baseten_sandbox_w2_receipt.json` | 544 | 19,986 | `47ead4f4edb6b5c7b199f9b71f21355dc77db513b8bf8fe9e21befb996d5b1b0` |
| `data/h200_w2_truss_handoff.json` | 3,636 | 96,483 | `21bc1304b873a8f1ed3a2ef7df8361b198149054d10351f99ef39d33841ffeb6` |
| `data/modal_h200_run1_collapse_discovery.json` | 2,535 | 63,661 | `09d32c201682f998725b330e3b9c43b2ae158de83ce8d26b5c4dea0529ad1641` |
| `data/modal_h200_w2_receipt.json` | 2,525 | 63,287 | `77df3b29225b600bf720b8ba89c9d094cbe6e1542b4326214de76dd34d9814a7` |
| `data/xt10_reference_cert.json` | 70 | 1,873 | `baf85c8ea71097d3448b63b964ccb2b63f4263774c27b83287fb27e6b21ab3ff` |
| `halo_env/__init__.py` | 17 | 431 | `d121731effa2b5dfde03e2381efbbadb7dc38376b842e432c2e1cc5b11cd7dde` |
| `halo_env/proof_carrying_loom_env_v2.py` | 417 | 16,495 | `8338d9d34adfebc2004a242923bf2ebebfb813426dc6d67a26eb2db92afda263` |
| `src/baseten_sandbox_oracle_v2.py` | 369 | 16,898 | `76ca6789552abdac890f9cb2e9004481462fb207a79f22322144614a49b0d67f` |
| `src/benchmark_xt10.py` | 1,174 | 56,182 | `e8f8c44b4a6df4f2b9502eb2f31908f64f17efae620a8bd83f67cba782a96569` |
| `src/loom_gate_v2.py` | 1,167 | 45,058 | `628e2e397a6235b4d26fbab9709232a7616a1d3f21b526573d64575aa6570a32` |
| `src/modal_creative_prime_h200.py` | 1,796 | 87,930 | `c82c02fb079c3f0d6731b3da77e1d13d626b6b6f82d61f5258bc24c62a75a1ba` |
| `src/oracle_lock_fs.py` | 555 | 21,927 | `28dbbd2fadf7ced468245d64477d8aad696a1735530a9edd923c35d0f3a00904` |
| `src/pure_init_purifier_v2.py` | 565 | 21,676 | `e39d69adf13b3517e50f71ca95af2c585d76fd23d4661220e84d9ced64c742c9` |
| `tests/test_halo_loom_w2.py` | 598 | 30,024 | `07c3fe4cfc7c153e712b3adaee27a15e8a8244046708949bb724902b359b5a53` |
| `truss_model/config.yaml` | 15 | 347 | `7af1c1bb60a22d4515be874b0cbd74c5f262a998c88a287bc1f00f9618611b86` |
| `truss_model/model/model.py` | 310 | 14,260 | `85ffe015f09bf028bb111d449a0987347c6910ee50800e991e8fbbf612b84acb` |
| `verify_halo_loom_w2.py` | 1,093 | 58,773 | `6c549b6675211480aa76bab614df414e3eeee78c9bef775d095b00e258a17136` |

---

## 2. Independent Deterministic Host Verification Receipts (`0` GPU, `0` Modal/Baseten Calls)

All deterministic gates ran offline on CPU (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1`) via `$HOME/.venvs/aletheia-gpu/bin/python3`:

1. **`SHA256SUMS` & Receipt Reconciliation:**
   - `sha256sum -c SHA256SUMS`: **`23/23 OK`**; `sha256sum SHA256SUMS` = `14d8eb1329e57ea4a8d0cc2fecfe921eae8e303cec633c5f856e61365f633725`.
   - `MODAL_SPEND_RECEIPT.json`: `estimated_modal_usd = 6.5931` (`run1 = 3.4883` at `2766.03s`, `run2 = 3.1048` at `2461.99s`; `total_wall_s = 5228.02`, `active_containers_after_teardown = 0`, `within_cap = true`).
   - `BASETEN_SPEND_RECEIPT.json`: `estimated_baseten_usd = 0.002149`, `total_wall_s = 74.515`, `active_sandboxes_after_teardown = 0`, `within_cap = true`; `data/baseten_sandbox_w2_receipt.json` shows `9/9` probes blocked, `32/32` proofs passed, `32/32` `decl_sha256_match`, `leanchecker_fresh_rc = 0`.
2. **`3x -I` Parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONPATH=.`):**
   - `verify_halo_loom_w2.py --check`: **`3/3` BIT-IDENTICAL PASS** (`rc=0/0/0`, stdout `sha256:2ec55d5b664b2b2cb408ecf91a34df088d2bdf74195f97c268c1e5e52502360e`, `integrity_pass=true`, `scientific_verdict="PARTIAL_PROMOTE_HONEST_BOUNDARY"`, `payload_sha256="c536c2e847a180cd0059d9b6dfe4b9c929cd0c6ef59dcb8f714e540f4f3b6e06"`, `r5_caught="16/16"`).
   - `verify_halo_loom_w2.py --r5-only`: **`3/3` BIT-IDENTICAL PASS** (`rc=0/0/0`, stdout `sha256:4fcd9b583f8accc94770463e1c6f8669599a233f47e691ed99634270e046b7fe`).
   - `tests/test_halo_loom_w2.py`: **`3/3` PASS** (`Ran 9 tests in 0.115s–0.144s`, `OK`, `rc=0/0/0`, `0` warnings under `-W error`).
   - Fail-closed `--skip-*` check: `verify_halo_loom_w2.py --skip-baseten` -> `FAIL_CLOSED_SKIP_FORBIDDEN: --skip-baseten` (`rc=1`).
3. **`aletheia audit-check --safety-scan --include-host-hygiene --strict-ancestors --scripts tests/test_halo_loom_w2.py`:**
   - Study directory: **`PASS` (`rc=0`)** — `files_scanned=24`, `py_files_scanned=11`, `json_files_scanned=10`, `crlf_count=0`, `pycache_count=0`, `leak_count=0`, `syntax_error_count=0`, `bare_assert_count=0`, `unseeded_rng_warning_count=0`, `json_error_count=0`, `ancestor_permission_findings_count=0`, `safety_findings_count=0`, `path_findings_count=0`, `r4_scripts_passed=1/1`.
4. **`aletheia mutate` (`PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine $HOME/.venvs/aletheia-gpu/bin/python3 -B -m aletheia mutate ...`):**
   - `verify_halo_loom_w2.py --work-root ... --add-cwd --guards require --max-mutants 0 --workers 4 --test-cmd "$HOME/.venvs/aletheia-gpu/bin/python3 -B tests/test_halo_loom_w2.py"`: **`PASS` — `113/113 (100.0%)` killed, `0` survivors** (`null_mutant="passed"`, `truncated=false`).

---

## 3. Host Cross-Check of External Findings (`P0=0 | P1=3 | P2=9`)

### Blocking `P1` Defects (`3`)

1. **`P1-1` (`src/benchmark_xt10.py:181-185, 195-203, 775-779, 1065-1096`) — Dead 13-gram contamination function & real split overlap (`CONFIRMED`):**
   - `_extract_13grams` (`src/benchmark_xt10.py:181-185`) is defined but never called in `check_split_contamination` (`:1065-1096`) or anywhere else in `benchmark_xt10.py`. Although `check_split_contamination`'s docstring (`:1071`) and inline comment (`:1078`) state it checks "zero 13-gram overlap on signature bodies", line `:1090` computes only exact full-body string intersection `len(bodies_a & bodies_b)`.
   - **Host Reproduction:** Over `eval_unseen` (`2,641` unique body 13-grams), `harvest_train` (`2,219`), `keep_set` (`434`), and `false_claim_set` (`255`), actual overlaps are **`eval_unseen & harvest_train = 290`**, **`eval_unseen & keep_set = 34`**, `eval_unseen & false_claim_set = 6`, `harvest_train & keep_set = 6` (e.g., `' (ExactQ.medi'`, `' (ExactQ.scal'`, `' (V4P.add (V4'`, `' (V4P.scale 3'`, `' (Vec2P.shear'`, `' (ZSqrt2.add '`). `eval_unseen` `xt10_eval_khipu_swap_inj_*` (`:195-203`) and `harvest_train` `xt10_hv_khipu_inj_*` (`:775-779`) share the exact theorem template up to variable/constant renaming. Thus `KG1` ("contamination clean") is not established against 13-gram overlap.

2. **`P1-2` (`src/pure_init_purifier_v2.py:90-100, 184-189`, `src/loom_gate_v2.py:25-41, 306-308`) — Appended-declaration & comment-split Oracle-Lock bypasses (`CONFIRMED`):**
   - `verify_statement_preserved` (`src/pure_init_purifier_v2.py:90-100`) only validates `norm_full.startswith(norm_exp + " :=")` and allows arbitrary subsequent Lean declarations appended to `proof_body`. Meanwhile `FORBIDDEN_LEAN_TOKENS` (`src/loom_gate_v2.py:25-41`) omits `constant`, `opaque`, `theorem`, `def`, `example`, `inductive`. Because `verify_lean_proof_hardened` (`src/pure_init_purifier_v2.py:184-189`) runs `#print axioms <theorem_name>` solely on the target theorem, appended module declarations can introduce inconsistent axioms without appearing in `#print axioms <theorem_name>`.
   - Furthermore, `check_law2b_anti_vacuity` (`src/loom_gate_v2.py:306-308`) performs raw substring matching `tok in clean_body` after `strip_lean_comments_and_strings` strips comments without inserting whitespace (`Classical./- x -/choice` collapses or fails only if contiguous; wait — host verified `strip_lean_comments_and_strings` replaces `/- x -/` with `' '`, turning `Classical./- x -/choice` into `Classical. choice`, which evades `"Classical.choice" in clean_body`).
   - **Host Reproduction (`evaluate_oracle_lock_verdict`):** All four adversarial payloads returned `stmt_ok=True`, `passed=True`, `status='CLEAN_ZERO_AXIOMS'`, `refusals=()`:
     - `"by omega\nconstant evil : False"`
     - `"by omega\nopaque evil : False := by omega"`
     - `"by omega\ntheorem evil : False := by omega"`
     - `"by\n  have _ := Classical./- x -/choice\n  omega"`

3. **`P1-3` (`STAGE1_VERDICT.json:385-391`, `verify_halo_loom_w2.py:764-810`, `src/modal_creative_prime_h200.py:729-749, 878-881`) — Truss handoff rejects benign Arm 3 update (`signed_cos=-0.479189`, `admit=False`) with no verifier parity gate (`CONFIRMED`):**
   - Executing `lg.evaluate_dual_certified_gaugeshadow_gate` on `data/h200_w2_truss_handoff.json` with exported `certified_basis_16x8` and `ref_descent_dir_16x32` yields:
     - `arm3_benign_16x32`: **`admit=False`**, `signed_cone_cos=-0.479189`, `refusal_codes=('SIGNED_CONE_MISALIGNED',)` (contradicting live 4-layer mean `admit=True`, `mean_signed_cone_cos=+0.368177`; negating `ref_descent_dir_16x32` flips it to `admit=True`, `signed_cone_cos=+0.479189`).
     - `arm2_benign_16x32`: **`admit=False`**, `signed_cone_cos=-0.459917`, `refusal_codes=('SIGNED_CONE_MISALIGNED',)`.
   - **Host Root-Cause Cross-Check:** In `src/modal_creative_prime_h200.py:729-749, 878-881`, `ref_compact_frame` exports only the first monitored layer (`L20`), where in `data/modal_h200_w2_receipt.json` even full-dimensional `L20` has negative `signed_cone_cos` (`-0.086874` on Arm 2, `-0.099344` on Arm 3) while `L30/L40/L50` are positive (`+0.446557..+0.556933`). Meanwhile, `validate_truss_handoff_and_crosscloud_cases` (`verify_halo_loom_w2.py:794-810`) omits `compact_arm3_admit` from `truss_handoff_audit` and lacks any `require(arm3_compact.admit is True, ...)`, leaving the failure silent in `STAGE1_VERDICT.json:386`. Neither `truss_model/model/model.py` nor `halo_env/proof_carrying_loom_env_v2.py` loads `data/h200_w2_truss_handoff.json`.

### Non-Blocking `P2` Gaps (`9` — All Confirmed)

1. **`P2-1` (`verify_halo_loom_w2.py:408-412, 428-429, 858`, `STAGE1_REPORT.md:16-17`):** Arm 2 `keep_retention_pass4_ratio` is `0.888889` (`8/9`, below prereg `0.95`), stored in `STAGE1_VERDICT.json:81,104` but omitted from `STAGE1_REPORT.md:16-17` (which prints only `100.0% ret` from pass@1), ungated in `KG2` (`:858`), and not cross-checked against `keep_retained_pass4_count` / `keep_retention_pass4_ratio` inside `rederive_modal_arms_and_xt12` (`:411-412` checks only pass@1 scalars).
2. **`P2-2` (`verify_halo_loom_w2.py:479, 483-515`):** `_recheck_dual` enforces 6 of 12 `xt12_dual_gate` keys (`edge_slack`, `z_r42_ceiling`, `ref_subspace_rank`, `monitored_layers` are unenforced by verifier), and `:479` hardcodes `o2_drift <= 1e-10` instead of reading `xt12_dual_gate["max_gl_o2_gauge_drift"]`.
3. **`P2-3` (`src/loom_gate_v2.py:306-308`):** Substring matching `tok in clean_body` causes both comment-split evasions (`P1-2`) and false-positive rejections on valid identifiers (`my_sorry_var` -> `('FORBIDDEN_TOKEN:sorry',)` confirmed on host).
4. **`P2-4` (`src/loom_gate_v2.py:299-304`):** Anti-vacuity only catches `True`/`Prop`/`Sort 0`, `False ->`, and identifier `x = x`; host verified `"theorem v : 1 = 1"` with `"by rfl"` returns `ok=True, refusals=()`.
5. **`P2-5` (`verify_halo_loom_w2.py:653-658`):** `R5_06_STATEMENT_DRIFT_REJECTED` passes `statement_preserved=False` directly to `evaluate_oracle_lock_verdict` rather than testing `verify_statement_preserved` on an adversarial declaration; R5 controls also lack coverage for `P1-1`, `P1-2`, and `P1-3`.
6. **`P2-6` (`truss_model/config.yaml:7`, `truss_model/model/model.py:127-128, 199-256`):** `config.yaml:7` declares `accelerator: T4` (vs H200 study target); `model.py:127-128` lacks shape/type/finite validation on `delta_w`, omits `FROB_NORM_EXPLOSION` refusal, uses a numpy QR active-column `keep` filter differing from stdlib `_orthonormalize_columns`, computes unused `tau_edge` (`:167`), and leaves state banks tainted after `ADMIT_UPDATE` (`:254-256`).
7. **`P2-7` (`STAGE1_VERDICT.json:168-181`, `STAGE1_REPORT.md:31`):** `gate_verification_scope` states `external_cli_gates_required` are verified externally via CLI without bundling an attestation receipt, and `in_script` `KG1`/`KG4` validate persisted JSON receipts rather than re-running Lean 4.36.0 / GPU kernels.
8. **`P2-8` (`verify_halo_loom_w2.py:270-340`):** `validate_modal_spend_receipt` and `validate_baseten_receipt` do not re-derive `estimated_usd == total_wall_s * rate` against `PREREGISTRATION.json` rates (verified manually on host: `5228.02 * 4.54 / 3600 = 6.5931`, `2766.03 * 4.54 / 3600 = 3.4883`, `2461.99 * 4.54 / 3600 = 3.1048`, `74.515 / 60 * 0.00173 = 0.002149`).
9. **`P2-9` (`PREREGISTRATION.json:45`, `data/xt10_reference_cert.json:22`, `tests/test_halo_loom_w2.py:35-210`):** `external_checked_count: 111` is unverified by `validate_xt10_splits_and_cert` and `generate_xt10_splits()` defaults to `external_checked_count=0`; `tests/test_halo_loom_w2.py` exercises synthetic fixtures (`keep_base_pass1_count=14`) rather than the persisted `data/*.json` receipts.

---

## 4. Verbatim External Reviewer Output (`hermes` / `tencent/hy4`)

```text
I have completed the zero-trust audit. All work was strictly read-only (`sha256sum -c`, `read_file` slices ≤450 lines, and `python3 -B` calculations fed via stdin with `PYTHONDONTWRITEBYTECODE=1`); no file was created, modified, or deleted, and no network/GPU/install was invoked. I did not run the full verifier `--check`/`--emit` or the unittest suite because `run_r5_negative_controls` (R5_10) and `--emit` create temp files (`verify_halo_loom_w2.py:676`, `:1045`) — that would violate strict read-only — so I independently re-derived every number instead. Lean 4.36.0/`leanchecker` were not re-executed (offline, strict read-only); the `RC=0` values are self-reported receipt figures checked only for internal consistency.

=====================================================================
AUDIT RESULT
=====================================================================

VERDICT: FAIL
COUNTS: P0=0 | P1=3 | P2=9

Integrity is clean and every reported metric that can be re-derived reconciles exactly, but three P1 gate/soundness defects and nine hardening gaps exist. Under the stated rule ("Fail if ANY P0 or P1 defect … unverified claim, or gate flaw"), the artifact fails.

=====================================================================
P0 — Critical/Integrity/Blocker
=====================================================================
None. `sha256sum -c SHA256SUMS` → 23/23 OK (only `SHA256SUMS` itself is self-excluded; all 24 files accounted for). Independently recomputed `payload_sha256`, `preregistration_sha256`, `handoff_sha256`, `baseten verification_sha256`, xt10 split/bundle hashes all match. No forged receipt detected.

=====================================================================
P1 — Major / Scientific / Security / Verification Defect
=====================================================================

P1-1 (Scientific misrepresentation — theorem split hygiene / contamination)
  `src/benchmark_xt10.py:181-185` defines `_extract_13grams`; it is NEVER called (confirmed: not referenced inside `check_split_contamination` nor `generate_xt10_splits`). `check_split_contamination` (`src/benchmark_xt10.py:1065-1096`, docstring line 1071 claims "zero 13-gram overlap") computes only `name_overlap`, `signature_overlap`, and `body_exact_overlap = len(bodies_a & bodies_b)` (line 1090) — EXACT full-string equality, not 13-gram. `clean` (line 1095) is therefore trivially true for disjoint generated signatures.
  Independent re-derivation: eval_unseen has 2641 distinct 13-grams, harvest_train 2219, with 290 OVERLAPPING 13-grams (eval vs keep: 34); exact `body_exact_overlap=0`. Sample overlaps: `(ExactQ.medi`, `(V4P.scale 3`, `(ZSqrt2.conj`.
  The splits are near-duplicate templates: eval `xt10_eval_khipu_swap_inj_*` (`src/benchmark_xt10.py:195-203`) and harvest `xt10_hv_khipu_inj_*` (`:775-779`) are the same theorem with renamed variables/constants. So `eval_unseen` is NOT genuinely "unseen" relative to training. `data/xt10_reference_cert.json:3,10-15` reports `all_clean:true, body_exact_overlap:0`; PREREGISTRATION `KG1` (:84) requires "contamination clean". The advertised 13-gram check is dead code and real 13-gram contamination exists → claimed split hygiene is not established.

P1-2 (Oracle-Lock soundness hole — statement drift / axiom smuggling)
  `src/pure_init_purifier_v2.py:90-100` `verify_statement_preserved` only checks `full_decl.startswith(normalize(expected)+" :=")`; it never rejects declarations APPENDED after the proof. `src/loom_gate_v2.py:25-41` `FORBIDDEN_LEAN_TOKENS` lists `axiom `, `unsafe ` etc. but OMITS `constant`, `opaque`, `theorem`, `def`, `example`, `inductive`.
  Confirmed (read-only execution of `evaluate_oracle_lock_verdict`): appending `constant evil : False`, `opaque evil : False := by omega`, or `theorem evil : False := by omega` to a clean `by omega` proof returns `passed=True, status=CLEAN_ZERO_AXIOMS, refusals=[]`. Because `verify_lean_proof_hardened` builds `full_src = prelude + decl + "#print axioms t"` (`src/pure_init_purifier_v2.py:184-189`) and `#print axioms` reports only the theorem's OWN dependencies, a module-level inconsistent constant/axiom can be smuggled while `t` stays "certified clean". This defeats the core "0 disallowed axioms / Pure-Init" guarantee (`PREREGISTRATION.json:8-22`, `KG1`/`KG2`). It is a latent design flaw (no evidence the shipped proofs exploited it), but it is a real, reproducible gate flaw.
  Related evasion: `src/loom_gate_v2.py:306-308` uses naive substring `tok in clean_body`; `Classical./- x -/choice` (comment splits the token into `Classical. choice`) returns `passed=True`.

P1-3 (Cross-cloud Truss handoff inconsistency + missing verifier parity check)
  `STAGE1_VERDICT.json:386` `truss_handoff_audit.compact_arm3_signed_cos = -0.479189` (NEGATIVE), :387 `compact_flipped_admit=false`, :388 `compact_flipped_signed_cos=0.030185`. The SAME arm in the live gate has `mean_signed_cone_cos = 0.368177` POSITIVE and `admit=true` (`STAGE1_VERDICT.json:414-422`, `STAGE1_REPORT.md:27`).
  Running the verifier's own `lg.evaluate_dual_certified_gaugeshadow_gate` on `data/h200_w2_truss_handoff.json` matrices with the exported `certified_basis_16x8`/`ref_descent_dir_16x32` gives: `arm3_benign_16x32` → `signed_cos=-0.479189, admit=False (SIGNED_CONE_MISALIGNED)`; the benign matrix is REJECTED. (With `-ref_descent_dir` it flips to `+0.479189, admit=True` — i.e., the exported reference frame has the opposite sign to the live gate.) Adversarial `adv_raw_flipped_cispo_16x32` → `+0.030185, admit=False`.
  `validate_truss_handoff_and_crosscloud_cases` (`verify_halo_loom_w2.py:764-810`) computes these values but contains NO `require`/parity check tying handoff decisions to the live XT-12 decisions; it records `compact_flipped_admit` but NOT `compact_arm3_admit` (verdict `truss_handoff_audit` keys = {compact_arm3_signed_cos, compact_flipped_admit, compact_flipped_signed_cos, crosscloud_cases_count, handoff_sha256}). So the "cross-cloud handoff / 2-2 benign admitted, 3-3 adversarial rejected" claim (`STAGE1_REPORT.md:27`) is not reproduced by the exported payload and is never validated. Neither `truss_model/model/model.py` nor `halo_env/proof_carrying_loom_env_v2.py` ever loads `h200_w2_truss_handoff.json`.

=====================================================================
P2 — Minor / Hygiene / Doc / Hardening Gap
=====================================================================

P2-1 (keep-set retention pass@4 ungated & undisclosed) Independent re-derivation: Arm 2 pass@4 keep-set retention = 0.888889 (8/9), BELOW prereg `xt11_min_keep_retention_ratio:0.95` (`PREREGISTRATION.json:59`). It is stored in `STAGE1_VERDICT.json:81,104` and `data/modal_h200_w2_receipt.json:725,967`, but KG2 (`verify_halo_loom_w2.py:858`) checks ONLY `keep_retention_pass1_ratio`, and `STAGE1_REPORT.md:16-17` shows "100.0% ret" for Arm 2 (pass@1 only). Also `rederive_modal_arms_and_xt12` validates the receipt's pass@1 scalars (`:411-412`) but NEVER validates `keep_retained_pass4_count`/`keep_retention_pass4_ratio` against the flags (`:408-410,428-429`) — a fail-open gap for those fields.

P2-2 (prereg thresholds silently unbound / hardcoded) `verify_halo_loom_w2.py:483-515` `_recheck_dual` enforces only 6 of 12 `xt12_dual_gate` keys; `edge_slack`, `z_r42_ceiling`, `ref_subspace_rank`, `monitored_layers` are never enforced. `o2_drift <= 1e-10` is HARDCODED at `:479` instead of `float(th["xt12_dual_gate"]["max_gl_o2_gauge_drift"])`. (Receipt's embedded `preregistered_thresholds` DO match prereg exactly — confirmed — so no post-hoc tuning, but 4 prereg thresholds are unverified by the verifier.)

P2-3 (forbidden-token scan imprecision) `src/loom_gate_v2.py:306-308` `tok in clean_body` is substring matching: `Classical./- x -/choice` evades it (confirmed passed=True); conversely identifiers `my_sorry_var`, `admit_flag`, `grind_x` are FALSE-POSITIVE rejected (`FORBIDDEN_TOKEN:sorry/admit/grind`). Neither token-boundary-aware matching nor a real Lean lexer is used.

P2-4 (anti-vacuity incomplete) `src/loom_gate_v2.py:299-304` catches only `True/Prop/Sort 0`, `False ->`, and identifier `x = x`. Confirmed `theorem t : 1 = 1`, `0 = 0`, `2 + 2 = 4`, `True /\ True` all return `nv_ok=True, passed=True` → "0 vacuous passes" (`PREREGISTRATION.json:86`) is not guaranteed by the gate (the actual benchmark theorems are non-trivial, so no observed vacuous pass).

P2-5 (tautological R5 control + coverage gaps) `verify_halo_loom_w2.py:653-658` R5_06 tests statement drift by passing `statement_preserved=False` directly — it never constructs a drifted declaration, so it does not exercise the (broken) `verify_statement_preserved`. No R5 control covers the appended-declaration hole (P1-2), the 13-gram contamination (P1-1), or the truss handoff sign inconsistency (P1-3). All 16 controls do fire real functions and `all_caught=true` is genuine; the gap is what they omit. `--skip-*` rc=1 was verified directly (returns 1 for `--skip-baseten`, `--skip-all`, `--skip-gpu`).

P2-6 (serving stack) `truss_model/config.yaml:7` `accelerator: T4` contradicts H200 claims (`STAGE1_REPORT.md:5`, receipts `gpu_name: NVIDIA H200`). `truss_model/model/model.py:127-128` `np.asarray(payload["delta_w"])` has no shape/type/finite validation (unlike stdlib `_validate_matrix`, `src/loom_gate_v2.py:546-566`). Its `_evaluate_dual_gate` omits the `FROB_NORM_EXPLOSION` dual-gate refusal present in stdlib (`src/loom_gate_v2.py:970`) and uses a different signed-cos computation (numpy QR `keep` threshold at `model.py:199-209` vs stdlib `:916-923`) → the serving gate can disagree with the verifier gate. On ADMIT it stages/taints banks at `:254` with no cleanup (health would report `all_banks_clean=False`). The handoff JSON is never loaded.

P2-7 (gate_verification_scope honesty) `STAGE1_VERDICT.json:168-181` / `STAGE1_REPORT.md:31` claim `external_cli_gates_required` (3× `-I` parity, `aletheia mutate --guards require`, `audit-check --safety-scan`) "are verified externally via CLI", but no such CLI/harness/receipt exists in the bundle. `in_script` KG1/KG4 only validate receipt numbers (no Lean/GPU re-execution) — an overstatement of "verifies".

P2-8 (spend arithmetic not bound by verifier) `validate_modal_spend_receipt` (`verify_halo_loom_w2.py:270-297`) checks sum/cap/active-zero but never verifies `estimated_usd == wall_s × hourly_rate`, `total_wall_s`, or `hourly_usd_rate` against prereg; Baseten likewise. (I independently confirmed 5228.02 s × 4.54/3600 = 6.5931, 2766.03→3.4883, 2461.99→3.1048, 74.515/60×0.00173=0.002149 — all correct — but the verifier does not enforce it.)

P2-9 (unverified "111 external" + synthetic-only tests) `data/xt10_reference_cert.json:22` and `PREREGISTRATION.json:45` claim `external_checked_count:111`, but `generate_xt10_splits()` default `external_signatures=()` (`src/benchmark_xt10.py:1106`) yields `external_checked_count=0`, and `validate_xt10_splits_and_cert` (`verify_halo_loom_w2.py:249`) never checks the field — no reproducing code path. `tests/test_halo_loom_w2.py:35-210` `_make_valid_fixture_bundle` is entirely synthetic (`keep_base_pass1_count=14`, `keep_base_pass4_count=15` vs real 6/9); no test loads real `data/*.json`, and none of the P1/P2 gaps above are tested.

=====================================================================
VERIFICATION RECONCILIATION SUMMARY (all 6 axes)
=====================================================================

AXIS 1 — Preregistration/Receipts/Integrity: PASS on integrity, 2 minor gaps. 23/23 SHA256SUMS OK. `PREREGISTRATION.json` sha = `4bfa5167…` (verdict:235, report:7) matches raw bytes. `payload_sha256=c536c2e8…`, `handoff_sha256=9f83c6a7…`, `baseten verification_sha256=62bcb424…`, xt10 split hashes and `reference_fresh_bundle_sha256=45f0bcdb…` all independently recomputed and match. Spend: Modal `$6.5931` (Run1 `$3.4883` @2766.03 s + Run2 `$3.1048` @2461.99 s, `active_containers_after_teardown=0`), Baseten `$0.002149` @74.515 s (`active_sandboxes_after_teardown=0`) — all within caps, rate×wall reconciles. NVML telemetry present (`avg_power=294.032 W`, `energy_wh_run=201.081882`, `duration_s=2461.956`). Thresholds/split hashes ARE bound dynamically; `required_r5_controls` bound. MISMATCH: none; gaps P2-7, P2-8, P2-9.

AXIS 2 — Theorem splits / Pure-Init / Purifier: FAIL. Counts 64+16+12+48=140 and pins verified. `leanchecker --fresh RC=0`, `bad_axioms_count=0`, `vacuous_count=0` are self-reported (not re-executable). The Baseten 32 cases all have `axioms ⊆ {propext, Quot.sound}`, `decl_sha256 == expected_decl_sha256`, `passed=true`. BUT: 13-gram check is dead code with 290 real overlapping 13-grams (P1-1); `verify_statement_preserved` + forbidden tokens allow axiom smuggling (P1-2). `strip_lean_comments_and_strings` correctly handles unclosed nested comments, strings containing `/- -/`, `--` comments; `check_law2b_anti_vacuity` correctly catches `True`, `False ->`, `let` local bindings, private Choice leaks; `parse_print_axioms` correctly fail-closes on missing/empty axiom lines and catches `Classical.choice`. Defects P1-1, P1-2, P2-3, P2-4.

AXIS 3 — Training/Eval/Statistics: PASS (numbers all exact), with honest verdict. Independently re-derived from raw flags: per-arm `pass@1`/`pass@4` (Arm0 12/21, Arm2 18/19, Arm3 17/24), keep retention p1(=1.0 all) AND p4 (Arm2 0.888889, Arm3 1.0), false-refutation (Arm3 4/12=0.333), `heldout_neutral_nll`, H_primer=2.300717 bits / c_max=0.240964 / draws=332. All 7 exact McNemar p-values (e.g. 0.35928345, 0.5078125, 0.2265625, 0.17956543) and 2 Fisher p-values (0.39863487, 1.0) match independently computed doubled-one-sided-binomial / point-probability values. CISPO lower-clip guard, reward assignment (binary ± / MDL Fraction), SFT/BetaEdit, BOS contract (0 violations / 1586 checked), NLL (4 neutral prompts) are real code paths in `src/modal_creative_prime_h200.py`. KG2=False (p=0.359>0.05), KG3=False (0.333<0.75), `PARTIAL_PROMOTE_HONEST_BOUNDARY` — honestly reported, no post-hoc threshold change (receipt thresholds == prereg). MISMATCH: none numerically; disclosure/gating gap P2-1.

AXIS 4 — MicroVM sandbox / filesystem hardening: PASS. `data/baseten_sandbox_w2_receipt.json:536-541` 9/9 probes blocked (symlink file, symlink dir ancestor, `..`, CRLF, sorry/native_decide/choice/Classical.em/vacuous), 32/32 real proofs passed, 32/32 `decl_sha256` parity, fresh RC=0, active sandboxes=0. `src/oracle_lock_fs.py` static review: `O_DIRECTORY|O_NOFOLLOW` ancestor walk with `lstat`/`fstat` `st_dev/st_ino` parity, `O_EXCL|O_NOFOLLOW` atomic writes, FD cleanup in `finally` — no TOCTOU/FD-leak/error-swallowing found. MISMATCH: none.

AXIS 5 — Dual gate / cross-cloud / serving: FAIL on handoff, PASS on live gate. Receipt `preregistered_thresholds` == prereg (no post-hoc tuning). Independent re-derivation of all 5 XT-12 admit decisions from the 6 prereg thresholds matches exactly (2 benign admit=True, 3 adversarial admit=False with identical refusal codes); gauge drift `gl16_max_dual_gate_drift=0.0`, `o2_overlap_drift=0.0`; warp max `0.081638 ms < 5 ms`; `verify_gl_o2_gauge_invariance_stdlib()` returns `passed=True` with `gl2_dw_max_diff=0.0`, `o2_projector_max_diff=0.0`, overlap=1.0. MISMATCH: `compact_arm3_signed_cos=-0.479189`/`admit=False` for the benign handoff matrix contradicts live `+0.368177`/`admit=True`; no verifier parity check; handoff never consumed (P1-3). Serving gaps P2-6.

AXIS 6 — Verifier determinism / fail-closed / R5 / hygiene: PASS on primitives, gaps in scope. `strict_json_loads` verified: dup keys→JSON_DUP_KEY, NaN/Infinity→JSON_NON_FINITE, `1e400`→overflow, `1e-400`→underflow, `-0.0`→JSON_NEG_ZERO, CRLF→reject; `strict_json_eq(True,1)=False`, `strict_json_eq(1,1.0)=False`. `--skip-*` rc=1 confirmed. All 16 R5 controls genuinely call real functions (`all_caught=true`). Hygiene independently recomputed: 21 files, 11 .py, 57335 AST nodes, 0 bare asserts, 0 host leaks, 0 CRLF, 0 ELF — matches `STAGE1_VERDICT.json:183-192` exactly; no secrets/binary found. MISMATCH/gaps: R5_06 tautological (P2-5), `gate_verification_scope` overstatement (P2-7), unbound thresholds (P2-2), synthetic-only tests (P2-9).

=====================================================================
Bottom line
=====================================================================
Integrity, spend, statistics, Baseten sandbox, live XT-12 gate, strict-JSON guards, and hygiene all reconcile exactly and are honestly reported (including the two failed kill gates). However, the artifact FAILS because: (1) the advertised 13-gram contamination audit is dead code and real train/eval 13-gram overlap exists; (2) the Oracle-Lock statement-fidelity + forbidden-token gates can be bypassed to certify a module containing smuggled axioms as `CLEAN_ZERO_AXIOMS`; (3) the exported cross-cloud Truss handoff matrices are inconsistent with the live gate's benign-admit decisions and are never validated or consumed. These are genuine P1 gate/verification defects and unverified claims, so VERDICT: FAIL.

session_id: local-d8746d9507fd4844abd64ee555d4bcd748b0157090fd765da9641e15daf33a80
```
