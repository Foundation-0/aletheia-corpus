# HALO `OrthTriad` Hotfix R2 Remediation Receipt (`halo-triad-hotfix-r2`)

- **Date (UTC):** `2026-12-05`
- **Directive:** `#6503` (`BRIEF_halo_triad_hotfix_r2.md`, remediating `verification/reports/AUDIT_HALO_ORTHTRIAD_R1_DEC05.md` `sha256:bbe66735`)
- **Invariants Honored:** `SOP-11b`, `SOP-20`, **`H4` STRICT ZERO CLAUDE**, **`$0.00` CPU/Lean only** (`0` live API calls, `0` Modal launches), `WEIGHTS=0`, `PYCACHE=0`, `.lake=0`, **`0` `chabi/*` secrets read/printed**, **`wc-showcase#1` strictly untouched**.
- **Closure Tally:** **`P0: 1/1` CLOSED | `P1: 9/9` CLOSED | `P2: 16/16` CLOSED**
- **Pushed Private Commits (`isPrivate=true`, `[PRE-AUDIT R2 / TEAM-OPEN]`):**
  1. **`Foundation-0/wc-spec`** (`feat/orthtriad-oracle-lock-38thm`): **`0b9d790f97299eee3c55d80b008c1c51f23ff5eb`** (`9e7342a..0b9d790`)
  2. **`Foundation-0/wc-opti`** (`feat/orthtriad-qsi-gate-p441`): **`ea47ba15439fcd0bccf029617ef66e4ce532055d`** (`14613ef..ea47ba1`)
  3. **Launch Plan:** `$HOME/Projects/expedition/scratch/HALO_ORTHTRIAD_LAUNCH_PLAN.md` (`sha256:1a212d5ea94be28a01973c81fcc836fa238ec5a87549983a048b2ff5f5ad52e5`)

---

## 1. Blocking Closure Matrix (`P0: 1/1` + `P1: 9/9`)

| ID | Target | Remediation & Verification |
| :--- | :--- | :--- |
| **`P0-1`** | `wc-opti/src/wc_opti/orthtriad_qsi_gate.py` (`ZoneAirlockGate`) | Iterative `#XX` PDF hex-name escape decoding (`max_passes=4`), offset-independent case-insensitive/NUL-stripped active PDF token scanning (`/JavaScript`, `/JS`, `/OpenAction`, `/AA`, `/Launch`, `/EmbeddedFile`, `/RichMedia`, `/XFA`, `/SubmitForm`, etc.), polyglot non-zero `%PDF-` rejection (`ERR_ZONE_B_PDF_POLYGLOT`), uninspected compressed stream rejection (`/FlateDecode`, `/ObjStm`, etc. -> `ERR_ZONE_B_UNINSPECTED_PDF_STREAM`), UTF-8/NFKC/hidden-Unicode scanning even on `%PDF-` inputs. Verified via `8` new `R5` exploit controls (`R5_P0_1_*`). |
| **`P1-1`** | `wc-opti/src/wc_opti/orthtriad_qsi_gate.py` (`exact_hill_sat`, `MultiChannelQSIConfig`) | Fixed `exact_hill_sat(x, K)` to `exact_div_floor(2 * K * x^2, K^2 + x^2)` matching Lean `MultiChannelQSIContraction.lean:387` (`hillSat_zero`, `hillSat_le_id`, `hillSat_self`, `hillSat_ge_of_ge`); aligned default `W`, `delta=(4,4,4,4)`, `k=(10,10,10,10)` (`rowSum<=8`, `D=14`, `rho_inf=4/7`, `min_slack=6`) + `MultiChannelQSIConfig.lean_t4_witness()` (`K=5`) bit-for-bit with `T4_concrete_d4_witnesses` (`Suite 3` parity test). |
| **`P1-2`** | `wc-opti/src/wc_opti/orthtriad_qsi_gate.py` (`_exact_q_student_t_sq_upper`, `DyadicTwoWayConfig`/`Gate`) | Replaced anti-conservative `z^2 * df / max(df-2, 1)` with exact-`Q` conservative Student-`t^2` quantile upper bound (`_EXACT_Q_STUDENT_T_SQ_TABLE_10000` ceiling-rounded over `df=3..30` across `11` `alpha_tail`s + unconditional closed-form integral tail inversion fallback `_exact_q_ln_upper`/`_exact_q_exp_upper`, `0` floats, `0` `ast.Div` across all `13` audited P440 symbols). Enforced `n_k >= 4` (`df >= 3`) fail-closed (`ERR_DYADIC_SMALL_DF`); verified against `scipy.stats.t.isf` (`min bound/true >= 1.0`) + `2` `R5` small-`df` controls. |
| **`P1-3`** | `wc-spec/src/wc_spec/eval/oracle_lock_p435_p438.py` | Removed strict line-start `^` anchoring on `axiom`, `opaque`, `partial`, `extern`, `attribute`, `export`, `include`, `variable`, `instance`, `import`, and decl scans over lexed `cleaned_src`. Verified via `R5_P1_3_open_in_axiom_bypass` (`open Nat in axiom evil : False`), `semicolon_opaque`, `open_in_partial`, and `open_in_import_lean`. |
| **`P1-4`** | `wc-opti/scripts/stage_halo_dec13_dryrun.py` | Replaced fail-open `if SIBLING_ORACLE_DIR.is_dir():` with unconditional fail-closed `ERR_LEAN_BUNDLE_MISSING` check on dir + `VerifyAxioms.lean` + all `7/7` pinned Lean bundle SHA-256 digests; gated `overall_pass` on `lean_38thm_bundle_verified is True`. Verified by unit test with missing dir. |
| **`P1-5`** | `wc-opti/src/wc_opti/__init__.py` | Converted eager imports to PEP 562 lazy `__getattr__` (binding sibling exports per submodule so `from wc_opti import attnres_eager, tiled_attnres` preserves callable export without module shadowing). Verified `wc_opti`, `wc_opti.orthtriad_qsi_gate`, `verify_orthtriad_runtime.py`, `stage_halo_dec13_dryrun.py`, `modal_halo_orthtriad_h200.py`, and `tests/test_orthtriad_qsi_gate.py` all pass on bare `/usr/bin/python3 -I -B` with `torch_loaded=False` (`0` GPU deps), and `test_opti_synth_v2.py` passes `5/5`. |
| **`P1-6`** | `orthtriad_qsi_gate.py`, `stage_meta_dec9_dryrun.py`, `stage_halo_dec13_dryrun.py`, `launch_meta_ft_orthtriad.py` | Replaced `\b` regex with NFKC + case-insensitive substring + collapsed non-alphanumeric `_contains_forbidden_claude()`. Hard-blocks `claude_3_5_sonnet`, `anthropic_v1`, `claude3`, fullwidth variants across all sites (`R5` verified). |
| **`P1-7`** | `wc-opti/src/wc_opti/orthtriad_qsi_gate.py` (`P441CascadeConfig.validate`) | Enforced every `policy_ids` element is a non-empty stripped `str` (`ERR_HALO_INVALID_POLICY_ID`) and every `inline_policies` element is a non-empty `Mapping` with non-empty `id`/`name` + >=1 substantive rule key (`ERR_HALO_INVALID_INLINE_POLICY`). Rejects `inline_policies=({},)`, `(None,)`, and `policy_ids=("", "pol_1")` (`R5` verified). |
| **`P1-8`** | `HALO_ORTHTRIAD_LAUNCH_PLAN.md`, `wc-spec/experiments/meta_sam31_firewall_scale/halo_ft_meta/*.yaml`, `wc-spec/scripts/launch_meta_ft_orthtriad.py`, `wc-opti/scripts/modal_halo_orthtriad_h200.py` | Fixed `--hard-cap-usd` -> `--max-budget-usd 28.0`, `probe-readonly` -> `probe`, `studies/` -> `experiments/` in all `3` ft-meta YAMLs; wired dedicated `launch_meta_ft_orthtriad.py` (Meta YAML airlock + `OrthTriadSafetyEngine` preflight) and `modal_halo_orthtriad_h200.py` (`HALO_OPT_ORTHTRIAD_QSI=1` `OptiFlags` + `OrthTriadSafetyEngine` + `P441` + `P440` + mandatory `--policy-ids` + 7-file Lean pin + Modal `@app.function(gpu="H200")`). Executed all `13/13` dry-run commands at `$0.00`. |
| **`P1-9`** | `HALO_ORTHTRIAD_LAUNCH_PLAN.md` §1, both experiment `README.md` & `INDEX.md` | Refreshed all §1 commit SHAs, counts (`27/27 R5`, `6/6` pytest on `wc-spec`; `9/9` suites, `44/44 R5`, `13/13` pytest on `wc-opti`), and `3x -I` file/payload SHA-256 digests matching disk receipts and `SHA256SUMS`. |

---

## 2. Non-Blocking Hardening Closures (`P2: 16/16`)

- **`P2-1`:** Updated `verify_orthtriad_oracle_lock.py` docstring to exact `27` R5 controls.
- **`P2-2`:** Aligned `orthtriad_qsi_gate.py` & `verify_orthtriad_runtime.py` docstrings to exact `11/600 = 1.83%` (`<= 2.5%`).
- **`P2-3`:** `_strict_parse_float` rejects `-0.0` (`ERR_JSON_NEGATIVE_ZERO`), catches true underflow (`1e-999`), and accepts `"0.00"`/`"0.0E0"`.
- **`P2-4`:** `evaluate_sequential_episode` increments `early_stops_safe` only on `stopped_early=True`, keeping final-checkpoint stops in `full_evals_completed` + `stopped_safe_total`.
- **`P2-5`:** `_pigeonhole_boot_bounds_q` computes exact integer ceiling for `hi_idx`.
- **`P2-6`:** `ExactTokenBucketLimiter` enforces strict `1.0s` sliding-window cap (`<= 5` events in every rolling `(t-1, t]` window), bounds `capacity <= max(1, rate)`, supports `rate < 1`, and re-checks `_clock_fn()` in a loop (`ERR_HALO_CLOCK_STALLED`).
- **`P2-7`:** `PacedWhiteCircleGate.evaluate_rollout` validates all args and checks `live_network` + budget BEFORE mutating stats/limiter; `.stats["effective_stretch_q"]` emits reduced exact-`Q` (`40/3`).
- **`P2-8`:** Added runtime `promo_budget_usd` spend accumulator (`est_event_cost_usd`, `ERR_HALO_BUDGET_CAP_EXCEEDED`, `R5` verified).
- **`P2-9`:** `step_qsi_bus(..., enforce_quench=False)` records `unquenched_ablation_steps` and voids `contraction_certified` in `audit_summary()`.
- **`P2-10`:** Added HMAC-SHA256 + registry authenticity to `ZoneAirlockGate.assert_zone_a_ingress` and `AirlockClearedToken` (`issue_airlock_cleared_token`), rejecting self-consistent forged hashes (`R5` verified).
- **`P2-11`:** Added NFKC normalization + Hangul fillers (`U+115F`, `U+1160`, `U+3164`, `U+FFA0`) + full invisible/bidi set to `_scan_text_hidden_unicode`.
- **`P2-12`:** Implemented strict-ancestor `O_DIRECTORY|O_NOFOLLOW` file opens across `oracle_lock_p435_p438.py`, `orthtriad_qsi_gate.py`, `stage_meta_dec9_dryrun.py`, `stage_halo_dec13_dryrun.py`; added ancestor non-symlink + `chabi/` non-writable dir checks (`lstat` only); eliminated TOCTOU `read_text()` in `stage_meta_dec9_dryrun.py`; instantiated real `OrthTriadSafetyEngine` + verified 7-file Lean G4 digests in `stage_meta_dec9_dryrun.py`; sanitized error messages (`exc.strerror` only).
- **`P2-13`:** `compute_detreduce_qsafe` fails closed (`ERR_G5_QSAFE_OVERFLOW`) when `q_raw < -60`; `check_g5` verifies overflow bound for both `q_safe >= 0` and `q_safe < 0`.
- **`P2-14`:** `check_g4_spec_jail` rejects path traversal keys (`ERR_P435_G4_PATH_TRAVERSAL`); `check_g3` requires `VerifyAxioms.lean` to import every bundle module and declare `0` local defs/theorems.
- **`P2-15`:** Removed vestigial `(hD : D ≤ D)` / `have _ := hD` from `MultiChannelQSIContraction.lean:gershgorin_row_geom`.
- **`P2-16`:** Suite 3 in `verify_orthtriad_runtime.py` executes full `16 x 5 = 80` `(permutation, split_k)` runs (`total_runs=80`, `unique_digests=1`).

---

## 3. Re-Verification Matrix (`$0.00` CPU / Lean `4.36.0`)

| Repo / Target | Check | Result & Exact Digest |
| :--- | :--- | :--- |
| **`wc-spec`** | Isolated `lake build` (`0` warn) + `4/4` `leanchecker --fresh RC=0` + `VerifyAxioms.lean` (`38/38 []`) + `verify_orthtriad_oracle_lock.py --check` (`3x -I` on `/usr/bin/python3`) | **PASS bit-exact** `66b4f02bdbc98e7678aebc7db5f389db9da8f9e4f5a662043c8be41385d58e10` == `STAGE1_VERDICT.json` (`payload_sha256: 8106d5ed2e2bd78df772515e479250fd35a7936f7350cd6bea6bc40997608e44`; **`27/27` R5**) |
| **`wc-spec`** | `verify_orthtriad_oracle_lock.py --static-only` (`3x -I` on `/usr/bin/python3`) | **PASS bit-exact** `61784df4d889348cb980830507f1666e70dbb467010820ff065c57b4539453c9` (`payload_sha256: 8739a3c5b516317c1ef26107b2896df1eceee5b94a2cd6deb84e8c3db23b0b0f`) |
| **`wc-spec`** | `stage_meta_dec9_dryrun.py --dry-run` (`3x -I` on `/usr/bin/python3`) | **PASS bit-exact** `801333571a8a5c0c618f06df3631ac96eaf46dcd4389f4d56b022ffddfa52c4c` == `results/STAGE_DRYRUN_META_DEC9.json` |
| **`wc-spec`** | `SHA256SUMS` (`10/10 OK`), `pytest tests/test_orthtriad_oracle_lock.py` (`6/6`), `aletheia audit-check --lean-audit --safety-scan --include-host-hygiene --strict-ancestors` | **PASS** (`4/4` Lean files, `0` findings/leaks/asserts/CRLF/pycache/`.lake`) |
| **`wc-opti`** | `verify_orthtriad_runtime.py` (`3x -I` pure stdlib `/usr/bin/python3`, `0` `torch`) | **PASS bit-exact** `640c580d78c02026afdec18966cee8b14f249a1b8e58413652cfdce7f6fe2786` == `STAGE1_VERDICT.json` (`payload_sha256: a23c932cb6584208ff21faaf0505961644f15fa09363bd75c25bc6cfe3fc387c`; **`9/9` suites, `44/44` R5, `13` exact-`Q` symbols `0` floats/`Div`/asserts**) |
| **`wc-opti`** | `stage_halo_dec13_dryrun.py --dry-run` (`3x -I` pure stdlib `/usr/bin/python3`) | **PASS bit-exact** `261896bb06c0542f0ee495fd7b4769a9cd2046483937c916c032d0266e704408` == `results/STAGE_DRYRUN_HALO_DEC13.json` (`payload_sha256: 39cd0f04108548a72e2c0572e57ead396d2717ae816d02fa8b02e7f0c403a156`, `7/7` sibling Lean verified) |
| **`wc-opti`** | `modal_halo_orthtriad_h200.py --dry-run` (`3x -I` across `smoke-1h`, `flagship1-8h`, `coentry2-3h`) | **PASS bit-exact** (`7aa33005...`, `61f61f66...`, `6e881f96...`) |
| **`wc-opti`** | `SHA256SUMS` (`3/3 OK`), pure-stdlib unittest (`13/13`), venv pytest (`13/13` + `5/5` `test_opti_synth_v2.py`), `11/11` per-file + dir `aletheia audit-check` | **PASS** (`torch_loaded=False`, `0` findings/leaks/asserts/CRLF/pycache) |
| **Launch Plan** | All `13/13` dry-run commands in `HALO_ORTHTRIAD_LAUNCH_PLAN.md` (`stage_meta`, `firewall_bench --offline --max-budget-usd 28.0`, `3x launch_meta_ft`, `stage_halo`, `verify_orthtriad_oracle_lock`, `halo_client selftest/check-perms/probe --help`, `3x modal_halo_orthtriad_h200`) + `audit-check` | **PASS** (`13/13` `$0.00` dry-run commands `RC=0`; plan `sha256:1a212d5ea94be28a01973c81fcc836fa238ec5a87549983a048b2ff5f5ad52e5`, `audit-check PASS`) |
