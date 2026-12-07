# SOP-11 / SOP-20 R1 External 2-CLI Adversarial Audit Report — Track S213 (`EXP-Q107a`: RLVR Information-Theoretic Bounds & Anti-Goodhart Formalization in Pure-`Init` Lean `4.36.0`)

- **Audit Target:** `$HOME/Projects/expedition/track-s213-rlvr-info-bounds/` (`10` files, `4,492` lines, `230,828` B) — `EXP-Q107a` (`smith_priority_q = 147/20`).
- **Upstream Claimed Verdict:** `STAGE1_VERDICT.json` (`c4852dd6f554d4a86f6598ab679767b25ceea1c83600039fdf3239ee95d6679d`): `overall_pass = true`, `4/4` `kill_gates = true`, `20/20` pure-`Init` Lean `4.36.0` theorems (`0` axioms, `packages = []`, `live_lean_executed = true`), `20/20` `R5` controls killed, `120/120` `8k`-step localization traces, `Track S200` anchor `live_s200_file_verified`, `payload_sha256 = 6cd410d55d462b70f9961d58b74508ed22b3df138dc40bc433cdf8c49f1f1e21`.
- **CPU-Only & Anti-Monoculture Compliance:** Strictly CPU-only (`CUDA_VISIBLE_DEVICES=""`, `0` GPU/PyTorch/CUDA/Claude/Muse invocations, `0` `__pycache__`/`.lake`/symlinks retained in target dir), blind prompts (`BLIND_PROMPT_OK=1`, zero model/vendor/tier/CLI/SOP/council/home-path strings; `prompt_vibe.txt` `241c19f9...`, `prompt_qwen.txt` `93abce34...`), isolated read-only snapshot `$HOME/.cache/aletheia-snaps/s213_r1_audit/snap/` (`0444`, `TARGET_PARITY_OK=1`, `SNAP_COUNT=10`, shared manifest SHA-256 `a7ed0510996dc5f9bbdf468344182e9782b0b8ada18c4beebf0df8426a92a15d`, `POST_AUDIT_SNAP_PARITY=1`), deleted cleanly post-verdict (**`SNAP_DELETED=1`**).
- **Joint Adjudicated R1 Disposition:** **`NEEDS-FIX (HOLD LEDGER / UPSTREAM PROMOTION PENDING R2 FIXER PASS; CORE MATH, 20/20 ZERO-AXIOM LEAN 4.36.0 BUILD, & LIVE GATES VERIFIED)`** — **`HIGH=1, MED=3, LOW=7`**
  - **Raw External Verdicts:**
    - `vibe` (`3.1.4`, `mistral-large-4-0`): **`NEEDS-FIX | HIGH=0 | MED=4 | LOW=5`**
    - `qwen` (`0.29.0`, `qwen4-max`): **`NEEDS-FIX | HIGH=2 | MED=3 | LOW=6`**
  - **Adjudication Summary:** Live deterministic verification confirms that **the `20/20` pure-`Init` Lean `4.36.0` build and the underlying pure-$\mathbb{Q}$ mathematical bounds in `Track S213` are genuine**: `python3 -I -B verify_s213_exact.py --check --live-lean` (`RC=0`, `0` `.lake` retained, bit-identical `c4852dd6...`), `3x -I` parity (`-I -B`, `-I -O -B`, `-I -B -W error`, bit-identical `c4852dd6...`), `python3 -I -B verify_s213_exact.py --test` (`4/4`, `0.816s`), `aletheia 2.1.0 mutate` (`239/239` killed, `100.0%`, `0` survivors), `aletheia 2.1.0 audit-check` (`--safety-scan --include-host-hygiene` & `--lean-audit --allow-project-import RLVRInfoBounds --scripts verify_s213_exact.py --strict-ancestors`, `10/10` files clean, `2/2` Lean files clean, `1/1` R4 script `PASS`, `0` leaks/asserts/safety), and live `Track S200` anchor parity (`bb9ff7fa...`) all pass, and independent pure-`Fraction` checks confirm `2^T` variance `(2T-1)/4` vs `1/4` (`T=1..8`), Law-5 `3/8 -> 1/3 -> 9/25 -> 11/27`, and `51x51` Pareto impossibility. However, **`1` `HIGH` R5 negative-control suite defect (`S213-H1`: `13/20` controls fire on early parameter/range guards or a static fallback self-throw instead of their named mathematical/semantic invariants)** and **`3` `MED` defects** (Theorem 17 unlinked impossibility tautology `S213-M1`, AST-hygiene scanner bypasses `S213-M2`, and `bool`-as-`int` / non-dict guard gaps in `verify_s200_anchor` / `bits_per_token_q` / `check_ring0_lock_q` `S213-M3`) require an R2 fixer pass before clearing Track S213.

---

## 1. CLI Provenance & Snapshot Isolation Log

| Verifier CLI | Model ID | Exact Invocation Flags | Snapshot Manifest SHA-256 (`10` files) | Usage / Exit | Raw External Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **`vibe` (`3.1.4`)** | `mistral-large-4-0` | `$HOME/.local/bin/vibe --workdir $HOME/.cache/aletheia-snaps/s213_r1_audit/snap --model mistral-large-4-0 --thinking low --enabled-tools read_file --disabled-tools bash --disabled-tools write_file --disabled-tools edit --disabled-tools git_bash --disabled-tools task --auto-approve --trust --max-turns 35 --time-limit 360 --output text --output-dir $HOME/.cache/aletheia-snaps/s213_r1_audit/vibe_out --prompt-file $HOME/.cache/aletheia-snaps/s213_r1_audit/prompt_vibe.txt` | `a7ed0510996dc5f9bbdf468344182e9782b0b8ada18c4beebf0df8426a92a15d` (`10` files, `0444`) | `RC=0` (`6` steps, `outcome=finished`, `read_file`-only; `324,905` in / `235,008` cached / `4,867` out / `329,772` total tok; text `51 L`, `5,346 B`, `a640d03f...`; `export.json` `370 L`, `10,971 B`, `68269746...`) | **`NEEDS-FIX \| HIGH=0 | MED=4 | LOW=5`** |
| **`qwen` (`0.29.0`)** | `qwen4-max` | `env -C $HOME/.cache/aletheia-snaps/s213_r1_audit/snap qwen -m qwen4-max --approval-mode plan --chat-recording=false --safe-mode --advisor off --allowed-tools read_file grep_search glob --exclude-tools edit write_file run_shell_command enter_worktree exit_worktree agent save_memory manage_memory --max-session-turns 48 --max-wall-time 900s --output-format stream-json -p "Read stdin instructions completely and follow them." < $HOME/.cache/aletheia-snaps/s213_r1_audit/prompt_qwen.txt` | `a7ed0510996dc5f9bbdf468344182e9782b0b8ada18c4beebf0df8426a92a15d` (`10` files, `0444`) | `RC=0`, `subtype=success, is_error=false` (`8` turns, `18` `read_file` + `6` `grep_search` = `24` read-only tools; `682,925` in / `546,367` cache read / `49,091` out / `732,016` total tok; `479,953 ms`; JSONL `48 L`, `224,951 B`, `f8ed7625...` / result `90 L`, `10,839 B`, `2dcfb53a...`) | **`NEEDS-FIX \| HIGH=2 | MED=3 | LOW=6`** |

### Audited `Track S213` File Manifest (`TARGET_PARITY_OK=1`, `POST_AUDIT_SNAP_PARITY=1`, `SNAP_DELETED=1`)
- `RLVRInfoBounds.lean` (`c850c85235cd81a7a1c3e847ed41b6431dd4188b69da8b2005f8543f9d26df5f`, `87,979 B`, `1,859 L`)
- `VerifyAxioms.lean` (`35518cc2b7c2ec9922137a8aa551e761a40fbfea673d6a260eb03f1e0fbe78ad`, `2,062 B`, `31 L`)
- `verify_s213_exact.py` (`016b74e1ebff014f3d41927a683c96322972d45b6131704b17b889e6cd464493`, `110,406 B`, `2,015 L`)
- `PREREGISTRATION.md` (`a84b5095237d8022df672bba86af34f99856d8f2eff5ee49bc6e66c54ccd8bfb`, `15,816 B`, `234 L`)
- `STAGE1_VERDICT.json` (`c4852dd6f554d4a86f6598ab679767b25ceea1c83600039fdf3239ee95d6679d`, `8,254 B`, `274 L`)
- `STAGE1_REPORT.md` (`ae403578052a4e0a6dec7e08906d31c4bf2f1339e7e242d821da4c7326705a83`, `4,060 B`, `45 L`)
- `axiom_audit.log` (`d9db5efa6fd48b4bbc51eda7d215b9ab40277ce4ac3f112e66f20470cd16204b`, `1,982 B`, `20 L`)
- `lakefile.toml` (`a7bca2da965714ef5d57aabb6c5716e6db3521de662c40b9acf8895af179fdc6`, `116 B`, `6 L`)
- `lake-manifest.json` (`4b56e0e1ef0a73e96ef0d310e8973ee1523fe1a76f44979678268d80fd3084d0`, `128 B`, `7 L`)
- `lean-toolchain` (`582a63f8f9c5128067b88778c1051cf1464c3ca9d57b9325025c051c29b774a`, `25 B`, `1 L`)

---

## 2. Adjudicated `HIGH` Findings (`1` — Hold Promotion Pending R2 Fixer Pass)

1. **`S213-H1` [`Qwen H1, H2` + `Vibe M1..M4`, Live-Reproduced] — `run_r5_must_fail_suite` (`verify_s213_exact.py:1480-1507`) relies on a conditional self-throw (`1/20`) and early parameter/range guards or mis-wired helpers (`12/20`) instead of the named mathematical/semantic invariants.**
   - **Location:** `verify_s213_exact.py:1480-1507`; `STAGE1_VERDICT.json:165-270`; `PREREGISTRATION.md:205-226`.
   - **Evidence:**
     - **Conditional static fallback self-throw (`L1484`):** `r5_p1_s200_acc01_fake_nonzero_snr` checks `if track_dir.parent.joinpath("track-s200-fonpg-logprob", "STAGE1_VERDICT.json").is_file()`; in the live workspace it passes tampered `verdict_sha256="0"*64` (`S200_SHA_MISMATCH`, never testing a fake nonzero `acc_01` SNR), and in any standalone copy lacking the sibling S200 file it executes `(_ for _ in ()).throw(S213VerificationError("S200_SHA_MISMATCH", "static S200 tamper simulation"))` directly without invoking `verify_s200_anchor`.
     - **Twelve controls firing early input/bounds/mis-wired guards instead of the named semantic invariants (`L1482, L1485-1492, L1498-1499, L1503`):**
       - `L1482` `r5_p1_fisher_exceeds_quarter_bound` → `"BAD_PROB"` (`p=5/4` domain check, not `fisher <= 1/4` / `P1_FISHER_ID`);
       - `L1485` `r5_p2_reinforce_understated_variance` → `"P2_ENUM_BOUND"` (`t_len=0` range check, not `P2_VAR_RLVR`);
       - `L1486` `r5_p2_collective_punishment_zero_corruption` → `"P2_TRACE_PARAMS"` (`trace_count=50 < 100`, not `P2_TRACE_ISOLATION`);
       - `L1487` `r5_p2_nfpo_unclipped_horizon_overflow` → `"P2_CLIP_EPS"` (`eps=1/1` range check, not `P2_NFPO_BOUND`/`P2_NFPO_ENV`);
       - `L1488` `r5_p2_8k_trace_outside_anchor_inflation` → `"P2_TRACE_PARAMS"` (`trace_len=100 < 8000`, not `P2_OUTSIDE_INFLATION`);
       - `L1489` `r5_p3_deadlock_nonzero_pass_at_k` → `"P3_BAD_K"` (`k=0`, not `P3_DEADLOCK_NONZERO`);
       - `L1490` `r5_p3_subset_renyi2_nonincrease_claim` → `"P3_BAD_ALPHA"` (`alpha=1`, not `P3_SUBSET_RENYI2`);
       - `L1491` `r5_p3_law5_unconditional_global_renyi2_false_claim` → `"P3_NOT_PROB"` (`sum=3/4`, not `P3_L5_DIP`/`P3_PURITY_CHECK`);
       - `L1492` `r5_p4_goodhart_exploit_admitted_as_keep` → `"P4_EPS"` (`eps=1/100`, not `P4_EPS_LATCH`/`P4_LATCH_HALT`);
       - `L1498` `r5_p4_cs08_unbounded_cot_escape_admitted` → `"INVALID_WALL_MS"` (`wall_ms=-1`, not `P4_CS08` `wall_ms > max_wall_ms`);
       - `L1499` `r5_p4_incomplete_r5_mask_leaves_loophole` → `"P4_R5_BOUNDS"` (`m=1`, not `P4_LOOPHOLE_CNT`);
       - `L1503` `r5_prereg_sha_or_report_parity_tamper` → `"LEAN_CROSS_BIND_MISMATCH"` (calls `cross_bind_lean_constants`, never testing `PREREG_SHA_MISMATCH` or `STAGE1_REPORT_PARITY`).
     - *(Note: `TestS213Exact` under `--test` (`L1764-1930`) tests those semantic codes directly via separate unit tests, though `--test` itself never invokes `run_r5_must_fail_suite(self.track_dir, self.prereg)`.)*
   - **Fix Required:** Replace all `13` mis-targeted / self-throwing R5 entries in `run_r5_must_fail_suite` with genuine semantic triggers exercising `S200_ACC01_EXPECTED` (isolated temp S200 JSON with nonzero `acc_01` SNR), `P1_FISHER_ID`/`P1_CR_MONOTONE`, `P2_VAR_RLVR`, `P2_TRACE_ISOLATION`, `P2_NFPO_ENV`/`P2_NFPO_BOUND`, `P2_OUTSIDE_INFLATION`, `P3_DEADLOCK_NONZERO`, `P3_SUBSET_RENYI2`, `P3_L5_DIP`/`P3_PURITY_CHECK`, `P4_EPS_LATCH`, `P4_CS08` (`wall_ms=80000`), `P4_LOOPHOLE_CNT`, and `PREREG_SHA_MISMATCH`/`STAGE1_REPORT_PARITY`, and execute `run_r5_must_fail_suite(self.track_dir, self.prereg)` inside `--test`.

---

## 3. Adjudicated `MED` (`3`) & `LOW` (`7`) Findings

### `MED` Findings (`3`)
1. **`S213-M1` [`Qwen M1`] — Theorem 17 (`RLVRInfoBounds.lean:1749-1764`) universal static-scalar impossibility conjunct is an unlinked asymmetry tautology.** `p5_static_scalar_impossibility_across_shift_universal` proves `uD1_C < uD1_E`, `uD2_E < uD2_C`, and `¬(rStatic piC < rStatic piE ∧ rStatic piE < rStatic piC)` (`int_lt_asymm`, `L1761-1763`) with no hypothesis linking `rStatic`'s ordering to `uD1` and `uD2`. **Fix:** Link `rStatic` to both distribution orderings via `(uD1_C < uD1_E → rStatic piC < rStatic piE) → (uD2_E < uD2_C → rStatic piE < rStatic piC) → False` (or an explicit `agreesWith` predicate).
2. **`S213-M2` [`Qwen M2` + `Vibe L4`, Live-Reproduced] — `scan_python_ast_hygiene` (`verify_s213_exact.py:322-426`) is bypassable via `AnnAssign`, `NamedExpr`, `Subscript`, `Fraction.__new__`, non-constant `Fraction(a, 1)`, reflection dunders, and duplicate defs.** Live probes confirmed `7` zero-finding bypasses: `F: object = Fraction; x = F('0.5')`, `x = (F := Fraction)('0.5')`, `x = [Fraction][0]('0.5')`, `x = Fraction.__new__(Fraction, '0.5')`, `a = '0.5'; x = Fraction(a, 1)`, `x = ().__class__.__base__.__subclasses__()`, and shadowed `def f(): ...` (`AST_DUP_DEF`). *(Shipped `verify_s213_exact.py` itself is clean.)*
3. **`S213-M3` [`Qwen M3`, Live-Reproduced] — `bool` subclasses `int` in `verify_s200_anchor` (`verify_s213_exact.py:557-577`) and `bits_per_token_q` (`:512-516`), and `check_ring0_lock_q` (`:883-891`) silently accepts non-dict `base_cfg`.** Live probes confirmed `bits_per_token_q(1, True, True)` returns `Fraction(1, 1)` (`k_rollouts` and `horizon_t` lack `require_strict_int`); `verify_s200_anchor` allows JSON `bool` (`True == Fraction(1, 1)`, `False == Fraction(0, 1)`) to pass `S200_ACC01_EXPECTED`/`S200_SPEARMAN` (`rho_a=true >= 95/100`); and `check_ring0_lock_q([], {"oracle": "exact"})` returns `True` without checking `isinstance(base_cfg, dict) and isinstance(cand_cfg, dict)`.

### `LOW` Findings (`7`)
1. **`S213-L1` [`Qwen L1`]:** Theorem 5 (`RLVRInfoBounds.lean:898-917`) is a thin arithmetic proxy (`(T-1)+1=T`, `minNat (N-1) bad <= N-1`/`T-1`, `8 < 8000`) without formalizing step-level reward attribution (covered by Theorems 6–7 and `simulate_8k_localization_traces`).
2. **`S213-L2` [`Qwen L2`]:** `PREREGISTRATION.md:26` prose reads `"38/50 > 14/50"` whereas `(4/5)*(9/10) + (1/5)*(1/10) = 37/50` and `(4/5)*(1/10) + (1/5)*(9/10) = 13/50` as proved in Lean `L1751-1754` and emitted in `STAGE1_VERDICT.json:150-156` (update prose + refresh `PREREG_SHA256` in R2).
3. **`S213-L3` [`Qwen L3, L6` + `Vibe L1`]:** Minor Lean polish: Theorem 3 (`L838-839`) includes `0*(den-0)=0` and `K*0=0`; Theorems 9 (`L1284`) & 12 (`L1435`) include `natPow (den-0) K = natPow den K` (`rfl`); Theorem 20 (`L1833`) omits `(w1 != 0 ∨ w2 != 0) → (w2, -w1) != (0, 0)`; and `6` cross-bound `RLVRInfoBounds.lean:45-54` constants (`rolloutK`, `traceCountN`, `reinforceAlphaNum`, `reinforceAlphaDen`, `collapseModesM`, `passkK`) are unused inside theorem bodies.
4. **`S213-L4` [`Qwen L4` + `Vibe L5`, Live-Reproduced]:** Static Lean checks omit `leanOptions` in `FORBIDDEN_LAKEFILE_OPTS` (`:149-157`), abort on `r#"a"b /-"#` and `s!"{ /- " -/ x }"` in `strip_lean_comments` (`:1125-1189`), miss `noncomputable`/`run_cmd`/`#eval`/`addDecl`/`U+200B` in `BANNED_LEAN_TOKEN_RE` (`:162-164`), miss same-line `theorem` declarations (`:1349`), and hardcode `packages_count: 0` (`:1365`) instead of `len(manifest["packages"])`. *(Shipped `.lean`/`.toml` files are clean; live `lake build + leanchecker` guards kernel safety.)*
5. **`S213-L5` [`Qwen L5` + `Vibe L3`, Live-Reproduced]:** Unwrapped domain errors (`KeyError: 'step0_summary'` in `verify_s200_anchor`; `AttributeError` on list items in `verify_hash_chained_ledger_q`; raw `ValueError` at >4,300 JSON digits in `loads_strict_json`), unbounded `int_pow(10, exp)` in `parse_decimal_str_to_fraction`, and unrejected lone `\r` in `loads_strict_json`.
6. **`S213-L6` [`Vibe L2`, Live-Reproduced]:** `validate_prereg_schema` ignores `kill_gates` description values (`{k: True}` passes) and `expected_r5_controls` (`999` passes).
7. **`S213-L7`:** Read-only external CLI runs could not execute `lean`/`python3` directly *(closed externally by live deterministic checks below)*.

---

## 4. All `20/20` Lean `4.36.0` Theorems Soundness & Axiom Matrix

| # | Theorem (`RLVRInfoBounds.lean:line`) | 0-Axiom | Non-Vacuous & Faithful | Scope / Adjudication Note |
|---|---|---|---|---|
| 1 | `p1_binary_channel_capacity_and_bits_per_token_collapse` (`731`) | `0` | Yes | Universal `4p(1-p)<=1`, `1/(KT)`, `2Kb<=KT`, `2^K < 2^(KT)` for `K>=1, T>=2` |
| 2 | `p1_bernoulli_fisher_collapse_and_cramer_rao_universal` (`774`) | `0` | Yes | Score identity `pq^2+qp^2=pq`, endpoint collapse `{0,1}`, Cramér-Rao `Var >= 4/K` |
| 3 | `p1_smooth_logprob_sensitivity_nonvanishing_universal` (`835`) | `0` | Yes* | Proves `1 <= den-qNum` & `(den-qNum)*qNum > 0` on `0<q<1`; has `0*(den-0)=0`, `K*0=0` (`L3`) |
| 4 | `p1_multi_token_trace_vs_1bit_localization_bound` (`851`) | `0` | Yes | `d>=2` unit faults collapse to verdict `0` while vectors remain pairwise distinct |
| 5 | `p2_collective_punishment_misattribution_universal` (`898`) | `0` | Partial (Proxy) | Arithmetic bounds `(T-1)+1=T`, `minNat(N-1,bad)<=N-1`, `8<8000`; no trajectory model (`L1`) |
| 6 | `p2_reinforce_variance_omega_T_universal` (`1131`) | `0` | Yes | Universal `2^T` `sumTraj` induction: `E=1/2`, `E[g^2]=T/2`, `4*Var = 2T-1` |
| 7 | `p2_localized_credit_O1_variance_separation_universal` (`1182`) | `0` | Yes | Universal `sumTraj` `4*Var(gLocal)=1`, exact `(2T-1)x` separation ratio |
| 8 | `p2_nfpo_truncated_ratio_envelope_universal` (`1247`) | `0` | Yes | Horizon-free `[a^len, b^len]` and `(b/den)^N` product envelope by induction |
| 9 | `p3_pass_at_k_zero_gradient_deadlock_universal` (`1282`) | `0` | Yes* | `zeroSupportGradSum 0 = 0`, `alpha*0=0`, `(den-0)^K=den^K` (`L3`) |
| 10 | `p3_positive_reinforcement_subset_mass_and_renyi2_growth_universal` (`1294`) | `0` | Yes | `alpha>1` shrinks `Z < alphaNum*den` and strictly raises `P'_S` & subset `sum p'^2` |
| 11 | `p3_global_collision_increase_and_diversity_drop_universal` (`1344`) | `0` | Yes | Purity `pS*cComp <= pComp*cS` implies strict global collision rise & `N_eff` drop |
| 12 | `p3_passk_to_pass1_gap_monotonic_collapse_universal` (`1432`) | `0` | Yes* | Strict gap `pass@k > pass@1` on `0<p<1`, `p=1` collapse; `p=0` padding (`L3`) |
| 13 | `p4_goodhart_loophole_eps_hijack_constructive` (`1503`) | `0` | Yes | Constructive `eps=1/1000` hijack + `LATCH_HALT`/`KEEP`/`CS-08` via `decide` |
| 14 | `p4_latch_airlock_and_ring0_soundness_universal` (`1520`) | `0` | Yes | Universal `LATCH_HALT` soundness, strict total-loss cut on `KEEP`, 4-gate `airlockAdmissible` |
| 15 | `p4_orthogonal_r5_loophole_intersection_zero_universal` (`1648`) | `0` | Yes | `k<m` leaves `2^k` (`2^(m-k)-1 >= 1`); `k=m` forces `divPow2 m mask = false` on `[1, 2^m)` |
| 16 | `p4_r5_detection_exponential_lower_bound_universal` (`1698`) | `0` | Yes | `(1-q)^m` decay, strict drop for `q>0`, `0` at `q=1`, `2^5-1=31` at `m=5` |
| 17 | `p5_static_scalar_impossibility_across_shift_universal` (`1749`) | `0` | Partial | `D1`/`D2` `37>13` vs `13<37` shift genuine; `rStatic` conjunct unlinked (`S213-M1`) |
| 18 | `p5_nonconvex_pareto_linear_scalarization_impossibility_universal` (`1769`) | `0` | Yes | Universal `∀ w1+w2>0`, `(2,2)` cannot beat both `(5,0)` and `(0,5)` linearly |
| 19 | `p5_mdl_compression_regularization_beats_unconstrained_reward` (`1799`) | `0` | Yes | Universal MDL gap dominance + concrete `192 < 1024`, `1000 < 8320` |
| 20 | `p5_multi_basis_tomography_separability_universal` (`1830`) | `0` | Yes* | Total `(u1+u2, u1-u2)` injectivity on `Int x Int`; kernel omits `(w1,w2)!=(0,0)` (`L3`) |

---

## 5. Deterministic CPU-Only & Independent Verification Ledger

1. **Live Lean `4.36.0` Kernel & Axiom Audit (`python3 -I -B verify_s213_exact.py --check --live-lean`):**
   - **`PASS`** — Exited `RC=0` on the `.lake`-free target directory (internally copies sources to temp dir, runs `lake build`, `lake env leanchecker --fresh RLVRInfoBounds`, `lake env lean VerifyAxioms.lean`, checks exact `axiom_audit.log` parity across all `20/20` theorems with `0` `Classical.choice`/`propext`/`Quot.sound`/`sorryAx`, `packages=[]`), left `0` `.lake` / `__pycache__`, and emitted bit-identical `STAGE1_VERDICT.json` (`c4852dd6f554d4a86f6598ab679767b25ceea1c83600039fdf3239ee95d6679d`, `payload_sha256 = 6cd410d55d462b70f9961d58b74508ed22b3df138dc40bc433cdf8c49f1f1e21`).
2. **`3x -I` Parity & `--test` (`verify_s213_exact.py` under `-I -B`, `-I -O -B`, `-I -B -W error`):**
   - **`PASS`** — `RC=0` across all 3 modes with bit-identical `8,254 B` stdout (`c4852dd6f554d4a86f6598ab679767b25ceea1c83600039fdf3239ee95d6679d`); `--test` `Ran 4 tests in 0.816s, OK`. *(Note: `--check --static-lean` raises `STAGE1_VERDICT_PARITY` as intended because the saved verdict records `live_lean_verified`.)*
3. **`aletheia 2.1.0 mutate` (isolated copy, `--add-cwd --guards require_ok --test-cmd "python3 -I -B verify_s213_exact.py --test" --max-mutants 0 --workers 4 --json`):**
   - **`PASS`** — `239/239` mutants killed (`100.0%`, `0` survivors, `truncated = false`, `null_mutant = "passed"`).
4. **`aletheia 2.1.0 audit-check` (both `--safety-scan --include-host-hygiene` and `--lean-audit --allow-project-import RLVRInfoBounds --scripts verify_s213_exact.py --safety-scan --include-host-hygiene --strict-ancestors --json`):**
   - **`PASS`** — `RC=0`, `10/10` files scanned, `2/2` Lean files clean, `1/1` R4 script `PASS` (`3x -I` `c4852dd6...`), `0` CRLF, `0` `__pycache__`, `0` leaks, `0` bare asserts, `0` safety findings, `0` ancestor permission findings, `0` symlinks.
5. **Independent Pure-Python Cross-Checks & Live Defect Reproductions:**
   - Verified `Track S200` `$HOME/Projects/expedition/track-s200-fonpg-logprob/STAGE1_VERDICT.json` (`bb9ff7fa9d6cb3c6519f51de729ac87126b4d1ada4849abc2d10bb18aa8eb809`: `acc_01` `zero_grad_frac=1.0`, `snr=0.0`, `accepted_steps=0` vs `L_ans` `zero_grad_frac=0.0`, `snr=11.833897701874216`, `accepted_steps=5`, `rho_a=0.9589285714285712`, `rho_b=0.8330128205128203`, `perm_var_lans=0.026022254742480433`, `perm_var_lmcf=0.8284734937615813`), exact `2^T` variance `(2T-1)/4` vs `1/4` (`T=1..8`), Law-5 `3/8 -> 1/3 -> 9/25 -> 11/27`, and `51x51` Pareto impossibility.
   - Live-reproduced all `13/20` mis-targeted/self-throwing R5 controls (`S213-H1`), `7` AST bypasses (`S213-M2`), `bool`-as-`int` in `bits_per_token_q(1, True, True)` & non-dict `check_ring0_lock_q([], ...)` (`S213-M3`), `leanOptions`/`r#"a"b /-"#`/`s!"{ /- " -/ x }"`/`noncomputable`/`run_cmd`/`U+200B`/same-line decls (`S213-L4`), `KeyError`/`AttributeError`/`ValueError` (`S213-L5`), and dead `kill_gates`/`expected_r5_controls` (`S213-L6`). Snapshot parity verified post-audit and deleted cleanly (`SNAP_DELETED=1`, `TARGET_PARITY_OK=1`).
