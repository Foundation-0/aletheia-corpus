# Deep Excavation Report: `Foundation-0/wc-spec` PR `#4` (`analysis/r04-paired-proof-retention`)

> **Repository Privacy & Read-Only Hygiene:** Verified `Foundation-0/wc-spec` has `isPrivate: true` (`defaultBranchRef: main`). All inspection executed 100% read-only on GitHub and `$HOME/Projects/wc-spec` via an isolated temporary clone under `$HOME/.cache/aletheia-snaps/wc_spec_pr4/` (removed prior to completion: `SNAP_GONE=1`). Zero GPU usage (`CUDA_VISIBLE_DEVICES=""`), zero external non-ZDR calls, zero secrets emitted.

---

## 1. PR `#4` Metadata, Git Topology & CI Status

| Field | Exact Observed Value |
|---|---|
| **PR / Title** | `#4` — *Track gained and lost proofs at matched decoding budgets* |
| **State / Draft** | `OPEN` (`isDraft: false`), relates to Issue `#1` |
| **Author / Committer** | GitHub PR author: `43therean` (`aetherean`); commit author: `ahraz` (`ahrazzle`) + `Co-authored-by: Qualia <noreply@quadrillion.io>` |
| **Timestamps (UTC)** | Created & updated `2026-12-03T18:05:02Z` (commit `2026-12-03T18:03:30Z`) |
| **Head / Base** | `analysis/r04-paired-proof-retention` (`headRefOid: 3bb64c4b768a9159d5411b76d2ce097a7b0f58f2`) $\to$ `main` (`baseRefOid: a40404c493702337dd44b669596688ebe4283593`) |
| **Mergeability vs `main@a40404c49370`** | `mergeable: MERGEABLE`, `mergeStateStatus: CLEAN`, `git merge-base --is-ancestor main pr4` = `true` (clean fast-forward, `0` conflicts) |
| **Commits (`1`)** | `3bb64c4` — *Count matched proof gains and losses by decoding budget* |
| **Changed Files (`1`)** | `scripts/paired_round04_retention.py` (`ADDED`, `+58 / -0` lines, `2,469 B`, SHA-256 `5a5c992e61e5808c77d3def764b9e976b90511eb9d308a5add94f0e6dfaf58d5`) |
| **Reviews / Comments / CI** | `reviews: []`, `comments: []`, `statusCheckRollup: []` (`.github/` contains `ISSUE_TEMPLATE/` only, no GitHub Actions workflows) |

---

## 2. Algorithm Walkthrough & CPU Verification

### 2.1 Code Mechanics (`scripts/paired_round04_retention.py`, 58 lines)
- **Inputs (Read-Only):** Reads `experiments/round_03_gemma31b_stage3/results.json` (`old`) and `experiments/round_04_t2_recovery/results.json` (`new`); performs no proof generation, Lean execution, or model loading.
- **Pairing & Reconstruction (`paired_results()`):**
  1. Checks `old['benchmark'] == new['benchmark']` and `old['model_id'] == new['model_id']` (both `google/gemma-4-31B-it`, `seeds=[42, 1337, 2026]`, `tiers=['T1', 'T2', 'T3', 'T4']`, `total_theorems=120`, `fingerprint_sha256=5cf85359603e9b0c4ff648bf169b1ec78429d77228be28d417f79707568940a8`).
  2. Computes `per_cell, remainder = divmod(120, 3 * 4)` (`10`) and reconstructs expected task IDs `fresh_s{s}_{t}_{j:02d}` across `T1..T4` and `all`.
  3. Validates duplicate-free membership (`len(set(ids)) == len(ids)` and `passed[mode] <= population['all']`) for `pass1`, `pass4`, and `k2_repl`, then defines `passed['union'] = passed['pass4'] | passed['k2_repl']`.
  4. Asserts exact integer match against `headline` and `by_tier[tier]` for `pass1_passed`, `pass4_passed`, `pass_k2_repl_passed`, and `combined_pass4_or_k2_passed`.
  5. Emits `4 modes × 5 strata = 20` CSV rows (`mode,tier,n,r03,r04,retained,newly_solved,lost,neither,net`).

### 2.2 Independent CPU Replay & Repo Suite Results
Executed inside the isolated PR `#4` snapshot (`CUDA_VISIBLE_DEVICES="" nice -n 10`):
- **`3x -I` Bit-Identical Replay:** `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` on `scripts/paired_round04_retention.py` all produced identical `21`-line CSV output (`BIT_IDENTICAL=1`, SHA-256 `74506f60709484dcec2c99733e0c064b1a501f7811dccc96461caf6cec129ffe`), matching every cell of the PR `#4` body table.
- **Round 04 Verifier & Readiness:** `python3 -I -B experiments/round_04_t2_recovery/verify.py --test` passed (`121` R5 negative controls, `4` live R5 suites, `results.json` `34,879 B` `status=PASS`); `python3 -I -B scripts/check_submission_readiness.py --repo . --yaml simulated_submission/submission_ft_lean.yaml` passed (`93` files checked, `0` errors, `weights_in_git=0`).
- **Standalone Unit Test Scripts:** `tests/test_spec_v1.py`, `tests/test_spec_portal_harden.py`, `tests/test_round4_t2_recovery.py` (`5/5` tests), plus Torch-CPU `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` on `tests/test_spec_converge_v3.py` and `tests/test_spec_synth_v2.py` all returned `status=PASS` (note: running `pytest tests/` triggers `fixture 'p5a_ctx' not found` in `test_spec_synth_v2.py` because tests in `tests/` are standalone script runners rather than pytest fixture modules).
- **Aletheia Static Safety Check:** `aletheia audit-check scripts/paired_round04_retention.py --safety-scan --include-host-hygiene` passed (`0` findings, `0` bare asserts, `0` leaks).

---

## 3. Exact Paired Analysis, McNemar Significance & 20-Subfamily Decomposition

### 3.1 PR `#4` Matched Contingency Table + Paired McNemar & `R03 ∪ R04` Union Ceiling

| Mode | Stratum (`n`) | `R03` | `R04` | Retained (`A∩B`) | Gained (`B\A`) | Lost (`A\B`) | Neither | Net | `R03 ∪ R04` | Exact McNemar (`1s gain` / `2s`) |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---|
| **`pass1`** | `all` (`120`) | `40` | `38` | `26` | `12` | `14` | `68` | `-2` | `52/120` (`43.3%`) | `0.7214` / `0.8450` |
| `pass1` | `T1` (`30`) | `10` | `12` | `10` | `2` | `0` | `18` | `+2` | `12/30` | `0.2500` / `0.5000` |
| `pass1` | `T2` (`30`) | `0` | `3` | `0` | `3` | `0` | `27` | `+3` | `3/30` | `0.1250` / `0.2500` |
| `pass1` | `T3` (`30`) | `24` | `11` | `10` | `1` | **`14`** | `5` | `-13` | `25/30` | `0.99997` / **`0.000977`** |
| `pass1` | `T4` (`30`) | `6` | `12` | `6` | **`6`** | `0` | `18` | `+6` | `12/30` | **`0.01563`** / `0.03125` |
| **`pass4`** | `all` (`120`) | `44` | `51` | `32` | `19` | `12` | `57` | `+7` | `63/120` (`52.5%`) | `0.1405` / `0.2810` |
| `pass4` | `T2` (`30`) | `0` | `8` | `0` | **`8`** | `0` | `22` | `+8` | `8/30` | **`0.00391`** / `0.00781` |
| `pass4` | `T3` (`30`) | `24` | `16` | `14` | `2` | `10` | `4` | `-8` | `26/30` | `0.9968` / `0.03857` |
| `pass4` | `T4` (`30`) | `6` | `14` | `6` | **`8`** | `0` | `16` | `+8` | `14/30` | **`0.00391`** / `0.00781` |
| **`k2_repl`** | `all` (`120`) | `53` | `48` | `37` | `11` | `16` | `56` | `-5` | `64/120` (`53.3%`) | `0.8761` / `0.4421` |
| `k2_repl` | `T3` (`30`) | `24` | `12` | `10` | `2` | **`14`** | `4` | `-12` | `26/30` | `0.9997` / **`0.00418`** |
| **`union`** | `all` (`120`) | `55` | `60` | `43` | `17` | `12` | `48` | `+5` | **`72/120` (`60.0%`)** | `0.2291` / `0.4583` |
| `union` | `T1` (`30`) | `18` | `17` | `17` | `0` | `1` | `12` | `-1` | `18/30` | `1.0000` / `1.0000` |
| `union` | `T2` (`30`) | `1` | `9` | `0` | **`9`** | `1` | `20` | `+8` | `10/30` | **`0.01074`** / `0.02148` |
| `union` | `T3` (`30`) | `24` | `17` | `14` | `3` | **`10`** | `3` | `-7` | **`27/30`** | `0.9888` / `0.09229` |
| `union` | `T4` (`30`) | `12` | `17` | `12` | `5` | `0` | `13` | `+5` | `17/30` | `0.03125` / `0.06250` |

**Three High-Signal Findings Revealed by Paired Analysis:**
1. **Cancellation Masked Significant Tier Gains & Regressions:** R04's `REPORT.md` only checked unpaired Fisher on `T2 K=2` (`4 vs 1`, `p = 0.177`), missing that **`T2 pass@4` (`+8/-0`, McNemar `p_1s = 0.00391`)**, **`T4 pass@4` (`+8/-0`, `p_1s = 0.00391`)**, and **`T4 pass@1` (`+6/-0`, `p_1s = 0.01563`)** are genuine paired gains, while **`T3 pass@1` (`+1/-14`, `p_2s = 0.000977`)** and **`T3 k2_repl` (`+2/-14`, `p_2s = 0.00418`)** are severe paired regressions from cutting `T3` SFT exposure (`~360` est. in R03 $\to$ `144` logged in R04).
2. **`R03 stage3a_sft` (`42/120`) vs `R03 final` (`40/120`) Baseline Context:** R03's 3-step `OfflineGRPO` dropped `T1 pass@1` from `12` to `10` before `G6 HALT_GOODHART` triggered (`stage3a_sft.sft_only_diag_local_verified.pass1_passed = 42`, `T1=12`). R04's `sft_fallback` restored `T1 pass@1 = 12/30`, so R04's `pass@1` delta vs R03 final (`-2`) hides `+2` (`T1`), `+3` (`T2`), `+6` (`T4`), and `-13` (`T3`).
3. **Proven Floor of `72/120` (`60.0%`) in `R03 ∪ R04`:** Exactly **`72/120`** problems are already solved by either R03 or R04 (`43` retained + `17` newly solved + `12` lost: `T1=18`, `T2=10`, `T3=27`, `T4=17`). Retaining R03 `T3` while keeping R04 `T2`/`T4` puts `70+/120` within reach before unlocking any of the `48` `neither` tasks.

### 3.2 Exact 20-Subfamily Shift Breakdown & Accounting of the `48` Unsolved `Neither` Tasks
Joining `passed_task_ids` against `generate_multiseed_benchmark((42, 1337, 2026))` (`6` tasks per subfamily):
- **Saturated (`6/6` union in both R03 & R04, or gained to `6/6`):**
  - `T1/t1_mod_affine` (`p1: 6->6`, `union: 6->6`)
  - `T1/t1_div_linear` (`p1: 4->6(+2)`, `union: 6->6`)
  - `T3/t3_list_map_affine` (`p1: 6->6`, `union: 6->6`)
  - `T4/t4_upper_tri_subspace` (`p1: 6->6`, `union: 6->6`)
  - `T4/t4_shear_trace_conjugacy` (`p1: 0->6(+6)`, `p4: 0->6(+6)`, `k2: 6->6`, `union: 6->6`)
- **Partial Shifts & Regressions (`12` union losses, `17` union gains):**
  - `T1/t1_euclid_quot`: `p4: 2->1(+1/-2)`, `k2: 5->5(+1/-1)`, `union: 6->5(-1: fresh_s1337_T1_07)` (`neither=0`)
  - `T2/t2_int_quad_nonneg`: `p1: 0->1`, `p4: 0->3`, `k2: 0->2`, `union: 0->4(+4)` (`neither=2`)
  - `T2/t2_qrat_add_comm`: `p1: 0->2`, `p4: 0->5`, `k2: 0->2`, `union: 0->5(+5)` (`neither=1`)
  - `T2/t2_qrat_scale_mono`: `k2/union: 1->0(-1: fresh_s1337_T2_03)` (`neither=5`)
  - `T3/t3_acc_monotone_lb`: `p1: 0->1`, `p4: 0->2`, `k2: 0->2`, `union: 0->3(+3)` (`neither=3`)
  - `T3/t3_btree_map_sum`: `p1: 6->0(-6)`, `p4: 6->1(-5)`, `k2: 6->0(-6)`, `union: 6->1(-5)` (`neither=0`)
  - `T3/t3_fsm_mod_invariant`: `p1: 6->2(-4)`, `p4: 6->3(-3)`, `k2: 6->2(-4)`, `union: 6->3(-3)` (`neither=0`)
  - `T3/t3_list_wsum_append`: `p1: 6->2(-4)`, `p4: 6->4(-2)`, `k2: 6->2(-4)`, `union: 6->4(-2)` (`neither=0`)
  - `T4/t4_sym_bilinear_curl_zero`: `p4: 0->2`, `k2: 0->3`, `union: 0->5(+5)` (`neither=1`)
- **Completely Unsolved (`0/6` in BOTH R03 and R04 across ALL modes = `36` of `48` `neither` tasks):**
  - `T1/t1_quad_binomial` (`0/6`), `T1/t1_shifted_product` (`0/6`) — `12` tasks (`Nat.mul_add/Nat.mul_left_comm` polynomial expansion)
  - `T2/t2_int_weighted_amgm` (`0/6`), `T2/t2_qrat_wavg_lower` (`0/6`) — `12` tasks (`u-v` square nonnegativity + `QRat.wavg` `Int.natCast_*` `at h ⊢`)
  - `T4/t4_shear_det_invariant` (`0/6`), `T4/t4_cayley_hamilton_scaled` (`0/6`) — `12` tasks (`Int.add_mul/mul_left_comm` + `congr 1` component splits)
  - Total `neither = 36 + 5 + 3 + 2 + 1 + 1 = 48` (exact partition).

---

## 4. Bugs, Edge Cases, Axiom/Truncation/Leak Audit & Scope Gaps

1. **Five Hardening Gaps Caught via Fault-Injection on `scripts/paired_round04_retention.py`:**
   - **Bool-as-Int Trap (L48):** `len(eligible & passed[m]) != summary[col]` accepts `True`/`False` for `1`/`0` (`1 != True` is `False` in Python). Should enforce `type(summary[col]) is int`.
   - **Empty-String Type Trap (L41-44):** `passed_task_ids[mode] = ""` passes `len(set(ids)) == len(ids)` and `set(ids) <= population['all']`. Should require `isinstance(ids, list)` and `all(type(x) is str for x in ids)`.
   - **Missing Monotonicity Subset Checks:** Does not verify `passed['pass1'] <= passed['pass4']` (1 greedy inside 4 samples) or `passed['pass1'] <= passed['k2_repl']` (`K=2` only repairs failed Turn-1 greedy). Both hold in real R03/R04 (`p1<=p4=True`, `p1<=k2=True`), but swapped IDs evade detection.
   - **Unchecked `by_seed`, `by_subfamily`, & Canonical Fingerprint:** Neither `by_seed` (`42, 1337, 2026`, verified `ok=True` independently across all 6 `(round, seed)` pairs) nor R04 `by_subfamily` nor `benchmark['fingerprint_sha256'] == 5cf85359...` is checked against `generate_multiseed_benchmark`.
   - **Hardcoded Round Paths & Columns:** `ROUNDS` and `r03`/`r04` CSV columns are hardcoded, preventing CLI reuse (`--old`, `--new`) for Round 05; older R01/R02/R02b `results.json` lack `passed_task_ids`.
2. **Axiom Leaks, Truncation & Contamination Check:**
   - **Zero Benchmark Contamination:** All Stage-3 (`9,326` statements) and Stage-4 (`1,123` cleaned base + `1,112` sound synthetic tasks) artifacts pass `0` exact AST and `0` 13-gram overlap vs `fp=5cf85359603e9b0c4ff648bf169b1ec78429d77228be28d417f79707568940a8`.
   - **Zero Forbidden Axioms in R03/R04, Critical Round-05 Hazard:** R03 (`153/153`) and R04 (`138/138`) emitted zero `Classical.choice`/`sorryAx`, **but `EXP-P393-P395` proved `grind` leaks `Classical.choice` on `25/25` (`100%`) solved goals and bare `omega` silently leaks `Classical.propDecidable` on `6/12` goals containing conjunctions `P ∧ Q`** (cured `6/6` via `constructor <;> omega`).
   - **Riccati `768`-tok Truncation & Honest Scope:** Live R04 Riccati (`768`-tok) is marked invalid (`INVALID_TRUNCATION_ARTIFACT_PROMPT_EXCEEDS_768_TOKENS`) and already patched post-run to `2048` in `infra/modal_round4_t2_recovery.py` + `scripts/score_round4_t2_recovery.py`. PR `#4` accurately notes `1` training run per round, R04's `sft_fallback` (`steps=0`), `union` multi-attempt budget asymmetry, and persistent `G5`/`G9` failures.

---

## 5. SOP-19 Interposition & Round 05 Convergence Plan (`PR #4` $\times$ Round 05)

### 5.1 Turn-0 Domain-Stripped 7-Pillar Interposition & `SOP-22` Coupling
- **`portal_ingest_interpose.py` (`6/7` pillars hit):** `verification_swarm` (`eval_governance_efficiency`, `reward_hacking_robustness_stability` -> `track-s160`, `track-s168`), `architecture_silicon` (`fast_transform_fourier_hadamard`, `recurrent_loop_state_transport` -> `track-s164`, `track-s126`), `pure_math_formal` (`combinatorial_matroid_polytope`, `formal_lean_certificate`, `asymptotic_complexity_constructivity` -> `track-s204`, `track-s21h`), `historical_heritage` (`classical_exact_operators` -> `track-s138`, `Foundation-0/bayt-al-hikma`), `optimization_quantization` (`minimax_lp_chebyshev`, `asymptotic_crossover_finite_regime` -> `track-s77`), `bio_connectome` (`evolutionary_population_plasticity` -> `track-s102`); `physical_engineering` = N/A (zero physical kinematics in Pure-Init evaluation).
- **`forward_unlock_explorer.py --live-wave22`:** `623` paths (`126` D1, `497` D2, `476` verified bridges); top `U-5` unlock `D2:track:S173->track:S178->track:S177` (`EV/cost = 26317629/4400000 = 5.9813`, `SOP-16` anchor `Banu Musa / Al-Jazari`).

### 5.2 Exact Round 05 Integration Matrix (`PR #4` $\times$ Round 05 Breakthroughs)

| Round 05 Component | Source Path & Exact Symbols | Specific PR `#4` Lock Solved | Concrete Round 05 Integration Action |
|---|---|---|---|
| **PR `#4` Generalized Paired Monitor** | `scripts/paired_round04_retention.py` (`paired_results`) | Detects silent `T3` vs `T2`/`T4` cancellation (`-14` `T3` vs `+12` other) before sealed eval | Generalize with `--old/--new`, strict `type(x) is int`, `pass1 <= pass4`/`k2_repl`, `by_seed`/`subfamily`, and run on `val_seeds=[119,120]` + fresh disjoint validation tasks (`T3` floor gate `>= 24/30`) |
| **`Stage-4 QRat/T2/T3 Corpus`** | `scratch/wc_spec_stage4_corpus/` (`base_standalone_clean_sft.jsonl`: `1,123` kept [`T2=410, T3=331, QRat=14`]; `stage4_train_tasks.jsonl`: `1,112` sound [`T2=699, T3=413`]; `nebius_stage4_pipeline.py`; `verify_stage4_corpus.py`) | Targets all `48` `neither` tasks (`6` `0/6` subfamilies) + `10` lost `T3` union tasks (`<= 2048` tok, `0` AST/13-gram overlap vs `5cf85359...`) | Package `stage4_pack/` (`t2_gold`, `t3_gold`, `k2_repair_traces` + `base_standalone_clean_sft`), verify with `verify_stage4_corpus.py --live-lean`, and feed SFT + Phase-B online GRPO with balanced `T2`/`T3` weighting |
| **`EXP-P396` `CISPO` + `C_max < 0.80`** | `studies/p396_cispo_muon_exact/cispo_objective.py` (`CISPOConfig`, `cispo_torch_loss`, `apply_turn_quantile_penalties`, `PROTECTED_LEAN_TOKENS`) | Unblocks R03 `G6 HALT_GOODHART` (`step 3`, `ent=0.0`) & R04 `time_guard` (`0` GRPO steps) | Replace clipped PPO/GRPO surrogate in `infra/modal_round4_t2_recovery.py` Phase-B with `cispo_torch_loss` (`eps_low=eps_high=0.20`, `kl_beta=0.04`) + `apply_turn_quantile_penalties(c_max=0.50 < 0.80)` + masked `PROTECTED_LEAN_TOKENS` entropy floor (`>= 0.05`); run `32` focused `T2`/`T3`/`T4` online tasks so updates fit `$4.50` cap |
| **`EXP-P400` `G10_BBP` Early Stopping** | `studies/p400_beckmann_bbp_exact/bbp_early_stop.py` (`BBPGateConfig`, `BBPEarlyStoppingGate.update_from_singular_values`) | Solves R03 SFT over-sharpening (`149` steps -> `loss=0.0615`, `T2=0`) vs R04 undertraining (`80` steps -> `T3 -12`) | Log `torch.linalg.svdvals(delta_W)` on LoRA adapters every `5` steps into `BBPEarlyStoppingGate`; halt SFT at Marchenko-Pastur bulk reabsorption crossover (`should_stop`) rather than blind fixed step counts |
| **`EXP-P393-P395` Zero-Choice Lean Rules** | `studies/p393_p395_cgls_grind/REPORT.md` & `Spec.lean` | Prevents silent `Classical.choice` rejection under `P385` (`grind` `100%` tainted; bare `omega` leaks on `∧`) | Enforce `NO grind` and mandatory `constructor <;> omega` on conjunctions in `lean_prompts.py` (`PURE_INIT_TACTIC_CHEATSHEET_V2`) and Stage-4 Nebius/SFT/K=2 prompts; adopt co-timed/ABBA schedule if comparing A/B LoRA kernels |
| **`2048`-tok Riccati + `P382` + `P385` + `P390` + `G5`** | `src/wc_spec/{lean_prompts.py, anti_goodhart_gate.py, riccati_halt.py}`, `infra/modal_round4_t2_recovery.py` | Fixes R04 `INVALID_TRUNCATION_ARTIFACT` (`768 -> 2048`) and `G5` VRAM failure (`46.365 GB <= 50 GB`) | Keep `riccati_pool_max_length=2048` + `non_k1_prompt_truncated_tasks`, keep `P382` `check_graph_init_guard`, `P385` `audit_pure_init_zero_escape`, `P390` `AntiDoomTacticGuard` (`evaluate_repl_turns_guarded`), and revert `bs=12/4 -> bs=10/3` (`> 54 GB` free VRAM) |

---

## 6. Ranked `SOP-22` (`CS-31`) Forward Unlocks (`U-1..U-5`)

All `EV/cost` priorities use pure-$\mathbb{Q}$ (`Fraction`) Smith priority over falsifiable Stage-1 gates with explicit Law-5 domain obstructions:

1. **`U-1` (`COMPOSITIONAL_MULTIPLY`, `EV/cost = 18/5 = 3.60`):** **Generalized PR `#4` Paired Retention Gate $\circ$ `Stage-4` Stratified `T2`/`T3` Validation**
   - *Lock $\times$ Key:* R04 gained `+8` `T2`/`T4` while silently losing `14` `T3` greedy proofs (`net=-2` hid `26` swaps) $\times$ `--old/--new` paired `subfamily` + `by_seed` retention gate on disjoint validation (`val_seeds=[119,120]` + fresh tasks) paired with `Stage-4` `1,123` clean + `1,112` synthetic `T2`/`T3` corpus.
   - *Stage-1 Kill Gate:* Reject any Round-05 SFT/GRPO candidate whose paired disjoint-validation `T3` retention drops by `> 1` vs R03-level anchor or fails `0` AST/13-gram overlap vs `5cf85359...` (`3x -I` bit-identical).
   - *Law-5 Obstruction:* Equal validation pass counts do NOT imply identical solved subsets; unpaired Fisher understates paired McNemar (`p=0.177` vs `0.00391`).
2. **`U-4` (`DUAL_LOCK_KEY_UNLOCK`, `EV/cost = 13/4 = 3.25`):** **`EXP-P396` `CISPO` (`cispo_torch_loss`, `C_max < 0.80`) $\times$ `bs=10/3` Time-Budgeted Online GRPO**
   - *Lock $\times$ Key:* R03 `GRPO` hit `G6 HALT_GOODHART` at step 3 (`p_old("by")=0.86`, rare pivots killed in clip dead zone) and R04 hit `phase_b_skipped_reason="time_guard"` (`$3.7444/$4.50`) $\times$ `cispo_torch_loss` detached ratio + `32`-task focused online rollout (`~300s` gen) + `bs=10/3`.
   - *Stage-1 Kill Gate:* `cispo_objective.py` must pass `37/37` (`100%`) `aletheia mutate`, maintain `protected_token_entropy >= 0.05` across `>= 10` online GRPO steps with `zero_escape_violations == 0`, and stay `> 50 GB` free VRAM (`G5 PASS`).
   - *Law-5 Obstruction:* Standard GRPO clipping cannot upper-clip over-sharpened boilerplate (`p_old > 1/(1+b)`), while `C_max >= 0.80` breaks `R_lex` `1.0 > 0.20` verified-over-partial dominance.
3. **`U-3` (`CROSSOVER_HORIZON_NSTAR`, `EV/cost = 3/1 = 3.00`):** **`EXP-P400` `G10_BBP` Spectral Crossover (`BBPEarlyStoppingGate`) Replacing Fixed SFT Step Counts**
   - *Lock $\times$ Key:* Fixed `149` steps (`R03`) overfit `T2` (`0/30` `p@4`), while fixed `80` steps (`R04`) undertrained `T3` (`-12`) $\times$ `BBPEarlyStoppingGate.update_from_singular_values` tracking real `svdvals(delta_W)` bulk reabsorption (`N*` crossover between generalization peak `t_peak` and bulk inflation `t_stop`).
   - *Stage-1 Kill Gate:* Calibrate `arm_min_signal_fraction`/`stop_rel_drop` offline on saved R03 (`149`-step) vs R04 (`80`-step) `delta_W` spectra first; abort live hooking if `0/5` pure-MP null rejection fails or `r_BBP == 0` across all `L10..L59` LoRA layers.
   - *Law-5 Obstruction:* `EXP-P400` (`45.6x` val MSE gain) was validated on synthetic rank-3 matrices (`m=32, n=64`); real `31B` `Gemma-4` LoRA matrices may exhibit heavy-tailed Marchenko-Pastur shifts requiring `z_tw` calibration before autonomous halting.
4. **`U-2` (`PARAMETER_FREE_GENERALIZATION`, `EV/cost = 11/4 = 2.75`):** **`EXP-P393-P395` Zero-Choice `NO grind` + `constructor <;> omega` Normalization**
   - *Lock $\times$ Key:* Multi-component `T2`/`T4` `neither` subfamilies (`t2_qrat_wavg_lower 0/6`, `t4_cayley_hamilton_scaled 0/6`, `t1_quad_binomial 0/6`, `t1_shifted_product 0/6`) fail on `∧`/struct splits or `grind` temptation $\times$ explicit `constructor <;> omega` + left-numeral `Int.mul_assoc` rules in `PURE_INIT_TACTIC_CHEATSHEET_V2` & Stage-4 traces.
   - *Stage-1 Kill Gate:* Live Lean `4.36.0` + `P385` `audit_pure_init_zero_escape` on Stage-4 `K=2` & gold traces must yield `0` `Classical.choice` (`0` `grind`, `0` bare `∧`+`omega` leaks) and unlock `>= 3/6` on at least two `0/6` subfamilies in disjoint validation.
   - *Law-5 Obstruction:* `omega` on `P ∧ Q` hardcodes `Classical.propDecidable` rather than synthesizing constructive `Decidable`, and `Int.mul_comm` pushes constants right (`x * (x * 9)`), blinding `omega`.
5. **`U-5` (`RECURSIVE_DEPTH2_EXPANSION`, `EV/cost = 5/2 = 2.50`):** **Valid `2048`-tok `Riccati` $\to$ `P382`/`P390`-Guarded `K=2` Repair $\to$ `Stage-4` Targeted `Offline/Online` Replay**
   - *Lock $\times$ Key:* R04 `768`-tok Riccati truncated all prompts (`h_0 == h_1 == h_2`), blinding failure-mode routing (`36` `neither` tasks unreached) $\times$ `2048`-tok Riccati `[h_0, h_1, h_2]` (`non_k1_prompt_truncated_tasks == 0`) feeding `P382` `graph_init_guard` + `P390` `AntiDoomTacticGuard` + `Stage-4` `k2_repair_traces_sft`.
   - *Stage-1 Kill Gate:* `non_k1_prompt_truncated_tasks == 0` across all non-`k=1` tasks (`measurement_validity == "VALID"`), `0` false positives on `AntiDoomTacticGuard`, and positive measured `rho_hat` separation between rescued vs `CONTRACTION_GUARD_MAX_K` tasks.
   - *Law-5 Obstruction:* Prompt length `915–1,422` tok exceeds `768`, making `rho_hat == 0.0` an empty truncation artifact unless `max_length >= 2048` is enforced and verified per sequence.
