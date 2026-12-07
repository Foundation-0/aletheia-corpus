# Blinded Multi-Architecture External Audit Report — Wave A (`wc-opti@3f64fa78` & `wc-spec@502ee6d4`)

- **Targets:**
  - `Foundation-0/wc-opti@3f64fa7840f952bc76e24c0481797badb3af58b8` (`isPrivate=true` verified via `gh repo view`, parent `6ae8e0f10e4b`, `56` Wave A files, `62,393` lines, `2,735,784 B`, manifest SHA-256 `93bd4ac7c179fa435e5a8dbe435d18ceb53854d961799f7a54f5af2c5e0552f2`)
  - `Foundation-0/wc-spec@502ee6d485a217c4780b7b500727233e732af4dd` (`isPrivate=true` verified via `gh repo view`, parent `3e388b45fdca`, `40` Wave A files, `11,593` lines, `725,907 B`, manifest SHA-256 `8577c1a325f613cead5483531eb54700fb50701773bbf26c49bc9463055788f5`)
- **Governance & Guardrails:** `SOP-11` / `SOP-11b` blinded cross-architecture verification, **strict `H4` NO-CLAUDE rule** (`0` Claude models/CLIs anywhere — wave contains RLVR, quantization, and inference kernels), CPU-only (`CUDA_VISIBLE_DEVICES=""`, `0` local GPU), `WEIGHTS=0`, `PYTHONDONTWRITEBYTECODE=1`, read-only on target repositories (`0` writes, `0` pushes).
- **Timestamp (UTC):** `2026-12-04T20:38Z`
- **Overall Verdict:** **`FAIL`** (**`P0: 2 | P1: 11 | P2: 18`** — **HOLD `[BLINDED PASS]` promotion**; keep `[PRE-AUDIT / TEAM-OPEN]` status until verified `P0` and `P1` items are remediated).
  - **What IS Verified Sound:** All `4` Lean `4.36.0` packages (`UniversalJerkConservation`, `QuasimetricHolonomy`, `Sop12ZeroDrop`, `Law2bTransformRescue`) compile cleanly (`lake build`), pass `leanchecker --fresh RC=0`, contain **zero `Classical.choice`**, **zero `sorry`/`admit`/`axiom`/`native_decide`/`funext`/`grind`**, and match `VerifyAxioms.lean` 1:1 (`22/22` literal `[]` in governance + `1 [] + 7 [propext, Quot.sound]` in `UniversalJerk` + `1 [] + 1 [propext] + 23 [propext, Quot.sound]` in `QuasimetricHolonomy`). Core Gate-0 `DetReduce-Core` Fix A `pow2` + `Q_safe` reduction math, Apollo TSD Part-1 exact-`Fraction` (`0`-float) proofs, pre-rescue S5 `0.420x` blind run, `7/7` `SHA256SUMS` self-consistency, and `0` `license: null` code reuse are sound.
  - **Why `FAIL` (Blocking Defects Verified Directly on Disk):**
    1. **`[P0-1]` (`wc-spec`) Broken Documented Lean Verification Command:** `dec04_formal_governance_lean/README.md:16-17` passes `--live-lean --self-test` together, while `verify_sop12_formal.py:607-610` and `verify_law2b_formal.py:644-647` short-circuit `if args.self_test: out = run_self_test()`, silently discarding `--live-lean` and skipping `verify_study()`, exiting `0` without reading or building any `.lean` file.
    2. **`[P0-2]` (`wc-opti`) Blind-Holdout Leakage / Post-Hoc Winner Selection & Misattribution in Grand Convergence `S5` (`0.388x`):** `probe_grand_convergence_fusion.py:2411-2457` evaluates all `5` Law-2b Kempf-Ness arms across BOTH `primary_0_4` and `blind_10_14`, and `GRAND_CONVERGENCE_FUSION.md:131,133-145` selects `SharedMoE (lr=0.008)` + `5_PostTrainPrePTQ_KN_lr008` after inspecting `10..14` — where `3_InitPrePTQ_KN` won `primary_0_4` (`0.5844` vs `0.6206`), and on `blind_10_14`, `2_NoKN_Control` (`0.388038`) actually achieves a slightly lower GMean than `5_PostTrainPrePTQ_KN` (`0.388434`), proving the `0.420x -> 0.388x` drop came from `SharedMoE`, not `PostTrain-KN`.
    3. **`[P1]` Blockers (`11` verified):** Rubber-stamp verifiers (`verify_harmonic_gauge_e8.py`, `verify_grand_convergence_s5.py` covering `2/8` JSONs, `verify_inverse_psychophysics.py` 6-threshold + naive `re.sub(r"/-.*?-/", ...)`, name-only Lean auditors), tautological `batch_ab[0:1]` Fix-A unit test in `test_dec04_detreduce_gate0.py:106-117`, missing `math.isfinite` & `-60` clamp bound gaps in `probe_detreduce_gate0.py` + bigint `probe_fp4_cayley_bent4.py`, unshipped `$HOME/Projects/...` data dependency in `probe_l20_wm_dnu.py:635`, Module-5 synthetic leakage (`sym = -(dist ** 0.6)`, `beta=0.60` vs `0.55`, `20.6x` cherry-pick vs `0.0032` Arm 1) + missing `(1,1)/(1,20)/(30,30)` numbers + stale `19 thm / 266 LOC / 7615a810` expedition doc + unverified `/tmp` data & CLT `z_chi2` in Inverse Psychophysics, `4/5` stale report-vs-manifest probe SHAs + missing `BIO_LOCOMOTION_CAVE.md` ablation arms (`Only_Tail/Morph/Strouhal/Riblet`) + `JERK_ANISO_PROBE.md` `v1` `0..4` inspection + `WILD_EVO_TOURNAMENT.md` unimplemented JSON parity + spec-only `M4-Lite` Airlock & premature `"PASS GO sm_120a"` hardware wording + broken `file://$HOME/...` scratch links.

---

## 1. Blinded Multi-Architecture Provenance & Snapshot Isolation

- **Snapshot Isolation:** Extracted all `96` newly pushed Wave A files (`56` `wc-opti` + `40` `wc-spec`) directly from `git show` at the exact pinned commit SHAs into `$HOME/.cache/aletheia-snaps/wave_a_audit/r1/` (zero `.git/`, zero `.lake/`, zero `__pycache__/`), locked read-only (`chmod -R a-w`) prior to launching external CLIs, partitioned cleanly into `4` balanced tracks (`T1..T4`) with `<=480L` explicit slice guides.
- **Strict Prompt Blindness (`BLIND_CLEAN=1`):** Every prompt (`PROMPT_T1..T4.md`) passed `aletheia audit-check --safety-scan --include-host-hygiene` (`PASS`, `0` findings) and grep scan for model/vendor/tier/CLI names (`0` hits).
- **3-Architecture External Convergence (`0` Claude per `H4`, `$0` flat-rate CLI routing):**
  - Track 1 (`T1`): Lean `4.36.0` Packages + Formal Governance + Inverse Psychophysics
  - Track 2 (`T2`): `DetReduce-Core` Gate 0 + `HALO` RLVR Cure & Apollo `DetReduce-TSD`
  - Track 3 (`T3`): Harmonic Gauge `E8+H64` + Grand Convergence `S5` Core Fusion & Universal Jerk + `INDEX.md`
  - Track 4 (`T4`): 4-Kingdom Bio-Evo Probes + Anisotropic Jerk + `SHA256SUMS` Cross-Audit

| Track | External CLI / Model (`0` Claude) | Flags / Sandbox (`ext_worker_run.py --read-only`) | Prompt SHA-256 (`BLIND_CLEAN=1`) | Status / Elapsed / Homing | Log SHA-256 (Archived in `BLIND_AUDIT_WAVE_A_CRITIQUES.md`) | Auditor Verdict (`P0\|P1\|P2`) |
|---|---|---|---|---|---|---|
| `T1` | `vibe` / `mistral-large-4-0` | `--thinking low --enabled-tools read_file --timeout 360` | `c0246ab3359c6511...` | `rc=0`, `65.1s`, `CONVERGING (0.13)` | `8375084ec616a4dc...` (`394,465 B`) | `CONDITIONAL_PASS` (`0\|3\|2`) |
| `T1` | `hermes` / `tencent/hy4` | `HERMES_IGNORE_RULES=1 --timeout 900` | `c0246ab3359c6511...` | `rc=0`, `603.1s`, `UNCERTAIN (0.55)` | `6fe9adf9fb420aec...` (`14,835 B`) | **`FAIL`** (`1\|6\|7`) |
| `T1` | `qwen` / `qwen4-max` | `--approval-mode plan --safe-mode --timeout 1200` *(note: initial `900s` run `rc=55`)* | `c0246ab3359c6511...` | `rc=0`, `585.2s`, `ORBITING (0.21)` | `615d46edf5790916...` (`293,831 B`) | `CONDITIONAL_PASS` (`0\|10\|20`) |
| `T2` | `vibe` / `mistral-large-4-0` | `--thinking low --enabled-tools read_file --timeout 360` | `320da5874f39fcab...` | `rc=0`, `120.6s`, `CONVERGING (0.13)` | `296e27edaae8f03c...` (`492,053 B`) | `CONDITIONAL_PASS` (`0\|0\|3`) |
| `T2` | `hermes` / `tencent/hy4` | `HERMES_IGNORE_RULES=1 --timeout 900` | `320da5874f39fcab...` | `rc=0`, `796.1s`, `CONVERGING (0.16)` | `eb6346e0029178b5...` (`14,095 B`) | `CONDITIONAL_PASS` (`0\|7\|9`) |
| `T2` | `qwen` / `qwen4-max` | `--approval-mode plan --safe-mode --timeout 900` | `320da5874f39fcab...` | `rc=0`, `815.7s`, `ORBITING (0.22)` | `0c072f44b6839698...` (`254,076 B`) | `CONDITIONAL_PASS` (`0\|3\|8`) |
| `T3` | `vibe` / `mistral-large-4-0` | `--thinking low --enabled-tools read_file --timeout 360` | `b27af2d9439c07b6...` | `rc=0`, `169.2s`, `CONVERGING (0.13)` | `e1ce2a30e256dd75...` (`707,066 B`) | `CONDITIONAL_PASS` (`0\|2\|3`) |
| `T3` | `hermes` / `tencent/hy4` | `HERMES_IGNORE_RULES=1 --timeout 900` | `b27af2d9439c07b6...` | `rc=0`, `429.1s`, `CONVERGING (0.14)` | `caba8af3b4016757...` (`14,418 B`) | **`FAIL`** (`1\|5\|8`) |
| `T3` | `qwen` / `qwen4-max` | `--approval-mode plan --safe-mode --timeout 900` | `b27af2d9439c07b6...` | `rc=0`, `721.4s`, `UNCERTAIN (0.31)` | `e00c5c22cce3dafc...` (`318,743 B`) | `CONDITIONAL_PASS` (`0\|4\|14`) |
| `T4` | `vibe` / `mistral-large-4-0` | `--thinking low --enabled-tools read_file --timeout 360` | `cd2e93c8210f204b...` | `rc=0`, `123.2s`, `CONVERGING (0.14)` | `02448fc19e62230f...` (`753,505 B`) | `CONDITIONAL_PASS` (`0\|1\|3`) |
| `T4` | `hermes` / `tencent/hy4` | `HERMES_IGNORE_RULES=1 --timeout 900` | `cd2e93c8210f204b...` | `rc=0`, `593.9s`, `ORBITING (0.28)` | `eeeab13ef2e5a1f6...` (`12,498 B`) | `CONDITIONAL_PASS` (`1\|7\|5`) |
| `T4` | `qwen` / `qwen4-max` | `--approval-mode plan --safe-mode --timeout 1200` *(note: initial `900s` run `rc=55`)* | `cd2e93c8210f204b...` | `rc=0`, `412.4s`, `ORBITING (0.28)` | `4503db1cb61e9934...` (`191,169 B`) | **`FAIL`** (`1\|3\|7`)* |

*\*Note on external false positives filtered via direct disk verification:* `QWEN_T4_1200`'s `P0` on `grand_fusion_law2b_rescue_results.json:633` resulted from reading lines `1-180` and `550-708` (`primary_0_4`), missing lines `181-549` (`blind_10_14` `0.38843381488597606` and `"deterministic_sha256": "2a42e4cc..."` at `L354`); `QWEN_T3` #4 / `QWEN_T1` #9 on `wc-opti/lean/lakefile.toml` reflected the Wave A diff snapshot excluding prior-commit `OptiEquiv.lean`, `VerifyAxioms.lean`, `lean-toolchain`, and `lake-manifest.json` (verified present and building cleanly in `$HOME/Projects/wc-opti/lean/`). Full raw external outputs are archived in `$HOME/Projects/expedition/scratch/BLIND_AUDIT_WAVE_A_CRITIQUES.md` (`sha256: f64a518e5ea15f0cd715e600a5a34617807ef594c3b339212a843e3b7d9fb152`).

---

## 2. Independent Deterministic Verification Receipts (CPU-Only)

### 2.1 Live Lean `4.36.0` Compilation, `#print axioms`, & `leanchecker --fresh` (Isolated Temp Copy, Cleaned Post-Run)

| Package | `lake build` | `leanchecker --fresh` | Live `#print axioms` Profile (`0` `Classical.choice`, `0` `sorryAx`) | Study Parity vs `$HOME/Projects/expedition/studies/` |
|---|---|---|---|---|
| `wc-opti/lean` (`OptiEquiv` + `UniversalJerkConservation` + `VerifyUniversalJerkAxioms`) | **PASS (`13` jobs)** | `OptiEquiv` `RC=0`, `UniversalJerkConservation` `RC=0`, `VerifyUniversalJerkAxioms` `RC=0` | `UniversalJerk`: `1 []` (`c1Kink_jerk_pos`) + `7 [propext, Quot.sound]` (`8/8` matched) | Byte-identical to `studies/universal_jerk_conservation_lean/` (`1eb06403...`) |
| `wc-spec/.../dec04_inverse_psychophysics/lean` (`QuasimetricHolonomy`) | **PASS (`7` jobs)** | `QuasimetricHolonomy` `RC=0`, `VerifyAxioms` `RC=0` | `1 []` (`listSum_zero`) + `1 [propext]` (`listSum_mul_left`) + `23 [propext, Quot.sound]` (`25/25` matched) | Byte-identical to `studies/quasimetric_holonomy_lean/` (`888410dc...`) |
| `wc-spec/.../universal_jerk_conservation` | **PASS (`7` jobs)** | `UniversalJerkConservation` `RC=0`, `VerifyAxioms` `RC=0` | `1 []` + `7 [propext, Quot.sound]` (`8/8` matched) | Byte-identical (`1eb06403...`) |
| `wc-spec/.../sop12_zero_drop` (`Sop12ZeroDrop`) | **PASS (`4` jobs)** | `Sop12ZeroDrop` `RC=0` | **`11/11` literal `[]`** (`verify_sop12_formal.py --live-lean` `passed=true`) | Comment/docstring policy-tag sanitized vs `studies/aletheia_sop12_formal/` (`a53e7d34...`) |
| `wc-spec/.../law2b_transform_rescue` (`Law2bTransformRescue`) | **PASS (`4` jobs)** | `Law2bTransformRescue` `RC=0` | **`11/11` literal `[]`** (`verify_law2b_formal.py --live-lean` `passed=true`) | Comment/docstring policy-tag sanitized vs `studies/aletheia_law2b_formal/` (`1f23e61b...`) |

### 2.2 `3x -I` Parity (`-I -B`, `-I -O -B`, `-I -B -W error`), `audit-check`, `SHA256SUMS`, & Readiness

- **`3x -I` Execution (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1`, single-thread BLAS, `$HOME/.venvs/aletheia-gpu/bin/python3`):**
  - `wc-opti/experiments/dec04_detreduce_gate0/test_dec04_detreduce_gate0.py`: **PASS (`3/3` BIT-IDENTICAL)** (`540 B`, `sha256[:16] = b96ae0690a4bdc15`)
  - `wc-opti/experiments/dec04_grand_convergence_s5/verify_grand_convergence_s5.py`: **PASS (`3/3` BIT-IDENTICAL)** (`1,485 B`, `sha256[:16] = 0e2bcd223a7e347b`)
  - `wc-opti/experiments/dec04_harmonic_gauge_e8/verify_harmonic_gauge_e8.py`: **PASS (`3/3` BIT-IDENTICAL)** (`585 B`, `sha256[:16] = c8c973e25700c5dc`, internal `payload_sha256 = 21923580a8ede11f...`)
  - `wc-opti/experiments/dec04_halo_rlvr_apollo_tsd/verify_apollo_rl_dynamics.py` & `wc-spec/experiments/dec04_halo_rlvr_cure/verify_apollo_rl_dynamics.py`: **`3/3 RC=0`, RAW STDOUT DIVERGES UNDER `-O` (`588a45308a397026` vs `1aabf96a22b6e60b`)** because `"env": {"python_optimize": 0 vs 1}` is printed inside stdout JSON (`9,577 B`); excluding `"env"`, canonical payload matches (`canonical_payload_sha256 = a3bcd24dcee42ac6...`).
  - `wc-spec/experiments/dec04_inverse_psychophysics/verify_inverse_psychophysics.py`: **PASS (`3/3` BIT-IDENTICAL)** (`528 B`, `sha256[:16] = a1946106da2559b2`)
  - `wc-spec/experiments/dec04_formal_governance_lean/sop12_zero_drop/verify_sop12_formal.py --self-test`: **PASS (`3/3` BIT-IDENTICAL)** (`214 B`, `sha256[:16] = 0cd3f1b10e517145`)
  - `wc-spec/experiments/dec04_formal_governance_lean/law2b_transform_rescue/verify_law2b_formal.py --self-test`: **PASS (`3/3` BIT-IDENTICAL)** (`230 B`, `sha256[:16] = bef98a3d6fbd2895`)
- **`aletheia audit-check --safety-scan --include-host-hygiene` (`+ --lean-audit` + `--allow-project-import` on Lean targets):** **`10/10` snapshot targets `PASS`** (`rc=0`, `0` safety findings, `0` leaks, `0` bare `assert`s, `0` lean findings).
- **Manifest, JSON, & Repo Hygiene Checks:** `7/7` `SHA256SUMS` files verified **`100% OK`** (`9/9`, `25/25`, `4/4`, `10/10`, `16/16`, `10/10`, `10/10`), `0` symlinks, `0` `NaN`/`Infinity` tokens in JSON (`json.loads(..., parse_constant=...)` clean across all JSONs), `check_submission_readiness.py` **`PASS`** (`wc-opti`: `330` files, `12,318,632 B`, `errors=0`; `wc-spec`: `334` files, `52,868,202 B`, `weights_in_git=0`, `errors=0`), `0` `__pycache__` / `0` `.lake/` dirs in both repos.

---

## 3. Verified Audit Findings (`P0: 2 | P1: 11 | P2: 18`)

### `[P0]` Critical Blockers (`2`)

1. **`P0-1` — Documented Lean Governance Verification Command Silently Short-Circuits Live Lean Replay (`wc-spec`):**
   - **Location:** `wc-spec/experiments/dec04_formal_governance_lean/README.md:16-17`; `sop12_zero_drop/verify_sop12_formal.py:607-610`; `law2b_transform_rescue/verify_law2b_formal.py:644-647`
   - **Verified Evidence:** `README.md:16-17` under `## Local Live Lean 4.36.0 Verification` instructs running `verify_sop12_formal.py --live-lean --self-test` and `verify_law2b_formal.py --live-lean --self-test`. Both scripts implement `if args.self_test: out = run_self_test() else: out = verify_study(..., live_lean=bool(args.live_lean))`, so passing both flags silently drops `--live-lean` and skips `verify_study()`, exiting `0` without reading `.lean` files or running `lake build` / `leanchecker`. *(Caught by `hermes` T1 & `qwen` T1.)*
   - **Remediation:** Make `--self-test` and `--live-lean` additive (always run `verify_study()` unless `--self-test-only` is specified), or separate the two documented commands in `README.md:16-17`.

2. **`P0-2` — Blind-Holdout Leakage / Post-Hoc Winner Selection & Misattribution in Grand Convergence `S5` (`0.388x`) (`wc-opti`):**
   - **Location:** `wc-opti/experiments/dec04_grand_convergence_s5/probe_grand_convergence_fusion.py:2411-2457`; `GRAND_CONVERGENCE_FUSION.md:5,131,133-145`; `README.md:7,10`; `wc-opti/experiments/INDEX.md:15`
   - **Verified Evidence:** `run_law2b_rescue_suite` executes all `5` Law-2b Kempf-Ness arms across `[0,1,2,3,4,10,11,12,13,14]`, and `GRAND_CONVERGENCE_FUSION.md:131,133-145` documents switching from `PerExpert` (`lr=0.015`) to `SharedMoE` (`lr=0.008`) and selecting `5_PostTrainPrePTQ_KN_lr008` after evaluating BOTH `0..4` and `10..14`. Direct inspection of `grand_fusion_law2b_rescue_results.json` confirms that on `primary_0_4`, `3_InitPrePTQ_KN_lr008` is `#1` (`gmean=0.584385`, `macro=0.143194`) while `5_PostTrainPrePTQ_KN_lr008` is `#4` (`gmean=0.620587`); and on `blind_10_14`, **`2_NoKN_Control_lr008` (`gmean=0.388038`) is lower than `5_PostTrainPrePTQ_KN_lr008` (`0.388434`)** (identical `macro=0.144417389`). Thus the `0.420x -> 0.388x` reduction came from `SharedMoE lr=0.008`, not `PostTrain-KN`, and `10..14` is post-selection rather than an untouched blind holdout (`README.md:7`, `INDEX.md:15`). *(Caught by `hermes` T3 & `qwen` T3.)*
   - **Remediation:** Pre-specify `SharedMoE` + boundary `PostTrain-KN` using `seed=99` / `0..4` only, evaluate once on a genuinely fresh holdout seed block (`15..19`), relabel current `0.388x` as post-selection / 10-seed evaluation, and attribute `0.420x -> 0.388x` to `SharedMoE` while attributing `dPTQ4` / `rot` gains to `PostTrain-KN`.

---

### `[P1]` Significant Defects (`11`)

1. **`P1-1` — Shallow / Rubber-Stamp Verifiers (`wc-opti` & `wc-spec`):**
   - `wc-opti/experiments/dec04_harmonic_gauge_e8/verify_harmonic_gauge_e8.py:44-62`: Only checks `ast.parse`, bare-assert count, `"/home/"`, `json.loads`, and `len(per_seed)==5` / `len(meta.seeds)==5`; performs zero checks on `mol_geom_oracle_results.json` / `aesthetic_net_shape_results.json` contents or any harmonic-gauge numeric invariant, and does not compare `json_sha256` against `SHA256SUMS`. *(All 3 T3 auditors.)*
   - `wc-opti/experiments/dec04_grand_convergence_s5/verify_grand_convergence_s5.py:24-33,57-102`: Docstring claims `"exact quantitative invariants across all 8 locked result receipts"`, yet `6/8` JSONs (`bio_locomotion`, `wild_evo`, `dad_civil`, `jerk_aniso`, `universal_jerk`, `flora_myco`) receive zero quantitative checks, `deterministic_sha256` compares against the JSON's own stored field rather than recomputing the hash, and `json_sha256` is never checked against `SHA256SUMS`. *(All 3 T3 & T4 auditors.)*
   - `wc-spec/experiments/dec04_inverse_psychophysics/verify_inverse_psychophysics.py:44-66`: Checks only `6` loose inequality thresholds (`> 80`, `> 35`, `> 70`, `> 40`, `|beta-0.55|<1e-6`, `> 36`), uses non-nested naive regex `re.sub(r"/-.*?-/", "", lean_txt, flags=re.DOTALL)` before `--` stripping (`L61-62`), omits `Classical.choice`/`partial`/`opaque` from `bad` tokens (`L63`), and never compares `lean_sha256`/`results_json_sha256` against `SHA256SUMS`. *(All 3 T1 auditors.)*
   - `wc-spec/.../verify_sop12_formal.py:288-304,523` & `verify_law2b_formal.py:281-296,561`: Static auditor checks only theorem *names*, namespace, and keywords (positive control passes `theorem X : True := True.intro` for all `11` theorems), and `strip_lean_comments_and_literals` strips `s!"{...}"` string interpolations without scanning `{...}` expressions. *(`hermes` T1, `qwen` T1, host review.)*
   - **Remediation:** Enforce recomputed payload/file SHA-256 pinning against `SHA256SUMS`, add per-JSON quantitative invariants across all `8` S5 + `3` E8 receipts, port the nested/string-aware lexer + `s!"{...}"` interpolation stack + statement-signature pinning into all Lean verifiers.

2. **`P1-2` — Tautological Primary Batch-Invariance Unit Test (`wc-opti`):**
   - **Location:** `wc-opti/experiments/dec04_detreduce_gate0/test_dec04_detreduce_gate0.py:106-117`
   - **Verified Evidence:** `batch_ab = np.concatenate([seq_a, seq_b_outlier], axis=0)` (`L109`), then `s_fix_b1` and `s_fix_b2` quantize `seq_a` and `batch_ab[0:1]` (`L112-115`), which is literally `seq_a` again — `fix_a_ulp == 0` holds tautologically without calling `gate0.run_test1_batch_amax_leak` or passing the combined batch through Fix A's per-sequence scale path. *(`hermes` T2.)*
   - **Remediation:** Invoke `gate0.run_test1_batch_amax_leak([0])` and assert Fix A's `B ∈ {1, 2, 8}` multi-sequence invariance directly.

3. **`P1-3` — Missing Non-Finite / Clamp Bounds in `DetReduce` Gate-0 & Bigint Unchecked `int64` in Cayley Probe (`wc-opti`):**
   - **Location:** `wc-opti/experiments/dec04_detreduce_gate0/probe_detreduce_gate0.py:121-128,213-225,228-293`; `probe_fp4_cayley_bent4.py:268-279`
   - **Verified Evidence:** `math.frexp(float("nan"))` and `math.frexp(float("inf"))` return `(nan, 0)` / `(inf, 0)` in Python, causing `ceil_pow2(nan)` to return `1.0` and `safe_radix_shift(nan/inf, n)` to return `52` without error; clamping `Q` at `-60` (`L225`) violates the `n_terms * max_abs * 2^Q <= 2^62` guarantee whenever `bits_n + e_max > 122`; `N=0` crashes at `cur[..., 0]` (`L283`). Meanwhile `probe_fp4_cayley_bent4.py:268-279` uses unbounded Python `int` at fixed `2^30` with no `2^63` overflow guard. *(All 3 T2 auditors.)*
   - **Remediation:** Add `math.isfinite` and `N > 0` fail-closed guards, flag overflow when `62 - bits_n - e_max < -60`, and enforce `2^63` checking in `int64_tree_sum_exact`.

4. **`P1-4` — Unreproducible `probe_l20_wm_dnu.py` Host `expanduser` & Missing External Inputs (`wc-opti`):**
   - **Location:** `wc-opti/experiments/dec04_detreduce_gate0/probe_l20_wm_dnu.py:635-639`
   - **Verified Evidence:** Hardcodes `os.path.expanduser("$HOME/Projects/...")` -> `$HOME/Projects/expedition/studies/halo_loom_creative_prime` (tilde expansion) and requires two JSON inputs absent from `wc-opti`, evading `test_dec04_detreduce_gate0.py:62`'s literal `"/home/"` scan while breaking standalone reproducibility. *(All 3 T2 auditors.)*
   - **Remediation:** Bundle or pass input path via CLI/env var, resolve relative to `Path(__file__).resolve().parent`, and scan for `expanduser`/`Path.home()`/tilde-prefix/`$HOME`.

5. **`P1-5` — Module-5 Synthetic Circularity (`beta=0.60` vs `0.55`, Cherry-Picked `20.6x`) (`wc-spec`):**
   - **Location:** `wc-spec/experiments/dec04_inverse_psychophysics/probe_psychophysics_residual.py:1160-1164,1254`; `psychophysics_residual_results.json:660-706`; `INVERSE_PSYCHOPHYSICS_EXPEDITION.md:32,297-308`
   - **Verified Evidence:** `cyclic_transport` generates synthetic targets via `-(dist ** 0.6) + grad + curl` (`L1161-1164`), matching Arm 4's exact functional class and `beta = 0.60` (`L1254`, misattributed to LANL/Color whose empirical optimum is `0.55`). On `symmetric_control`, `INVERSE_PSYCHOPHYSICS_EXPEDITION.md:32` cites `"20.6x"` vs Arm 3 (`8.9253`), whereas Arm 1 reaches `0.0032` and Arm 2 reaches `0.176` (`arm4_wins_vs_arm2_tversky = 0`, `arm4 = 0.4338`). *(`hermes` T1 & `qwen` T1.)*
   - **Remediation:** Decouple synthetic generator exponent/rank from Arm 4, compare against all baselines (`Arm 1`/`Arm 2`), and downgrade `"TRANSFER CONFIRMED"` to `"specification-matched synthetic check"`.

6. **`P1-6` — Uncomputed `(1,1)/(1,20)/(30,30)` Headline Metrics, Far-Tail CLT `z_chi2`, Unverified `N=150/100`, & Volatile `/tmp` Data Ingestion (`wc-spec`):**
   - **Location:** `wc-spec/experiments/dec04_inverse_psychophysics/INVERSE_PSYCHOPHYSICS_EXPEDITION.md:30,105-113,184`; `probe_psychophysics_residual.py:52,91-111,375,479,505-506,1010-1119`
   - **Verified Evidence:** Report claims `snitz_2013` human similarity `38.44` `(1,1)`, `24.88` `(1,20)`, `54.74` `(30,30)`, but `probe_psychophysics_residual.py:1010-1119` never computes cardinality-bucket means and `psychophysics_residual_results.json` omits them. `ensure_data()` caches in `/tmp/psychophysics_data` without verifying SHA-256 against pinned digests (`L91-111`). `z_chi2` (`L375`) uses far-tail CLT `(chi2 - df)/sqrt(2*df)` (`35.69`/`36.46` vs Wilson-Hilferty `~23.47`/`~23.01`), `n_trials` (`150`/`100`) are unverified hardcoded constants, and `D_wish[T][V] = 0.03` (`L505`) overrides the matrix inline. *(`qwen` T1 & `hermes` T1.)*
   - **Remediation:** Compute/persist cardinality buckets or strike them, fail-closed validate input SHA-256s in `ensure_data()`, use Wilson-Hilferty / exact $\chi^2$ tail $p$-values, and document/pin trial counts and matrix patches.

7. **`P1-7` — Stale Lean Counts/Digests (`19 thm / 266 LOC / 7615a810` vs `25 thm / 373 LOC / 888410dc`) & `18/7` vs `19/6` Split (`wc-spec`):**
   - **Location:** `wc-spec/experiments/dec04_inverse_psychophysics/INVERSE_PSYCHOPHYSICS_EXPEDITION.md:12,218-278`; `README.md:3`; `dec04_formal_governance_lean/README.md:3`
   - **Verified Evidence:** `INVERSE_PSYCHOPHYSICS_EXPEDITION.md` certifies `/tmp/lean_check/QuasimetricHolonomy.lean` (`19` theorems, `266` LOC, `7615a810...`) and prints a 6-theorem snippet, while shipped `lean/QuasimetricHolonomy.lean` has `25` public theorems over `373` lines (`888410dc...`). Moreover, those `25` theorems comprise **`18` domain + `7` `listSum_*`** (`QuasimetricHolonomy.lean:154-218`), not `19 domain + 6 listSum` (`README.md:3`, governance `README.md:3` `49` vs `48`). *(All 3 T1 auditors.)*
   - **Remediation:** Update `INVERSE_PSYCHOPHYSICS_EXPEDITION.md` §3.2 and both README theorem splits (`18+7=25`, `48+7=55`) to match shipped artifacts.

8. **`P1-8` — Report-vs-Manifest Probe Script SHA-256 Mismatches (`4/5` Bio-Evo Reports + Stale `HARMONIC_GAUGE_PROBE.md` / `GRAND_CONVERGENCE_FUSION.md` Digests) (`wc-opti`):**
   - **Location:** `BIO_LOCOMOTION_CAVE.md:230` (`f84851ec...` vs `SHA256SUMS` `d3dc44e8...`), `DAD_CIVIL_EVO_TOURNAMENT.md:7` (`21069b1f...` vs `4b596c6b...`), `FLORA_MYCO_CAVE.md:8,194` (`92398a3b...` vs `faec276f...`), `WILD_EVO_TOURNAMENT.md:7` (`bdcf12dd...` vs `d5ffaa2a...`), `HARMONIC_GAUGE_PROBE.md:5-6` (`397ef7c7...`/`5942699a...` vs `8289ff45...`/`161e7cec...`), and `GRAND_CONVERGENCE_FUSION.md:10-13` (`f5e52bf5...`/`7b19c298...` vs `baf96e81...`)
   - **Verified Evidence:** Staged probe scripts were edited (`Path(__file__).resolve().parent`, tag scrubbing, `NaN -> null`) and `SHA256SUMS` updated, while the expedition reports still display pre-scrub digests and `scratch/` paths (`probe_bio_locomotion_opt.py` L230, `probe_dad_civil_evo.py` L7, `probe_flora_myco.py` L8/194, `probe_wild_evo_tournament.py` L7, `probe_harmonic_gauge_fix.py` L5-6, `probe_grand_convergence_fusion.py` L10-13). *(All 3 T3 & T4 auditors.)*
   - **Remediation:** Re-sync report header/footer SHA-256 pins and relative paths to match `SHA256SUMS`.

9. **`P1-9` — Unreproducible Component Ablations (`Only_Tail/Morph/Strouhal/Riblet`) & Unimplemented Cross-JSON Parity (`wc-opti`):**
   - **Location:** `wc-opti/experiments/dec04_grand_convergence_s5/BIO_LOCOMOTION_CAVE.md:43,54,173-176` vs `probe_bio_locomotion_opt.py:1057-1066`; `WILD_EVO_TOURNAMENT.md:10,88` vs `probe_wild_evo_tournament.py:97-106`
   - **Verified Evidence:** `BIO_LOCOMOTION_CAVE.md` quotes `Only_Tail 0.00040`, `Only_Morph 0.000034`, `Only_Strouhal 0.00069`, `Only_Riblet 0.6608/0.2152`, and `cal_seed = 0` attribution, none of which exist in `probe_bio_locomotion_opt.py` or `bio_locomotion_opt_results.json`. `WILD_EVO_TOURNAMENT.md:10` claims `"bit-exact 6-decimal parity verified"` against `bio_locomotion_opt_results.json`, yet `probe_wild_evo_tournament.py` imports `probe_bio_locomotion_opt.py` without reading or asserting against `bio_locomotion_opt_results.json`. *(`qwen` T4 & `hermes` T4.)*
   - **Remediation:** Either ship the ablation script/JSON and parity check against `bio_locomotion_opt_results.json` or strip unsupported claims and `cal_seed = 0` references.

10. **`P1-10` — `JERK_ANISO_PROBE.md` Non-Blind `v1` Forensics on `0..4` Co-Reported as `PASS` (`wc-opti`):**
    - **Location:** `wc-opti/experiments/dec04_grand_convergence_s5/JERK_ANISO_PROBE.md:57-65`
    - **Verified Evidence:** Discloses `"seeds 0..4 were inspected during v1 forensics"` before locking `v2` physics, yet still reports `0..4` as primary `PASS` gates alongside `blind_10_14`. *(`hermes` T4.)*
    - **Remediation:** Reclassify `0..4` as exploratory/dev and restrict confirmatory `PASS` verdicts to untouched `10..14`.

11. **`P1-11` — Spec-Only `M4-Lite` Airlock Presented as Verified Deliverable + CPU-Sim Silicon Overclaims + Host/Scratch Links Across `.md` Docs (`wc-opti` & `wc-spec`):**
    - **Location:** `wc-spec/experiments/dec04_halo_rlvr_cure/HALO_DEC13_RLVR_CURE_SPEC.md:15,36-42`, `README.md:10`; `wc-opti/experiments/dec04_detreduce_gate0/README.md:1,6,8`; `INVERSE_PSYCHOPHYSICS_EXPEDITION.md:9-12`, `FLORA_MYCO_CAVE.md:193-196`, `WILD_EVO_TOURNAMENT.md:245-256`, `GRAND_CONVERGENCE_FUSION.md:10-14,151`, `UNIVERSAL_JERK_PROBE.md:4-5`, `HARMONIC_GAUGE_PROBE.md:5-7`, `PORTAL_APOLLO_RL_DYNAMICS_EXCAVATION.md:147`, `PORTAL_SELENITE_QWEN4_EXCAVATION.md:9`
    - **Verified Evidence:** `M4-Lite` Zone-B PDF Airlock / `O_NOFOLLOW` exists only as specification prose in Wave A (`0` airlock Python files shipped); Gate-0 `"PASS GO sm_120a"` and `"0 extra HBM passes"` describe CPU NumPy simulations rather than `sm_120a` hardware measurements; multiple `.md` reports embed `file://$HOME/Projects/expedition/scratch/...`, `$HOME/.venvs/aletheia-gpu/bin/python3`, and `/tmp/lean_check/...` links that do not resolve in the repositories and bypass `.py`-only `"/home/"` hygiene checks. *(Caught across all 3 architectures.)*
    - **Remediation:** Label `M4-Lite` airlock as spec-only until landed, qualify Gate-0 as `CPU-oracle PASS; sm_120a kernel validation pending`, and rewrite all `.md` links to repo-relative paths while extending hygiene checks to `.md`/`.json`.

---

### `[P2]` Minor / Non-Blocking Hardening (`18`)

1. **`P2-1` (`verify_apollo_rl_dynamics.py:1161-1184`):** Emitting `"python_optimize": sys.flags.optimize` inside stdout breaks raw stdout `3x -I` parity (`-I -B` vs `-I -O -B`: `588a45308a397026` vs `1aabf96a22b6e60b`), even though `canonical_payload_sha256` (`a3bcd24dcee42ac6...`) matches.
2. **`P2-2` (`dec04_halo_rlvr_apollo_tsd/README.md:11`, `dec04_halo_rlvr_cure/README.md:9`, `HALO_DEC13_RLVR_CURE_SPEC.md:32`):** Arithmetic pairing mismatch: `"0.1651 -> 0.0032 (-99.3% vs Raw GARL)"` mixes `A3 -> A4` steady hack (`-98.06%`) with `A1 -> A4` hack+bloat (`0.7786 -> 0.0052`, `-99.33%`; `A1 -> A4` steady hack `0.7396 -> 0.0032` is `-99.57%`).
3. **`P2-3` (`verify_apollo_rl_dynamics.py:257-259,616-640,692-708,1007`):** Tautological constant `G=32` `Fraction` identity; stale `part2b` docstring (`sigma_tok=0.01`, `L in {16..1024}` vs code `0.015/0.045`, `L=2048`); Fix-A TSD arm hardcodes ideal `q == pi` rather than invoking Gate-0; Fisher gauge invariance checked at `<1e-9` vs `<3e-16` prose claim; headline magnitudes (`117-157x`, `10/10->0/10`) only guarded by loose inequalities and unpinned to a locked JSON receipt.
4. **`P2-4` (`probe_fp4_cayley_bent4.py:107-114`):** `fp32_ulp_diff` uses `0x80000000 - ia` instead of `-0x80000000 - ia`, shifting negative floats by `+2^32` on cross-sign / `-0.0` vs `+0.0` comparisons.
5. **`P2-5` (`probe_detreduce_gate0.py:37,84` & `probe_l20_wm_dnu.py:312,332-334`):** Unused `import struct` and unused `_INT64_SAFE_CAP`; `"Exact numerical range"` label on 36-angle grid + golden-section search (`[:3]` vs `"top-2"` comment).
6. **`P2-6` (`mol_geom_oracle_results.json:669,707,747,748` & `dad_civil_evo_results.json:2512`):** Signed `-0.0` literals (`"h_deg": -0.0`, `"h_orbit": -0.0`, `"gain_vs_Z_dB": -0.0`); `probe_harmonic_gauge_fix.py:1483-1494`, `probe_dad_civil_evo.py:1768`, `probe_flora_myco.py:2029`, `probe_wild_evo_tournament.py:1910` serialize without `allow_nan=False` / `NaN->None` (re-running `probe_harmonic_gauge_fix.py` emits non-RFC-8259 `NaN` vs normalized `null` in shipped JSON).
7. **`P2-7` (`wc-opti/experiments/INDEX.md:15` & `dec04_grand_convergence_s5/README.md:10`):** `"8-metric GMean"` should be `5-metric` (`composite_gmean_vs_s0` uses `5` metrics); `"-35.2% primary"` `dPTQ4` cut is actually the rounded 10-seed combined cut (`-35.66%` exact), whereas `primary_0_4` alone is **`-32.3%`**.
8. **`P2-8` (`UNIVERSAL_JERK_PROBE.md:203-287` & `GRAND_CONVERGENCE_DEC04_COMPENDIUM.md:30`):** Both docs embed/describe the pre-rescue 7-`grind` (`Classical.choice`) `UniversalJerkConservation` proof instead of the shipped `grind`-free choice-free module.
9. **`P2-9` (`UniversalJerkConservation.lean:191,340-342`):** Unused `_hpq : p < q` binder in `parseval_whitenoise_obstruction` (reduces to `4*p*p > 0` for `p > 0`), informal optimizer framing in theorem docstring, and unused `have h1b : c^2 * k = c^2 * k := rfl`.
10. **`P2-10` (`QuasimetricHolonomy.lean:9-12`, `INVERSE_PSYCHOPHYSICS_EXPEDITION.md:133,135`):** Claims Tversky set-theoretic contrast formula and `Σ(δ1A)^2 = (n/2)||A_curl||_F^2` are `"proved in Lean"`, whereas `QuasimetricHolonomy.lean` proves `delta1_delta0_eq_zero` / `tversky_holonomy_zero` / `hodge_grad_curl_orthogonal` without the set-theoretic formula or energy norm identity; `Sop12ZeroDrop.lean` / `Law2bTransformRescue.lean` contain definition-level lemmas (`sop12_scope_separation`, `oversimplification_action_requires_simplified_scope` assuming `hscope`) alongside genuine reachability/deadlock separation theorems; `verify_sop12_formal.py:22-23,416-419` docstring depth/range mismatch & trivial list-split batch check.
11. **`P2-11` (`probe_harmonic_gauge_fix.py:193-195` & `HARMONIC_GAUGE_PROBE.md:70`):** Calls `BENT4_32` `"bent-signed"` / `"RM(1,4) bent-signed"` (`concat(signs16, -signs16)`); no bent function exists in 5 odd variables (it is an orthogonal flat Walsh-Hadamard matrix).
12. **`P2-12` (`HARMONIC_GAUGE_PROBE.md:81,130` & `probe_harmonic_gauge_fix.py:1505-1640`):** Seed-4 Hessian `λ_max(H)` upgrade (`7.625 -> 3.88` / `5/5`) rests on prose-only multi-eps rechecks absent from `harmonic_gauge_probe_results.json`; `Gate-3` reports best-of-grid oracle early-stopped `best_val_b`; `HARMONIC_GAUGE_PROBE.md` & `COMPENDIUM` extrapolate 34.9k-param synthetic toys to `10T-token` / `31B` LLMs.
13. **`P2-13` (`probe_mol_geom_oracle.py:780-1018`, `BEAUTY_MOL_NET_PROBE.md:17,68-85`, `probe_aesthetic_net_shape.py:482-486`):** 20-molecule kinetic dataset uses hand-annotated literature labels (`bio_class`, `host_self_clearing`), `README.md` quotes sensitivity `p=0.000181` vs primary `N=18` `p=0.000700`, and `Arm 3` `κ = 1.62` uses linearized `effective_operator()` rather than full layer weights.
14. **`P2-14` (`probe_dad_civil_evo.py:499,1017,1452-1485,1672` & `DAD_CIVIL_EVO_TOURNAMENT.md:111,169,188`):** Reports `20` C2 bursts vs `18` (`range(18, 225, 12)`) and `14` C5 floods vs `13` (`range(15, 205, 15)`); C4 FLOP counter bills `12*16*4` FWHT ops while `AnthillLayer.forward` executes dense `@ self.H16` (`12*256` MACs); `part0` hardcodes `"rigid_clip_deriv_above_tau": 0.0` (similarly `probe_flora_myco.py:414,1214` hardcodes `215000.0` / `loop_metrics`).
15. **`P2-15` (`probe_dad_civil_evo.py:100-102`, `probe_flora_myco.py:70-72`, `probe_bio_locomotion_opt.py`, `probe_jerk_aniso_opt.py`):** Legacy `np.random.seed` + `torch.randperm` global state in dad/flora; `Oracle-LR` sweeps test seeds in bio/jerk (conservative baseline bound); `e1[0]=1.0` degenerate fallback in `run_op_b_purcell_gauge`.
16. **`P2-16` (`probe_psychophysics_residual.py:224-247,338-352,418-419,587-613,688,872-889,954,1051-1118`):** Unequal observed vs null iteration counts (`65 vs 45` & `38 vs 22`), missing modified Gram-Schmidt re-orthogonalization, `/n` vs `/(n-1)` SD, unconverged MLE diagnostic check, `n_perm=50` / `5` null draws, `sh_med*0.5` vs `1/sqrt(2)` noise floor (`3.00x -> ~2.12x`), `CanonicalSMILES` stereo-unresolved grouping, descriptor normalization denominator, hardcoded umami EC50 literature curves vs `coopBilinear` Lean form, `cran/smacof` GitHub `license:null` vs `DESCRIPTION` GPL-3 not fetched/pinned, dead `wt_max_syn`.
17. **`P2-17` (`verify_harmonic_gauge_e8.py:63-65`, `verify_grand_convergence_s5.py:114-116`, `verify_inverse_psychophysics.py:86-88`):** `payload_sha256` is hashed *before* appending `"payload_sha256"` to the dict, so printed JSON bytes never match their embedded `payload_sha256`; wall-clock fields (`wall_sec`, `elapsed_sec`) inside SHA-pinned S5 JSONs break bitwise reproducibility on re-runs.
18. **`P2-18` (All 5-Seed Wilcoxon Tables):** `n=5` exact two-sided Wilcoxon floor is `2/2^5 = 0.0625 > 0.05`; prose/tables labeling `p=0.0625` as statistically `"significant"` should report paired win counts and effect sizes without `p < 0.05` significance framing.

---

## 4. Full Audited Target SHA-256 Manifest (`96` Files)

| File (`Foundation-0/wc-opti@3f64fa78` & `Foundation-0/wc-spec@502ee6d4`) | Lines | Bytes | SHA-256 |
|---|---:|---:|---|
| `wc-opti/experiments/INDEX.md` | 15 | 9,248 | `07571a4a3c4ed4974e73050d37b8d504b870ad6afcf8ffdacb18b95d3b6cb203` |
| `wc-opti/experiments/dec04_detreduce_gate0/HUNT_LIVE_PROBES.md` | 179 | 25,075 | `74c4f76e29287bbbcfb63efe83c3aa23cc25c5148c5c37b4bc218599382fbde1` |
| `wc-opti/experiments/dec04_detreduce_gate0/NEO_LAB_ACQUISITION_MASTERPLAN.md` | 127 | 25,474 | `b70ef96d437f22cbce23d7b47c9a865b72f620e6c2570579058514de91b4ff74` |
| `wc-opti/experiments/dec04_detreduce_gate0/PORTAL_SELENITE_QWEN4_EXCAVATION.md` | 283 | 48,244 | `66260c9876aaf65ef55347b14a6075873e77e95bb15cfbb92c9c63c0b0b81329` |
| `wc-opti/experiments/dec04_detreduce_gate0/README.md` | 20 | 2,747 | `56e8b6d442e98e304a85fe9f32cbfe6878a99063c87dedd68223d94f0fbf5bbc` |
| `wc-opti/experiments/dec04_detreduce_gate0/SHA256SUMS` | 9 | 824 | `6f326b743b035a56155696c6e08782b4a89e8b2cce2562c7da6fd2c1e5567497` |
| `wc-opti/experiments/dec04_detreduce_gate0/detreduce_gate0_results.json` | 501 | 17,099 | `62a4c7216e94b939bd9b6286d05fe0291e43b5ae357c9f38c16e17441d3c08b5` |
| `wc-opti/experiments/dec04_detreduce_gate0/probe_detreduce_gate0.py` | 1033 | 50,563 | `94c6baa74e67c1300e60f72f0df28bd7f804fab37fdea956d2967d0a3332359f` |
| `wc-opti/experiments/dec04_detreduce_gate0/probe_fp4_cayley_bent4.py` | 1137 | 45,567 | `a025c322574a26d8b36227b5f1efdb2bc7646b1db65dce0bd3853bdb51d779eb` |
| `wc-opti/experiments/dec04_detreduce_gate0/probe_l20_wm_dnu.py` | 857 | 35,009 | `82eea45ba2ab72736284a9e953ddb5ffe0ea04bdf27e5a7c94ad00f2772a7cd1` |
| `wc-opti/experiments/dec04_detreduce_gate0/test_dec04_detreduce_gate0.py` | 172 | 8,298 | `501cd311eb4fe3238adf4e489e9a0ab3e388806df8d9bc93ed030ae0f4d6219a` |
| `wc-opti/experiments/dec04_grand_convergence_s5/BIO_LOCOMOTION_CAVE.md` | 231 | 44,104 | `a4b0779931829a04c5324f1a3b2d345162ce10be7ff5a32f50ee83a2b4fc1d3f` |
| `wc-opti/experiments/dec04_grand_convergence_s5/DAD_CIVIL_EVO_TOURNAMENT.md` | 222 | 41,147 | `365a24452bc14b294bc2da5f317aba8ffd4187062a69f563c92f2c23f1e3fe9c` |
| `wc-opti/experiments/dec04_grand_convergence_s5/FLORA_MYCO_CAVE.md` | 196 | 45,350 | `6cd0f27b9e095a959e60d4dc719808691936c483d51af92f518108326c4e621c` |
| `wc-opti/experiments/dec04_grand_convergence_s5/GRAND_CONVERGENCE_DEC04_COMPENDIUM.md` | 242 | 67,872 | `644963196a5f092f2cfba168e515ca5879a7a0506633f273fd519f45a9216426` |
| `wc-opti/experiments/dec04_grand_convergence_s5/GRAND_CONVERGENCE_FUSION.md` | 216 | 40,212 | `7a5a674b08b5b4a7a2dbf1c3b5a5d5081bb4196f6ca893d075e8f335b51e5cf4` |
| `wc-opti/experiments/dec04_grand_convergence_s5/JERK_ANISO_PROBE.md` | 185 | 29,767 | `84d3cce41b24238e6b28406db0749b950ed7c73680173d7eb912613ec11163dd` |
| `wc-opti/experiments/dec04_grand_convergence_s5/README.md` | 21 | 2,722 | `20b8c72717ef6eb036760ff22fb9c45ada7b342ea75972e81e6a1081d89738c4` |
| `wc-opti/experiments/dec04_grand_convergence_s5/SHA256SUMS` | 25 | 2,331 | `5772fd4d3879a4fd21851b5c09fa070f6612f4659e09e2782d6c254777f9c75f` |
| `wc-opti/experiments/dec04_grand_convergence_s5/UNIVERSAL_JERK_PROBE.md` | 301 | 35,378 | `03d41554ce0c8fc32bf1f9de057187919fbc81973745232e6c82bba7f41aae15` |
| `wc-opti/experiments/dec04_grand_convergence_s5/WILD_EVO_TOURNAMENT.md` | 256 | 36,518 | `4b348f0cf03970c3015dd9b377c4ecb8b6bfb43a0ec60c3a20ae87e38f74ad7e` |
| `wc-opti/experiments/dec04_grand_convergence_s5/bio_locomotion_opt_results.json` | 1320 | 42,784 | `9b7d2da3acf0602e02da38b0ee5d30bb8de13d808cf5fa50746ea666712f25e3` |
| `wc-opti/experiments/dec04_grand_convergence_s5/dad_civil_evo_results.json` | 2534 | 74,635 | `978d21bd94c97e92d59d366db3a3ac5a18d6470c078954947ddb752327b17ba9` |
| `wc-opti/experiments/dec04_grand_convergence_s5/flora_myco_results.json` | 2087 | 47,115 | `907bbde8255c037797aeacfbfce05d66178fe6437d2e50ccd9b62a3c1d8825f1` |
| `wc-opti/experiments/dec04_grand_convergence_s5/grand_convergence_fusion_results.json` | 7182 | 178,479 | `b1a802bd30616473507c47b678142aef276a38e20627c575298a4c51cedb92df` |
| `wc-opti/experiments/dec04_grand_convergence_s5/grand_fusion_law2b_rescue_results.json` | 708 | 18,602 | `6e715fc83b4f765edf7395710b262368f625e189e6f6893ac3dc0773208b1ea3` |
| `wc-opti/experiments/dec04_grand_convergence_s5/jerk_aniso_opt_results.json` | 3684 | 121,989 | `3c16d7c45a8b7809c2a11fb35444ac07734e1ec184f506c1c504ebeb4574dc19` |
| `wc-opti/experiments/dec04_grand_convergence_s5/probe_bio_locomotion_opt.py` | 1308 | 56,678 | `d3dc44e889628c83f2400c01384bc2bc806463c977797f2308af68caeccc4684` |
| `wc-opti/experiments/dec04_grand_convergence_s5/probe_dad_civil_evo.py` | 1773 | 78,014 | `4b596c6bde15e9edc5cd787dc929b811e64e6504db39234281f26693b861a5e9` |
| `wc-opti/experiments/dec04_grand_convergence_s5/probe_flora_myco.py` | 2050 | 101,933 | `faec276f71999d5b70766e970a960ad8a758a140e1bd56a799e0eed92b8782bd` |
| `wc-opti/experiments/dec04_grand_convergence_s5/probe_grand_convergence_fusion.py` | 2470 | 109,612 | `baf96e812d125ef14de2171f302c0b82bdc8f70f77b7f7cfa82cd6c2ba822103` |
| `wc-opti/experiments/dec04_grand_convergence_s5/probe_jerk_aniso_opt.py` | 1933 | 84,137 | `dde5491dcf7e517192198318798074487f3c1e23ed8ad6fbbed49756aa2dbb96` |
| `wc-opti/experiments/dec04_grand_convergence_s5/probe_universal_jerk.py` | 1483 | 61,591 | `e0689e383c8e10cc4b8a0d563184ca3657e9e1720aafe591c4ce6d0d46e43cd3` |
| `wc-opti/experiments/dec04_grand_convergence_s5/probe_wild_evo_tournament.py` | 1916 | 82,404 | `d5ffaa2aa09c8258effb8e2d7ce8145ec14f43aaa0d922584c97195b132f953c` |
| `wc-opti/experiments/dec04_grand_convergence_s5/universal_jerk_probe_results.json` | 7858 | 249,291 | `d56153af950d62fd3d9254f0db420a3e3bee8886e9779268ede91e03f0828224` |
| `wc-opti/experiments/dec04_grand_convergence_s5/verify_grand_convergence_s5.py` | 120 | 5,280 | `404a331f7c2e1c11d8d0d721e61660f639b6a49eedfe18f72a056294138334e6` |
| `wc-opti/experiments/dec04_grand_convergence_s5/wild_evo_tournament_results.json` | 2102 | 62,867 | `23d5ae560859b2e6739e35ebe4db3b2c88b625a18f05e9ea28f4aed52b8305f8` |
| `wc-opti/experiments/dec04_halo_rlvr_apollo_tsd/PORTAL_APOLLO_RL_DYNAMICS_EXCAVATION.md` | 222 | 42,557 | `d243f9e4bad0d9cea73d534f4d11ea8e67f0c8601fb58574f0c5d32a385cfba1` |
| `wc-opti/experiments/dec04_halo_rlvr_apollo_tsd/PORTAL_COMMIT_TINKLING_EXCAVATION.md` | 188 | 41,802 | `4fcae194650e0afc992d50a9924302b5d7efd7451d96fe1b74b82cfa556e0bdd` |
| `wc-opti/experiments/dec04_halo_rlvr_apollo_tsd/README.md` | 21 | 2,515 | `01f1b644b0fd0dae3d6c96685cf336a4303353365a28d6ae0483d609bd556839` |
| `wc-opti/experiments/dec04_halo_rlvr_apollo_tsd/SHA256SUMS` | 4 | 380 | `ed022b2e9a09be35f23fc3d2befbd2d6794ef95c72674bd19a0c8cfc5f26d943` |
| `wc-opti/experiments/dec04_halo_rlvr_apollo_tsd/verify_apollo_rl_dynamics.py` | 1189 | 59,576 | `74d5c0ec91c7f68e09bb859fe98e2277c7978cda07527a2c23567df538aefd18` |
| `wc-opti/experiments/dec04_harmonic_gauge_e8/BEAUTY_MOL_NET_PROBE.md` | 157 | 28,024 | `2a300e739961d0468aace641fdcd0a5586eb6979cb6ce7860736799c552e485c` |
| `wc-opti/experiments/dec04_harmonic_gauge_e8/HARMONIC_GAUGE_PROBE.md` | 204 | 29,383 | `91653205fea69616f29e630d44f5f159bb2dafe4714c0942ad8a0de6855db7fc` |
| `wc-opti/experiments/dec04_harmonic_gauge_e8/README.md` | 18 | 2,021 | `330de5886b0079b31f33725ba8d51490529c73259077cd2eb5c4496aa8705f7f` |
| `wc-opti/experiments/dec04_harmonic_gauge_e8/SHA256SUMS` | 10 | 924 | `da826a563ad54d7b3a0d16005f1d4e0d5cb26ef2ec52fc74cc119f0144421eb1` |
| `wc-opti/experiments/dec04_harmonic_gauge_e8/aesthetic_net_shape_results.json` | 1019 | 34,718 | `594ab5831daca024723523bf22eb8c2ed1d005d23deb52fb341148783bc60136` |
| `wc-opti/experiments/dec04_harmonic_gauge_e8/harmonic_gauge_probe_results.json` | 7086 | 294,337 | `161e7cec4c5515114d137e470ba42173a3150fb23b0a910e557fbf021455993c` |
| `wc-opti/experiments/dec04_harmonic_gauge_e8/mol_geom_oracle_results.json` | 1047 | 29,181 | `d7a1996917590bf4b720516ca7f82281a7690db23f84beb82722677e6ff728e1` |
| `wc-opti/experiments/dec04_harmonic_gauge_e8/probe_aesthetic_net_shape.py` | 947 | 40,814 | `6ebedd32b29185c9736830cdf71d3409d09ce26eacc68dfeb0439c0b2d5f9fe0` |
| `wc-opti/experiments/dec04_harmonic_gauge_e8/probe_harmonic_gauge_fix.py` | 1716 | 69,356 | `8289ff455d74052d07e0b580d65aab692b2f6c9868eb1500ccd80a7f765dc50c` |
| `wc-opti/experiments/dec04_harmonic_gauge_e8/probe_mol_geom_oracle.py` | 1356 | 52,293 | `a2f1f6e8566927a14a405e29013feb3d42d41f06b14a75a69c20e148c03cff2a` |
| `wc-opti/experiments/dec04_harmonic_gauge_e8/verify_harmonic_gauge_e8.py` | 69 | 2,277 | `47204e7fd0365ec64b0b4436f037dad025cecb2e7c87c483e32fcd7dc04c46a2` |
| `wc-opti/lean/UniversalJerkConservation.lean` | 359 | 15,914 | `1eb0640394b4433d7b4ca91e4b8be6dc075284f8ab860e0bf4ef06cf00b41975` |
| `wc-opti/lean/VerifyUniversalJerkAxioms.lean` | 10 | 440 | `eeff599c9084df109865b721f9ccb07174b0cc64cbbbdc1de888bc3ef25003c5` |
| `wc-opti/lean/lakefile.toml` | 15 | 312 | `682866e957861f8de7367684a7c15be605ae3235649108ac255d1f9b1355e0bc` |
| `wc-spec/experiments/INDEX.md` | 16 | 9,952 | `b79580299352977d3c5badaf56d37901d398928b59604416a43374c21c2eb424` |
| `wc-spec/experiments/dec04_formal_governance_lean/README.md` | 20 | 2,594 | `9f02f607ce7fb4ea78d8b7522764db6a6bcd2922edb19b4546d27aee5c04b5ec` |
| `wc-spec/experiments/dec04_formal_governance_lean/SHA256SUMS` | 16 | 1,685 | `75236fe6f03eba249ca4222ddef75b56281f65d15d72bc99c95ae136901fa15d` |
| `wc-spec/experiments/dec04_formal_governance_lean/law2b_transform_rescue/Law2bTransformRescue.lean` | 611 | 33,198 | `26779bbdfe282b62d9812bdd0308819614b96702016b856de2b1d01788ca868f` |
| `wc-spec/experiments/dec04_formal_governance_lean/law2b_transform_rescue/lake-manifest.json` | 6 | 152 | `19167b356f5ad0eddbbc6fe459b9b825f99e6a54ccbb204545c490a3dcdf3f6d` |
| `wc-spec/experiments/dec04_formal_governance_lean/law2b_transform_rescue/lakefile.toml` | 5 | 116 | `19b1a7d71dab3d276a656c5d011e3085fa72e29962774191cc1fe6563ba1ece2` |
| `wc-spec/experiments/dec04_formal_governance_lean/law2b_transform_rescue/lean-toolchain` | 1 | 25 | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `wc-spec/experiments/dec04_formal_governance_lean/law2b_transform_rescue/verify_law2b_formal.py` | 661 | 29,225 | `152077ee42af792ee7d4b00887d5941f7707cbc91ecb1de8aa226841c4838d33` |
| `wc-spec/experiments/dec04_formal_governance_lean/sop12_zero_drop/Sop12ZeroDrop.lean` | 501 | 24,811 | `2df6caa65c13c579bfbf41592ef45791696209a6b66480c041e3c813b982b190` |
| `wc-spec/experiments/dec04_formal_governance_lean/sop12_zero_drop/lake-manifest.json` | 6 | 145 | `c8b3a2e2df00ccd207426a712bc2c095618a7f6327adf214e80091c2cde85b7a` |
| `wc-spec/experiments/dec04_formal_governance_lean/sop12_zero_drop/lakefile.toml` | 5 | 95 | `2cb23bd6d4d0ea52db16d538401ad4102d436cc6aff39a3e7732508bccf77584` |
| `wc-spec/experiments/dec04_formal_governance_lean/sop12_zero_drop/lean-toolchain` | 1 | 25 | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `wc-spec/experiments/dec04_formal_governance_lean/sop12_zero_drop/verify_sop12_formal.py` | 624 | 26,798 | `a7a41a9838796e955f6b9c9fcc283d7777cd7194c27607ffa6b7cb95455950ea` |
| `wc-spec/experiments/dec04_formal_governance_lean/universal_jerk_conservation/UniversalJerkConservation.lean` | 359 | 15,914 | `1eb0640394b4433d7b4ca91e4b8be6dc075284f8ab860e0bf4ef06cf00b41975` |
| `wc-spec/experiments/dec04_formal_governance_lean/universal_jerk_conservation/VerifyAxioms.lean` | 10 | 440 | `eeff599c9084df109865b721f9ccb07174b0cc64cbbbdc1de888bc3ef25003c5` |
| `wc-spec/experiments/dec04_formal_governance_lean/universal_jerk_conservation/lake-manifest.json` | 6 | 157 | `11f2eba8e500a0b28ad89b48d8f3003983a3c34632c3230d85ab2835f084dd96` |
| `wc-spec/experiments/dec04_formal_governance_lean/universal_jerk_conservation/lakefile.toml` | 9 | 201 | `fa30084ff35a8e77372608ee8a6a6f00e546c6519eb08af6d5879129c3ebc4ab` |
| `wc-spec/experiments/dec04_formal_governance_lean/universal_jerk_conservation/lean-toolchain` | 1 | 25 | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `wc-spec/experiments/dec04_halo_rlvr_cure/HALO_DEC13_RLVR_CURE_SPEC.md` | 57 | 6,465 | `e269d832f8a895261aff0222e750c692ae95f71511e8e39ca861f49a87096b99` |
| `wc-spec/experiments/dec04_halo_rlvr_cure/NEO_LAB_ACQUISITION_MASTERPLAN.md` | 127 | 25,474 | `b70ef96d437f22cbce23d7b47c9a865b72f620e6c2570579058514de91b4ff74` |
| `wc-spec/experiments/dec04_halo_rlvr_cure/PORTALS_DEC04_SYNTHESIS.md` | 116 | 29,115 | `735a60f89c9e03600ce7ec23bf12c1ac5869dfc9717eb4e48c4b20015ab18593` |
| `wc-spec/experiments/dec04_halo_rlvr_cure/PORTAL_APOLLO_RL_DYNAMICS_EXCAVATION.md` | 222 | 42,557 | `d243f9e4bad0d9cea73d534f4d11ea8e67f0c8601fb58574f0c5d32a385cfba1` |
| `wc-spec/experiments/dec04_halo_rlvr_cure/PORTAL_COMMIT_TINKLING_EXCAVATION.md` | 188 | 41,802 | `4fcae194650e0afc992d50a9924302b5d7efd7451d96fe1b74b82cfa556e0bdd` |
| `wc-spec/experiments/dec04_halo_rlvr_cure/PORTAL_SELENITE_QWEN4_EXCAVATION.md` | 283 | 48,244 | `66260c9876aaf65ef55347b14a6075873e77e95bb15cfbb92c9c63c0b0b81329` |
| `wc-spec/experiments/dec04_halo_rlvr_cure/README.md` | 20 | 2,408 | `3c97952b860cd5a7d5ceaf67815ff11a7b56ca4f4cddcc6e3782cc1c92fd8517` |
| `wc-spec/experiments/dec04_halo_rlvr_cure/SHA256SUMS` | 10 | 946 | `7ec5c223fe73d9bd062a7e68ab4b5d68cf6c1a0d15e640b35e696fecde99893d` |
| `wc-spec/experiments/dec04_halo_rlvr_cure/probe_flora_myco.py` | 2050 | 101,933 | `faec276f71999d5b70766e970a960ad8a758a140e1bd56a799e0eed92b8782bd` |
| `wc-spec/experiments/dec04_halo_rlvr_cure/probe_universal_jerk.py` | 1483 | 61,591 | `e0689e383c8e10cc4b8a0d563184ca3657e9e1720aafe591c4ce6d0d46e43cd3` |
| `wc-spec/experiments/dec04_halo_rlvr_cure/verify_apollo_rl_dynamics.py` | 1189 | 59,576 | `74d5c0ec91c7f68e09bb859fe98e2277c7978cda07527a2c23567df538aefd18` |
| `wc-spec/experiments/dec04_inverse_psychophysics/INVERSE_PSYCHOPHYSICS_EXPEDITION.md` | 347 | 52,155 | `2e5ff58fa83561eb988cc3c1cba8444f332f110d1d42c1b4821778fdf949f5ba` |
| `wc-spec/experiments/dec04_inverse_psychophysics/README.md` | 18 | 2,517 | `73dbe77e3c2a6242fc2e9805f2bb59d92ef23a67995ee98b754e144f47167f8b` |
| `wc-spec/experiments/dec04_inverse_psychophysics/SHA256SUMS` | 10 | 922 | `80b1ccd32a8f5d680adc0ca2798c3418dccacf5c4d34eefa823094f03197df3f` |
| `wc-spec/experiments/dec04_inverse_psychophysics/lean/QuasimetricHolonomy.lean` | 373 | 15,789 | `888410dcf874dbdfcc1d5902bfd179fd283616a4052542ef67a397a34c803285` |
| `wc-spec/experiments/dec04_inverse_psychophysics/lean/VerifyAxioms.lean` | 27 | 1,417 | `df31fdac708a300dfcac4147db0a3591b63520fe4364af5a4df977116eb185a0` |
| `wc-spec/experiments/dec04_inverse_psychophysics/lean/lake-manifest.json` | 6 | 151 | `fedad07520fd746547e6c7f1282760bd93718e8d3386e7731633ac9a0c559c17` |
| `wc-spec/experiments/dec04_inverse_psychophysics/lean/lakefile.toml` | 9 | 183 | `b1aaf185b0abee3d32a4128e442f0f1a2e9eaac9d4ce61a8161834865b0f9452` |
| `wc-spec/experiments/dec04_inverse_psychophysics/lean/lean-toolchain` | 1 | 25 | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `wc-spec/experiments/dec04_inverse_psychophysics/probe_psychophysics_residual.py` | 1397 | 65,888 | `48993ec91118b209539cbb7487e75fd8e2d485cd6d1f9feb21e63e233cc51e02` |
| `wc-spec/experiments/dec04_inverse_psychophysics/psychophysics_residual_results.json` | 710 | 16,922 | `ffd64612cd5579ac84c09d414ad69b2bb902d50b5ed4d4776c7ee1ea1088caff` |
| `wc-spec/experiments/dec04_inverse_psychophysics/verify_inverse_psychophysics.py` | 92 | 4,269 | `8a3b14fc3dbb72e7500ac329fbcc0933c4f45a270218c8fdb6fe81597739acae` |

---

## 5. Clean Snapshot Cleanup & Repository Hygiene Receipt

- **Post-Run Snapshot Integrity:** `POST_RUN_PARITY_MISMATCH=0` across all `96` read-only snapshot files prior to deletion.
- **Snapshot Cleanup Receipt (`SNAP_CLEAN=1`):** Restored user write permissions (`chmod -R u+w`) and deleted the entire `$HOME/.cache/aletheia-snaps/wave_a_audit` tree; verified `$HOME/.cache/aletheia-snaps/wave_a_audit` does not exist (`0` leftover files or empty directories).
- **Target Repos Untouched:** `wc-opti` `git status -s` (`0` modified/untracked files, `HEAD = 3f64fa7840f952bc76e24c0481797badb3af58b8`), `wc-spec` `git status -s` (`0` modified/untracked files, `HEAD = 502ee6d485a217c4780b7b500727233e732af4dd`), `0` `__pycache__`, `0` `.lake/`, `0` remote pushes or edits.
- **Sign-Off Decision:** **`FAIL`** — Hold `[BLINDED PASS]` promotion and `SOP-15` sign-off comments until `P0-1`, `P0-2`, and `P1-1..P1-11` are resolved and re-audited.
