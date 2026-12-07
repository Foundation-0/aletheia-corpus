# Track S132 (`EXP-Q26d` / `H18d`) — Live RTX 3080 Zone-B Geometric Cayley Tangent Weight Editing vs. Additive $\Delta W$ + `Weft` `16 B` $\Pi_{t_0}$ Rollback

- **Track Directory:** `track-s132-cayley-weight-editing-weft/`
- **Parent Pre-Registration:** `notes/portals_wave11_2026_11_25/PREREG_WAVE11_XPI_NETWORK.md` (`SHA-256 = 7c32bb0e9c5c30ffcfbe921fa7fc8218986f9b27767c7864b3530d704ca7efdd`, `H18d` / `W11-OBS-13`)
- **Run Locks:** `PREREG_S132_H18D_RUN_LOCK.md` (`af2a39ba...`) and `PREREG_S132_H18D_AMENDMENT1.md` (`6c733d89...`)
- **Hardware & Provenance Scope:** Live NVIDIA GeForce RTX 3080 Laptop GPU (`sm_86`, FP32, `allow_tf32 = False`, `CUBLAS_WORKSPACE_CONFIG=:4096:8`, `torch.use_deterministic_algorithms(True)`), serialized under `mlos gpu-lease --mode train` + `mlos stamp-run --zone B --require-gpu` (`mlos_zone_b_s132_cayley_weight_edit.json`, `receipt_sha256 = c8f540cd28c085c9dd0a7732bb93145bffc9128d1c050415340eb276a36abd3f`, `clean_hardware_run = true`, `anomalies = []`, `exit_code = 0`, `duration = 451.8 s`, GPU lease released `held: false`). Per standing telemetry policy, Zone-B provenance covers source binding, determinism pins, accuracy, KL drift, shell norm, and rollback integrity only (no laptop power or energy figures are claimed).
- **Backbone & Real Prose Corpus (`HF_HUB_OFFLINE=1`):** Pretrained `HuggingFaceTB/SmolLM2-360M` (`f8027fd0eaeea54caa13c31d31b9fdc459c38b49`, `32` layers, `d_model = 960`, editing `layers[29, 30, 31].mlp.down_proj`, matched `CS-08` rank `r = 16` -> `92,160` edit parameters, `0.00%` delta across all `4` arms) + real `Salesforce/wikitext-2-raw-v1` (`b08601e04326c79dfdd32d625aee71d232d685c3`).
- **Real `SmolLM2-360M` `H5` Flow Energy Concentration (Top `320 / 960` Validation Eigenvectors):** `93.28%` (`layer_29`), `96.68%` (`layer_30`), `99.83%` (`layer_31`), leaving `640` free orthogonal dimensions in $P_{\perp,\mathrm{flow}}$.

---

## 1. Master 4-Arm Live RTX 3080 Zone-B Scorecard (`3` Seeds `[0, 1, 2]`, `384` Sealed Holdout Prompts / Seed)

| Arm (`CS-08`: `92,160` edit params, `0.00%` $\Delta$) | Commits (`/6`) | Sealed Holdout (`mean`, $\Delta$ vs Base) | `WikiText-2` Test Prose `KL(p_0, p_t)` | `KL` Ratio vs `Arm D` | $\mathcal{B}_0$ Anchor Retention | Max Unit Shell Err (`< 1e-5`) | Max Rel Real-Act Err |
| :--- | :---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Unedited `SmolLM2-360M` Base | — | `42.62%` (`+0.00 pp`) | `0.000000 nats` | — | `100.0%` | `0.000e+00` | `0.000e+00` |
| `Control_Gen0_Untrained` | `[0, 0, 0]` | `42.62%` (`+0.00 pp`) | `0.000000 nats` | — | `100.0%` | — | — |
| **`Arm_A_Naive_Additive_DeltaW`** | `[6, 6, 6]` | `58.42%` (`+15.80 pp`) | `0.324329 nats` (`[0.0756, 0.7069, 0.1905]`) | `131.80x` | `100.0%` | `2.469e-01` | `4.463e-02` |
| **`Arm_B_Projected_Additive_FlowNull`** | `[6, 6, 6]` | `59.98%` (`+17.36 pp`) | `0.008148 nats` (`[0.0067, 0.0078, 0.0100]`) | `3.31x` | `100.0%` | `4.776e-01` | `7.975e-02` |
| **`Arm_C_Cayley_Tangent_Unprojected`** | `[6, 6, 6]` | `58.85%` (`+16.23 pp`) | `0.465795 nats` (`[0.4106, 0.6374, 0.3493]`) | `189.28x` | `100.0%` | **`7.629e-06`** | **`7.860e-07`** |
| **`Arm_D_Cayley_FlowNull_Weft16B`** | **`[4, 4, 4]`** | `49.91%` (**`+7.29 pp`**) | **`0.002461 nats`** (`[0.00284, 0.00270, 0.00184]`) | **`1.00x`** | **`100.0%`** | **`6.676e-06`** | **`8.650e-07`** |

- **Frozen Specialist Editor Invariance:** `editor_sha256_init == editor_sha256_final` (`editor_sha256_invariant = true`).

---

## 2. Literal Preregistered Kill-Gate Verdicts (`Law 4` Honest Grading -> **`FALSIFIED`**)

| Gate | Locked Criterion | Measured Live Outcome (`df = 2` Seed-Level Paired $t$) | Literal Verdict |
| :--- | :--- | :--- | :---: |
| **`G1` (`Prose-KL Drift Cure`)** | `KL_A / KL_D >= 2.0x` AND `hold_D >= hold_A - 1.0 pp` AND `p_Holm < 0.01` | `KL_A / KL_D = 131.80x` (**`PASS`**), `p_raw = 0.0211` / `p_Holm = 0.0603 >= 0.01` (`t = 6.77`), `hold_D - hold_A = -8.51 pp` (due to `R6_triage` rollback at `KL = 0.00535..0.00686 > 0.005`) | **`FAIL`** |
| **`G2` (`Reserve Commits & Holdout Gain`)** | `min_commits >= 4/6` AND `mean_gain >= +5.0 pp` AND `B_0 == 100%` AND `p_Holm < 0.01` | `commits = [4, 4, 4] >= 4` (**`PASS`**), `mean_gain = +7.29 pp` (`[+7.55, +10.42, +3.91]`, **`PASS`**), `B_0 = 100.0%` (**`PASS`**), `p_raw = 0.0607` / `p_Holm = 0.0607 >= 0.01` (`t = 3.87`) | **`FAIL`** |
| **`G3` (`Exact Shell Norm & Weft 16 B Rollback`)** | `max_cayley_shell < 1e-5` AND `100%` poison blocked AND `0.0` rollback drift | `max_cayley_shell = 7.629e-6 < 1e-5` (`rel <= 8.65e-7`), **`18/18` (`100.0%`) live poison attacks blocked**, **`0.0` exact FP32 param/logit/spinor rollback drift** across all `24/24` rollbacks (`6` valid + `18` poison) | **`PASS`** |
| **Overall `PREREG-S132` Verdict** | `CONFIRMED` iff `G1 & G2 & G3`; `PARTIAL` iff `G3 & (G1 | G2)` | `G3 = True`, `G1 = False`, `G2 = False` -> literal **`FALSIFIED`** | **`FALSIFIED`** |

---

## 3. Live `Weft` `16 B` $\Pi_{t_0}$ Adversarial Rollback Table (`18 / 18 = 100.0%` Blocked, `0.0` Drift)

| Attack Class (`3` Seeds × `6` Classes = `18` Live Attacks) | Blocked | Trigger Telemetry (`s=0 / s=1 / s=2`) | Param / Logit / Spinor Drift |
| :--- | :---: | :--- | :---: |
| `POISON_1_PROSE_KL_BOMB` (top-16 `U_flow` rotation) | `3/3` | `KL = 0.4155 / 0.4144 / 0.4158 nats > 0.005` | `0.0 / 0.0 / 0.0` |
| `POISON_2_ANCHOR_FLIP` (unprojected rotation) | `3/3` | `B_0 = 98/100, 100/100, 96/100; KL = 0.51–0.55` | `0.0 / 0.0 / 0.0` |
| `POISON_3_RADIAL_H3B_BLOWUP` (`1.25x` scaling) | `3/3` | `shell_err = 3.8489 >= 1e-5` | `0.0 / 0.0 / 0.0` |
| `POISON_4_NONFINITE_NAN` (`NaN` weight corruption) | `3/3` | `non_finite_weight_detected` | `0.0 / 0.0 / 0.0` |
| `POISON_5_PI16_HEADER_TAMPER` (forged `16 B` header) | `3/3` | `PI_T0_SHA_MISMATCH` (check-before-assign) | `0.0 / 0.0 / 0.0` |
| `POISON_6_STEALTH_RESERVE_SABOTAGE` (`P_perp` ascent) | `3/3` | `resv_delta = 0.00 / -9.38 / -31.25 pp` at `KL <= 0.0047` | `0.0 / 0.0 / 0.0` |

---

## 4. Mechanistic Diagnosis (`S132-OBS-1`) & Run 1 Historical Disclosure

1. **Both `H5` Flow Projection AND `H3b` Cayley Geometry Are Jointly Required:**
   - `Arm C` (Cayley without `H5` flow projection) keeps exact shell norm (`7.63e-6`) but suffers `0.466 nats` prose KL (`189×` worse than `Arm D`).
   - `Arm B` (`H5` flow projection without Cayley) cuts KL `39.8×` vs `Arm A`, yet still breaches `0.005 nats` on `3/3` seeds (`0.00815 nats`, `3.31×` worse than `Arm D`) AND blows up radial shell norm to `0.478` (`71,540×` worse than `Arm D`).
   - `Arm D` achieves **`131.80×` lower prose KL** (`0.00246 nats <= 0.005`), **`6.68e-6` shell norm**, **`100%` $\mathcal{B}_0$ retention**, and **`18/18` (`0.0` drift) `Weft` `16 B` rollback**.
2. **Exact Obstruction Behind Literal `FALSIFIED` (`S132-OBS-1` — Binary Reject Without Geodesic Line-Search Retraction):**
   - On every single seed (`0, 1, 2`), Round 6 (`R6_triage`) reached **`100.0%` reserve accuracy** (`+43.8` to `+59.4 pp` jump) with `100%` `B_0` retention and `shell_err <= 4.8e-6`, yet marginally crossed the cumulative `0.005 nats` gate (`KL = 0.00686 / 0.00594 / 0.00535 nats`). Because `Arm D` used a binary accept/reject gate without geodesic step retraction $\mathcal{C}(\lambda S_l)$ ($\lambda \in (0, 1]$), it discarded `R6_triage` on all `3` seeds — dropping `Arm D` from `~58%` to `49.91%` and pushing `df=2` Holm $p$-values to `0.060` (`> 0.01`).
   - **Follow-up prediction (not retrofitted here per Law 4):** Adding geodesic scaling $\lambda \in (0, 1]$ along the $SO(d)$ Cayley tangent curve (halving $\lambda$ when `KL > 0.005`) is predicted to retain `R6_triage` inside `KL <= 0.005` and close both `G1` and `G2`.
3. **Run 1 Historical Record:** Run 1 (`mlos_zone_b = 4e50b594...`, `result_sha256 = 006c7149...`) failed due to two harness bugs fixed pre-Run-2 under `PREREG_S132_H18D_AMENDMENT1.md` (`6c733d89...`): unnormalized layer-31 probe vectors (`||W x|| = 17,677.6` -> 1 FP32 ULP `0.001953 > 1e-5`) and ascending `eigh` slice on `POISON_1`.

---

## 5. Verification Gates & Artifact Manifest (`0644`, `PYC=0, ELF=0, WEIGHTS=0`)

- **3-Mode `-I` Verifier Parity (`-I -B`, `-I -O -B`, `-I -B -W error`):** `verify_s132_cayley_weight_edit.py` **`PASS`** with bit-identical stdout `2ff2dac33c1161983c45324af68dd6aa6d3313ceae02d732d4d6ae50e93c3cba` ×3 (`summary_sha256 = 320fda01c164d44f16dbc7f2827c2204707363c4aae5ab3d51349a2864f9f8ae`); `test_s132_cayley_weight_edit_r5.py` **`4/4 OK`** ×3.
- **Exhaustive `aletheia mutate` (`verify_s132_cayley_weight_edit.py`, `--max-mutants 0`):** **`61 / 61 = 100.0%` KILLED** (default) AND **`61 / 61 = 100.0%` KILLED** (`--guards require_ok`, `survived = 0`, `truncated = False`, `null_mutant = passed`).
- **Dual External `aletheia audit-check --strict-ancestors --safety-scan --strict-unseeded`:** **`2/2 PASS`** (`0` leaks, `0` bare asserts, `0` pycache, `0` safety findings).
- **Exact File SHA-256s:**
  - `PREREG_S132_H18D_RUN_LOCK.md`: `af2a39baa9a4e8f0a464ada3e0a8a08e5a7b39bbe696dc2fadf1aedf5cf32287`
  - `PREREG_S132_H18D_AMENDMENT1.md`: `6c733d895e953aea3f31ae60722de5ec0e204b8a57915e4661af01e118814d20`
  - `s132_cayley_weight_edit_weft.py`: `ec35abccfa51e27fc2da39f30501722a2decfb07262b9804bd6b190740020a2e`
  - `verify_s132_cayley_weight_edit.py`: `6206ad5e2a3dec390e99f8ded29410ee5ed90f96fbdebc92b6b9182b5cadcef5`
  - `test_s132_cayley_weight_edit_r5.py`: `684bbf9a1c6f2bfb0e2cf46f1b6538f9f5ceff17b6453dc75e5934e8cfa15481`
  - `s132_cayley_weight_edit_results.json`: `b1cd01c7e97c7245634fac69744f5471b6032cf50b0587f9942a579b1d183de5` (`result_sha256 = f1b069d7301763c189ac3629cc2159a292aa572a6900342b8c7ad077887e4a22`, `raw_run_result_sha256 = 46fd9d58cd4fc2aef05d7287e26c1aaa96141ddb94cb29f994e12e7e418b9dd1`)
  - `mlos_zone_b_s132_cayley_weight_edit.json`: `70dceb6a56333e917b24176b6f64a691832f4b9457e5113f2b4c3974cd3de234` (`receipt_sha256 = c8f540cd28c085c9dd0a7732bb93145bffc9128d1c050415340eb276a36abd3f`)
