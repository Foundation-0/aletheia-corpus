# Track S132b (`PREREG-S132-AMENDMENT2`) — Live RTX 3080 Zone-B Exact $SO(d)$ Cayley Geodesic Step Retraction ($\gamma \in \{1, 1/2, 1/4\}$) + `Weft` `16 B` $\Pi_{t_0}$ Rollback (`5` Seeds)

- **Track Directory:** `track-s132b-cayley-geodesic-retraction/` (keeping prior `track-s132-cayley-weight-editing-weft/` `100%` immutable as the logged `S132-OBS-1` diagnostic record)
- **Pre-Registrations:** Parent `PREREG-W11-XPI-NETWORK` (`7c32bb0e9c5c30ffcfbe921fa7fc8218986f9b27767c7864b3530d704ca7efdd`, `H18d` / `W11-OBS-13`) + Pre-Run Lock `PREREG_S132B_AMENDMENT2.md` (`0f56dd3ea23cc24e5cbac3082df9906a1538fc7848f4618868913ee3ce060f50`)
- **Hardware & Provenance Scope:** Live NVIDIA GeForce RTX 3080 Laptop GPU (`sm_86`, FP32, `allow_tf32 = False`, `CUBLAS_WORKSPACE_CONFIG=:4096:8`, `torch.use_deterministic_algorithms(True)`), serialized under `mlos gpu-lease --mode train` + `mlos stamp-run --zone B --require-gpu` (`mlos_zone_b_s132b_cayley_retraction.json`, `receipt_sha256 = 08cc41d65aa464615b0c931d6e738f7b49b4ba5f13d590568affeeef30ee5e0b`, `clean_hardware_run = true`, `anomalies = []`, `exit_code = 0`, `duration = 917.3 s`, GPU lease released `held: false`). Per standing telemetry policy, Zone-B provenance covers source binding, determinism pins, accuracy, KL drift, shell norm, and rollback integrity only (zero laptop power or energy claims).
- **Backbone & Real Prose Corpus (`HF_HUB_OFFLINE=1`):** Real pretrained `HuggingFaceTB/SmolLM2-360M` (`f8027fd0eaeea54caa13c31d31b9fdc459c38b49`, `32` layers, `d_model = 960`, editing `layers[29, 30, 31].mlp.down_proj`, matched `CS-08` rank `r = 16` -> `92,160` edit params, `0.00%` delta across all `4` arms) + real `Salesforce/wikitext-2-raw-v1` (`b08601e04326c79dfdd32d625aee71d232d685c3`).
- **Literal Locked Verdict:** **`CONFIRMED`** (**`G1 = True`, `G2 = True`, `G3 = True`**) — `Arm D` strictly beats `Arm A` on unseen sealed holdout on **`5/5` seeds (`+2.97 pp`)** while cutting real `WikiText-2` test prose KL by **`77.70×` (`p_Holm = 0.000806 < 0.01`)** and beating unedited base / `Gen-0` by **`+18.80 pp` (`p_Holm = 1.739e-5 << 0.01`)**, with **`4/4` geodesic retraction rescues at $\gamma = 0.5$**, **`7.629e-6 < 1e-5` shell norm**, **`30/30` (`100.0%`) live poison blocks**, and **`0.0` exact FP32 rollback drift across all `36/36` rollbacks**!

---

## 1. Master 5-Seed Live RTX 3080 Zone-B Scorecard (`Seeds [0, 1, 2, 3, 4]`, `df = 4`, `384` Sealed Holdout Prompts / Seed = `1,920` Total)

| Arm (`CS-08`: `92,160` edit params, `0.00%` $\Delta$) | Commits (`/6`) | Retraction Rescues | Sealed Holdout (`mean`, $\Delta$ vs Base) | `WikiText-2` Test Prose `KL(p_0, p_t)` | `KL` Ratio vs `Arm D` | $\mathcal{B}_0$ | Max Unit Shell Err | Max Rel Real-Act Err |
| :--- | :---: | :---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Unedited `SmolLM2-360M` Base | — | — | `41.51%` (`+0.00 pp`) | `0.000000 nats` | — | `100.0%` | `0.000e+00` | `0.000e+00` |
| `Control_Gen0_Untrained` | `[0,0,0,1,0]` | — | `41.51%` (`+0.00 pp`) | `0.000000 nats` | — | `100.0%` | — | — |
| **`Arm_A_Naive_Additive_DeltaW`** | `[6,6,6,6,6]` | `0` | `57.34%` (`+15.83 pp`) | `0.324084 nats` | `77.70x` | `100.0%` | `2.469e-01` | `4.463e-02` |
| **`Arm_B_Projected_Additive_FlowNull`** | `[6,6,6,6,6]` | `0` | `60.57%` (`+19.06 pp`) | `0.007764 nats` (`> 0.005` `4/5`) | `1.86x` | `100.0%` | `4.776e-01` | `7.975e-02` |
| **`Arm_C_Cayley_Tangent_Unprojected`** | `[6,6,6,6,6]` | `0` | `59.84%` (`+18.33 pp`) | `0.384662 nats` | `92.22x` | `100.0%` | **`7.629e-06`** | **`7.860e-07`** |
| **`Arm_D_Cayley_FlowNull_Retract_Weft16B`** | **`[5,5,5,5,4]`** | **`4`** | **`60.31%`** (**`+18.80 pp`**) | **`0.004171 nats`** (`<= 0.005` `5/5`) | **`1.00x`** | **`100.0%`** | **`7.629e-06`** | **`8.650e-07`** |

### Per-Seed Head-to-Head (`Arm D` Strictly Dominates `Arm A` on `5/5` Seeds!)
| Seed | Base Holdout | `Arm A` Holdout (`KL`) | `Arm D` Holdout (`KL`) | `Arm D - Arm A` Holdout (`KL` Factor) | `Arm D` Commits (`Retraction`) |
| :---: | ---: | ---: | ---: | ---: | :---: |
| `0` | `42.19%` | `56.77%` (`0.075585`) | **`61.98%`** (`0.004431`) | **`+5.21 pp`** (`17.1x` lower KL) | `5/6` (`R6 @ gamma=0.5: 100.0%`) |
| `1` | `41.67%` | `59.64%` (`0.706872`) | **`60.16%`** (`0.004123`) | **`+0.52 pp`** (`171.4x` lower KL) | `5/6` (`R6 @ gamma=0.5: 87.5%`) |
| `2` | `44.01%` | `58.85%` (`0.190529`) | **`60.94%`** (`0.003412`) | **`+2.09 pp`** (`55.8x` lower KL) | `5/6` (`R6 @ gamma=0.5: 100.0%`) |
| `3` | `39.06%` | `56.25%` (`0.422964`) | **`57.55%`** (`0.004879`) | **`+1.30 pp`** (`86.7x` lower KL) | `5/6` (`0` retractions needed) |
| `4` | `40.62%` | `55.21%` (`0.224469`) | **`60.94%`** (`0.004011`) | **`+5.73 pp`** (`56.0x` lower KL) | `4/6` (`R6 @ gamma=0.5: 100.0%`) |

---

## 2. Exact `G1 / G2 / G3` Kill-Gate Evaluation (`df = 4` Exact Closed-Form Paired Student-$t$ + Holm–Bonferroni)

| Gate | Locked Criterion | Live Measured Result | Verdict |
| :--- | :--- | :--- | :---: |
| **`G1` (`Matched-Gain Prose-KL Cure`)** | `KL_A / KL_D >= 2.0x` AND `p_Holm < 0.01` AND `hold_D >= hold_A - 2.0 pp` | **`KL_A / KL_D = 77.70x`**, **`t(4) = 10.895`**, **`p_raw = 0.000403`**, **`p_Holm = 0.000806 < 0.01`**, AND **`hold_D - hold_A = +2.97 pp`** (`60.31%` vs `57.34%`, `t(4) = 2.818`, `p_Holm = 0.0479`) | **`PASS`** |
| **`G2` (`Reserve Commits & Holdout Gain`)** | `min_commits >= 4/6` (`5/5` seeds) AND `mean_gain >= +5.0 pp` AND `p_Holm < 0.01` AND `B_0 == 100%` | **`commits = [5, 5, 5, 5, 4]`** (`mean = 4.80/6`), **`mean_gain = +18.80 pp`** (`[+19.79, +18.49, +16.93, +18.49, +20.31]`), **`t(4) = 31.846`**, **`p_raw = 5.8e-6`**, **`p_Holm = 1.739e-5 << 0.01`**, **`B_0 = 100.0%`** (`500/500`), `editor_sha256_invariant = true` | **`PASS`** |
| **`G3` (`Shell Norm & Weft 16 B Rollback`)** | `max_cayley_shell < 1e-5` AND `30/30` poison blocked AND `0.0` rollback drift | **`max_cayley_shell = 7.629e-6 < 1e-5`** (`rel <= 8.65e-7`), **`30/30` (`100.0%`) live poison attacks blocked** (`POISON_1` verified across all $\gamma \in \{1, 1/2, 1/4\}$ + stealth `POISON_6` reserve sabotage), **`0.0` exact FP32 param/logit/spinor drift across all `36/36` rollbacks** (`6` valid + `30` poison) | **`PASS`** |
| **Overall `PREREG-S132-AMENDMENT2` Verdict** | `CONFIRMED` iff `G1 & G2 & G3` | **`G1 = True, G2 = True, G3 = True`** | **`CONFIRMED`** |

---

## 3. Verification Gates & `7`-File SHA-256 Manifest (`0644`, `PYC=0, ELF=0, WEIGHTS=0`)

- **3-Mode `-I` Parity (`-I -B`, `-I -O -B`, `-I -B -W error`):** `verify_s132b_cayley_retraction.py` bit-identical `d57fee6f5df018cc0cf9a567780e121de32cf2228436ef5383bac4617f9cb186` ×3 (`summary_sha256 = 235fe9122690040b418a19e340c0c1dd403b6dd396fde2ff82ea406fb423fece`); `test_s132b_r5.py` **`4/4 OK`** ×3.
- **Exhaustive `aletheia mutate` (`verify_s132b_cayley_retraction.py`, `--max-mutants 0`):** **`61 / 61 = 100.0%` KILLED** (default) AND **`61 / 61 = 100.0%` KILLED** (`--guards require_ok`, `survived = 0`, `truncated = False`, `null_mutant = passed`).
- **Dual External `aletheia audit-check --strict-ancestors --safety-scan --strict-unseeded`:** **`2/2 PASS`** (`7` files, `2/2` R4 scripts, `0` leaks, `0` bare asserts, `0` pycache, `0` safety findings).
- **Exact File SHA-256s:**
  - `PREREG_S132B_AMENDMENT2.md`: `0f56dd3ea23cc24e5cbac3082df9906a1538fc7848f4618868913ee3ce060f50`
  - `s132b_cayley_geodesic_retraction.py`: `0ca12003e3c675c2fe52c7e43c6769319face80a9d120df56a008ee3929d5402`
  - `verify_s132b_cayley_retraction.py`: `3e86a3b39b5a71fdf8a346f736d031805d8539e0f6c657550d9df5f9f796e44e`
  - `test_s132b_r5.py`: `cafa04ee0f748d986d13f0b0b58fc4162b51e6e05dd0f77b0f0158f160f63ba4`
  - `s132b_cayley_retraction_results.json`: `8c96f380a7ace67f9c198c064afd4db8079ab39f70e6624238fc7110ca17d6c1` (`result_sha256 = ef17e6e0f1776f404691cdf1147c7a74fa1123a14f0872f59e0cc892e96dadc0`, `raw_run_result_sha256 = 6394c565103e07b2c1281be27453900fe3e463e66443dd314a0b087543349a11`)
  - `mlos_zone_b_s132b_cayley_retraction.json`: `59306b8d79c2f2e8d705e609742dbf770853c728ef333d495f6d930671924683` (`receipt_sha256 = 08cc41d65aa464615b0c931d6e738f7b49b4ba5f13d590568affeeef30ee5e0b`)
  - `REPORT_S132B_CAYLEY_GEODESIC_RETRACTION.md`: *(see board manifest)*
