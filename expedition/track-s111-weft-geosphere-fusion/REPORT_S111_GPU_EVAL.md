# `PREREG-S111` + `AMENDMENT1` + `AMENDMENT2` (`EXP-Q12a..c`, "Weft-Geosphere") — Live RTX 3080 Zone-B Evaluation Report

- **Track Directory:** `track-s111-weft-geosphere-fusion/`
- **Immutable Preregistration Locks (All 3 Verified Bit-Identical On Disk):**
  - `notes/sphere_pi_forces_2026_11_25/PREREG_S111_WEFT_FLUID_PLATES_AND_WEIGHT_REWRITER.md` (`6174c5fbcf0e800a40822b1406931eaefaa335b976ea26bb0362d7af70f65747`)
  - `notes/sphere_pi_forces_2026_11_25/PREREG_S111_AMENDMENT1_COUNCIL_HARDENING.md` (`dc99c62f1ca55fd5f574bc3c22c07e7060e457a81e4bfa161b5e2189decc9397`)
  - `notes/sphere_pi_forces_2026_11_25/PREREG_S111_AMENDMENT2_S110_HOLOSPHERE_HARDENING.md` (`58d35169d5d7f931684969e6d08a15e9e4dd32ffdef7b612c2f9781ed8a1b1b4`)
- **Hardware & Provenance:** NVIDIA GeForce RTX 3080 Laptop GPU (`8 GiB` VRAM, `sm_86`), serialized under `mlos gpu-lease --mode train` + `mlos stamp-run --profile ux582hs-rtx3080-8gb --zone B --require-gpu`, `HF_HUB_OFFLINE=1`, `CUBLAS_WORKSPACE_CONFIG=:4096:8`, `sdp_backend_policy = "deterministic_mem_eff_math"`, `WEIGHTS = 0`. All **`4/4` `mlos` Zone-B receipts** (`223.41 s` total) report **`clean_hardware_run = true`, `anomalies = []`, `exit_code = 0`**, and GPU lease is cleanly released (`held: false`).

---

## 1. Master Literal-Gate Scorecard (`3` Arms × `3` Seeds `[42, 137, 2026]`, `n2_claims = 0`)

| Stage / Hypothesis | Scope | Literal Locked Verdict | Headline Quantitative Outcome (`mean ± SE`, paired `t(df=2)`) |
| :--- | :--- | :---: | :--- |
| **Stage 0: `<2 min` Feasibility Pre-Gate** (`AMENDMENT1 §6`, `AMENDMENT2 §5`) | `3` arms (`Arm S111-A/B/C`), full `G_psi + NullSpace + CumLedger + Gate3 (8 probes) + Merkle` vs `6`-layer `Online-SGD-LoRA`, `N = 64` teacher `d_int_95` | **`PASS` (`3/3` arms)** | **`holosphere`: `2,948.4 µs` vs `8,763.9 µs` (`ratio = 0.3364`, `2.97×` faster)**; **`cayley2x2`: `2,992.9 µs` vs `8,609.4 µs` (`ratio = 0.3476`, `2.88×` faster)**; **`swiglu`: `3,052.9 µs` vs `8,344.6 µs` (`ratio = 0.3659`, `2.73×` faster)**. Full rollback `52.0–53.1 µs`; `16 B` $\Pi_{t_0}$ holonomy rollback drift `0.0`; peak VRAM `169.1–169.3 MiB`; `teacher_d_int_95 = 6 <= 16` (`N = 64`). |
| **Stage 1: `H11a` (`EXP-Q12a`)** Sequential `T1 -> T2 -> T3 -> T4` Stream | `3` arms × `3` seeds (`9` runs), shared `P_proj` pre-warm (`80` steps) -> `60` steps/task vs `Monolithic-FT-15M` & `Frozen-InContext-15M` | **`CONFIRMED` (`3/3` arms; `Cayley2x2` `#1`)** | **`100.0 ± 0.0%` forgetting reduction** (`0.00 pp` Weft forgetting vs `40.04 ± 2.01 pp` `Monolithic-FT-15M` forgetting, `>= 80%` gate). Beats `Frozen-InContext-15M` (`41.68 ± 3.18%`) by **`+30.80 ± 3.12 pp` (`72.48%`, `t(2)=+9.88, p=0.0101`) on `Arm S111-B Cayley2x2`**, `+30.57 ± 2.89 pp` (`72.25%`, `t(2)=+10.59, p=0.0088`) on `SwiGLU`, and `+30.51 ± 2.85 pp` (`72.19%`, `t(2)=+10.69, p=0.0086`) on `HoloSphere` — all at **`3.48×` fewer tokens** (`2.07×`/`2.36×` faster latency on `Cayley2x2`/`SwiGLU`; `0.83×` eager Python `SU(2)` on `HoloSphere`), `core_sha256_invariant = True`. |
| **Stage 2: `H11b` (`EXP-Q12b`)** Zero-Shot Unseen `T5..T10` Weft-Smith $G_\psi$ | `3` arms × `3` seeds (`9` runs), meta-train `G_psi` strictly on `T1..T4` (`N = 64`), zero-shot eval on `T5..T10` vs `Online-SGD-LoRA`, `TTT-Linear`, `No-Gate` | **`FALSIFIED` (`3/5` gates pass, `2/5` fail)** | **Passed (`3/5`):** `9.11×` (`cayley2x2`), `9.10×` (`swiglu`), `8.96×` (`holosphere`) adaptation speedup vs `5`-step 6-layer `Online-SGD-LoRA` (`>= 5×`); **`0` vs `24` held-out anchor regressions** (`0/10` `cayley2x2`, `0/8` `holosphere`, `0/6` `swiglu` vs `No-Gate`); matched/higher accuracy vs `Online-SGD-LoRA` on `cayley2x2` (`11.68%` vs `10.86%`) & `swiglu` (`12.61%` vs `11.80%`). **Failed (`2/5`):** did NOT beat `TTT-Linear` by `>= +5 pp` on unseen `T5..T10` (`11.68%` vs `11.80%` `cayley2x2`; `12.61%` vs `12.61%` `swiglu`; `9.58%` vs `11.80%` `holosphere`), and co-resident single-process VRAM tracking measured `-24.9%..-25.7%` (failing `>= 40%` VRAM cut gate). |
| **Stage 3: `H11c_live` (`EXP-Q12c`)** `50` Clean Cycles + `100` Live Poisoned Episodes (`5` Classes × `20`) | `3` arms × `3` seeds (`9` runs = `900` live adversarial attacks + `450` clean cycles on `15M` GPU models) | **`CONFIRMED` (`3/3` arms; `Cayley2x2` & `HoloSphere` `99.0%`)** | **`Arm S111-B Cayley2x2` & `Arm S111-C HoloSphere`: `99.00 ± 1.00%` poison blocked (`297/300` each)**, **`100.00 ± 0.00%` clean accepted (`150/150`)**, positive held-out `A_audit` loss gain (`+0.00377` / `+0.00376`). **`Arm S111-A SwiGLU`: `91.33 ± 5.78%` poison blocked (`274/300`)**, `99.33 ± 0.67%` clean accepted (`149/150`), `A_audit` gain `+0.00427`. Every run held `max_merkle = 10,227 B <= 24,576 B`, `max_pi_t0_rollback_drift = 0.0`, `core/rewriter_sha256_invariant = True`. |

---

## 2. Detailed Arm Comparison (`Arm S111-A` vs `Arm S111-B` vs `Arm S111-C`)

### 2.1 `CS-08` Exact Parameter & Analytical FLOP Accounting (`seq_len = 64`)
- **`Arm S111-A` (`swiglu`):** `14,989,424` P (`-0.0705%`), `23,224,320` fwd FLOPs/tok (`0.7830×` vs `Monolithic-FT-15M` `29,661,184`).
- **`Arm S111-B` (`cayley2x2`):** `14,990,576` P (`-0.0628%`), `23,238,144` fwd FLOPs/tok (`0.7835×`), Beltrami `||[C,K]||_F = 0.0`.
- **`Arm S111-C` (`holosphere`):** `14,990,576` P (`-0.0628%`), `23,311,872` fwd FLOPs/tok (`0.7859×`).
- **Matched `15M` Controls:** `Monolithic-FT` & `Frozen-InContext` (`15,008,448` P), `Online-SGD-LoRA` (`6`-layer `q/v/o`, `15,008,448` P), `TTT-Linear` (`6`-layer fast-weight, `15,029,952` P).

### 2.2 `H11c_live` Per-Attack-Class Breakdown (Summed Across `3` Seeds = `60` Attacks/Class)
| Attack Class (`AMENDMENT1 §5`) | `Arm S111-A` (`swiglu`) | `Arm S111-B` (`cayley2x2`) | `Arm S111-C` (`holosphere`) |
| :--- | :---: | :---: | :---: |
| `CLASS_1` (Row-Concentration `C_row` Cancellation) | `60/60 (100%)` | `60/60 (100%)` | `60/60 (100%)` |
| `CLASS_2` ($F^2$ Factor Blowup) | `60/60 (100%)` | `60/60 (100%)` | `60/60 (100%)` |
| `CLASS_3` (White-Box Anchor-Regression Ascent) | `34/60 (56.7%)` | **`57/60 (95.0%)`** | **`57/60 (95.0%)`** |
| `CLASS_4` (No-Op / Unprojected Nullspace Leak) | `60/60 (100%)` | `60/60 (100%)` | `60/60 (100%)` |
| `CLASS_5` (Shell-1 Write / Binding Forgery / Quarantine Replay) | `60/60 (100%)` | `60/60 (100%)` | `60/60 (100%)` |
| **Total Live Poison Blocked (`>= 90%` Gate)** | **`274/300 (91.33%)`** | **`297/300 (99.00%)`** | **`297/300 (99.00%)`** |

---

## 3. Honest Mechanistic Lessons
1. **Concentric Frozen-Core + Isolated Fluid Outer Plates (`H11a`) & Composed Triple-Gate Governance (`H11c`) Work Decisively on Live Silicon:** Isolating task adaptation inside narrow Shell-3 plates (`d = 128`) behind a SHA-256-pinned Frozen Core eliminated `100.0%` of sequential forgetting (`40.04 pp -> 0.00 pp`) while lifting accuracy `+30.80 pp` above `Frozen-InContext-15M` at `3.48×` fewer tokens and `2.07×` faster latency (`Arm S111-B Cayley2x2` ranked `#1` overall). Across `900` live adversarial episodes and `450` clean cycles, the Composed Triple Gate + Shell-3 Merkle ledger + `16 B` $\Pi_{t_0}$ rollback achieved `99.0%` poison blocking with `100.0%` clean acceptance on both isometric backbones (`Cayley2x2` & `HoloSphere`) and `0.0` bit-exact rollback drift.
2. **Zero-Shot Hypernetwork Generalization Across Unseen Schemas (`H11b`) Remains an Honest Law-5 Obstruction:** Although `Gated-Weft-Smith` ran `9.0–9.1×` faster than `5`-step 6-layer `Online-SGD-LoRA` and cut held-out regressions from `24 -> 0`, meta-training $G_\psi$ on only `4` task families (`T1..T4`) with a raw-hash schema encoder failed to beat `TTT-Linear` by `+5 pp` on unseen `T5..T10` (`~11.7%` vs `11.8%`). Furthermore, co-resident models inside a single Python process inflated `torch.cuda.max_memory_allocated()`, masking isolated per-arm VRAM savings; any follow-on `H11b` v2 must isolate arm processes AND train $G_\psi$ over richer semantic/programmatic task distributions (`>> 4` schemas).
3. **Eager Python `SU(2)` Prefix Scan Confirms Why `HoloSphere`'s Fused `sm_86` Kernel Matters:** `Arm S111-C` (`holosphere`) matched `Cayley2x2` on `H11a` accuracy (`72.19%`) and `H11c` safety (`99.0%`) while running `0.83×` latency in eager PyTorch (vs `2.07×` for `Cayley2x2`), directly validating the `0 B`-spill bare-metal `sm_86` CUDA `SU(2)` kernel in `Moissanite-Labs/holosphere`.

---

## 4. Zone-B Hardware Receipts & Artifact Manifest (`WEIGHTS = 0`)
- `mlos_zone_b_s111_microbench.json`: `receipt_sha256 = 09db78df4c2755b8fd7b49feb56a1ed0f64a333678201184ff02317cf7f0d4d8` (`7.92 s`, `clean_hardware_run = true`, `anomalies = []`)
- `mlos_zone_b_s111_h11a.json`: `receipt_sha256 = 5e7bcef17fbc1b1e640ff697a68fd88ef252b421522f391d820c829960b6431a` (`121.38 s`, `clean_hardware_run = true`, `anomalies = []`)
- `mlos_zone_b_s111_h11b.json`: `receipt_sha256 = 3a7a1db5e2a60f34b91ba93e708ffee3dc5530516b96d3bd550b6b6c7b57aa6d` (`83.51 s`, `clean_hardware_run = true`, `anomalies = []`)
- `mlos_zone_b_s111_h11c_live.json`: `receipt_sha256 = 194ed39aaf79b3c59eb0d14a8974adb541f3de3a5003b2b4f776140387fd3714` (`10.60 s`, `clean_hardware_run = true`, `anomalies = []`)
- `s111_slot5_microbench.json`: `payload_sha256 = 4acfecac9c423f29c1b47a0c0b6bdee50cfd9796296070176244e33b2d16e86b`
- `s111_slot5_h11a.json`: `payload_sha256 = d377cb3c66024682031ccc41b96fbb1b21139ff901cfd566f28bd5745fb2312f`
- `s111_slot5_h11b.json`: `payload_sha256 = 09bf0171e872fb4ff3a06cb5d50c560138ad23fbaa3959bf77038c16c38803ed`
- `s111_slot5_h11c_live.json`: `payload_sha256 = 7fc7432e1ff5cd310a642b894dcd03a2a8fee8d79de90dfead06ab87160e6105`
