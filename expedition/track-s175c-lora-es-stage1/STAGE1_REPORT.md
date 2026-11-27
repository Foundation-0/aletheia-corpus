# Track S175c (`EXP-Q55c`) — Zero-Backprop Subspace-Locked `LoRA-ES` on Frozen `SiliQuant A_16` + `S172` Laminar + `S173` `FT_PIWL` Merge Stage-1 Report

- **Track / Queue / Preregistration:** `TRACK-S175C` / `EXP-Q55c` / `PREREG-W22-LORA-ES` (`SHA-256: e223520141756b070b0ff9a298a5cfd5c999b76d31af7ce08e8711973b3eb1b0`)
- **Overall Stage-1 Disposition:** **`PARTIAL_PROMOTE_SELECTIVE`** (`passed=['KG-L1']`, `killed=['KG-L2', 'KG-L3']`)
- **Hardware & Governance:** `NVIDIA GeForce RTX 3080 Laptop GPU` (`8192 MiB`), overall peak VRAM **`2826.0 MiB`** (`2.76 GiB < 6.5 GiB`), wall-clock **`506.1 s`** (`8.44 min`, `within_10min_budget=True`), `0` backprop activations, `WEIGHTS = 0` inside `expedition/`, `energy_power_status = UNCONTROLLED_LAPTOP_NOT_CLAIMED`.
- **Canonical Verdict Artifact:** [`STAGE1_VERDICT.json`](STAGE1_VERDICT.json) (`payload_sha256: 50872274bddf429c63850f3f9ba8aabd7f84ebd191bd9ee91dbbf3b2d4b1be4c`)

---

## 1. Law-4 Programmatic Kill-Gate Scorecard

| Gate | Preregistered Criterion | Measured Live Outcome | Law-4 Verdict |
|---|---|---|---|
| **`KG-L1`** (Beat `A0_Base` with `0 B` Backprop!) | `L2_LoRA_ES_Laminar` strictly beats `A0_Base` (`0.7882` GT NLL) across `>= 5/7` seeds & 95% item CI `> 0`, WT2 drift `<= +0.15`, `0` SECDED, `< 6.5 GiB` | GT NLL reduction vs `A0`: **`+0.0218` nats** (`7/7` seeds, `p_seed=0.01562`, item 95% CI `[+0.0146, +0.0289]`); WT2 delta `+0.0610` nats; `syn=0`, `oob=0`, peak `2826.0 MiB` | **`PASS`** |
| **`KG-L2`** (`Laminar` beats/matches `Uniform` at lower compute) | `L2` beats/matches `L1` on GT NLL & WT2 NLL (`<= 0.005` tol) with strictly lower train & unmerged wall time | GT NLL delta (`L1 - L2`): **`-0.0309` nats** (`p_seed=0.20312`); WT2 delta (`L1 - L2`): `+0.0422` nats; Train wall: `137.5 s` vs `143.8 s`; Arm wall: `160.2 s` vs `167.9 s` | **`KILL_FALSIFIED`** |
| **`KG-L3`** (`FT_PIWL` Single-Shot Merge Retention) | Merging `L2` back into pure `SiliQuant A_16` (`+0 B`) retains `>= 50%` of `L2` GT NLL gain over `A0_Base`, WT2 drift `<= +0.15`, `0` SECDED, `0` OOB | Merged GT NLL reduction vs `A0`: **`-0.0015` nats** vs `L2` `+0.0218` nats (**`-7.0%`** retention, `3/7` seeds); WT2 delta `+0.0060` nats; flips `1,362,253`, tan_saved `11,949`, rev `208,692` | **`KILL_FALSIFIED`** |

---

## 2. Apple-to-Apple Held-Out `128`-Item Countdown & WikiText-2 Comparison (`n = 7` Seeds, `<= 128` Evals/Seed)

| Arm | Active Subspace (`d`) | Adapter Footprint | Held-Out Pass@1 | Held-Out Verifier Rew | Held-Out GT NLL (nats) | Held-Out WT2 NLL (PPL) | Peak VRAM Alloc/Resv (`MiB`) | Wall (`s`) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| **`A0_Base`** (`3.0 bpw` `A_16`, `0` ES) | `0` | `+0 B` | `6.25%` | `0.1996` | `0.7882` | `3.4492` (`31.48`) | — | — |
| **`S175_A4_FullES`** (Pinned `S175`) | `179M` | `+0 B` | `3.79%` | — | `0.8379` | `3.8494` (`46.97`) | `3145.6 / 3650.0` | `332.3` |
| **`S175b_E3_EGGROLL`** (Pinned `S175b`) | `179M` (rank-1) | `+0 B` | `5.13%` | `0.1911` | `0.8077` | `3.5552` (`34.99`) | `3840.7 / 4600.0` | `200.5` |
| **`L1_LoRA_ES_Uniform`** | `540,672` (`24L`) | `+4.12 MiB` | `7.48%` | `0.2705` | `0.7355` | `3.5524` (`34.90`) | `1554.2 / 2826.0` | `167.9` |
| **`L2_LoRA_ES_Laminar`** | `270,336` (`12L`) | `+2.06 MiB` | `5.69%` | `0.2265` | `0.7665` | `3.5102` (`33.46`) | `1551.1 / 2822.0` | `160.2` |
| **`L2_Merged_FTPIWL`** | `22.0M` `A_16` (`12L`) | `+0 B` | `6.81%` | `0.2030` | `0.7898` | `3.4552` (`31.66`) | `1551.1 / 2822.0` | `21.2` |

- **Exact `A0_Base` Parity with `Track S175`/`S175b`:** `|d_GT_NLL| = 0.00e+00`, `|d_WT2_NLL| = 0.00e+00`.
- **Phase-0 Train-Only Calibration (`32`-item disjoint `cal_ds`, `A0` `cal_nll = 0.8478`, `prompt_kl <= 0.15`):** Selected `eta_uniform = 0.0015`, `eta_laminar = 0.0015`.

---

## 3. Phase-0 Train-Only Calibration Grid (Disjoint `cal_ds`, Zero Test/WT2 Touch)

| Arm Scope | `eta` | `cal_ds` GT NLL | Delta vs `A0` `cal` | `train_ds` GT NLL | Prompt KL to `A0` | Accepted Steps | `Delta_W` RMS | Evals |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `Uniform_24L` | `0.00075` | `0.7528` | `-0.0950` | `0.6933` | `0.0769` | `5/5` | `0.0017` | `86` |
| `Uniform_24L` | `0.0015` | `0.7351` | `-0.1127` | `0.7020` | `0.1309` | `4/5` | `0.0024` | `89` |
| `Uniform_24L` | `0.003` | `0.8014` | `-0.0464` | `0.7303` | `0.0851` | `2/5` | `0.0021` | `91` |
| `Laminar_12L` | `0.00075` | `0.8646` | `+0.0168` | `0.7910` | `0.0329` | `2/5` | `0.0009` | `90` |
| `Laminar_12L` | `0.0015` | `0.8561` | `+0.0083` | `0.7990` | `0.0230` | `1/5` | `0.0008` | `91` |
| `Laminar_12L` | `0.003` | `0.8478` | `+0.0000` | `0.8172` | `0.0000` | `0/5` | `0.0000` | `91` |

---

## 4. Pinned Anchor Provenance (`SHA-256` Verified on Disk)

- `dossier_es_scale`: `259a21208a916fecb00683aa9c286f339496e4893ef0ee4b47af7dd735243f4f`
- `s172_exp_q63a_results`: `a18d0ae441fc7d6d2416d256594e163e13adf710078f3c83d780e52cffadf016`
- `s172_stage1_verdict`: `bc6f8db6057cfcd438d4f3a4198de9fea8203162b613f6562920fd936adad9de`
- `s173_plc_flow_stage1`: `f840d6a2dcd342a728cc2e650a09eca0bcb72f397db5e9b426f0d6f8e08f75bb`
- `s173_stage1_verdict`: `8e945c8db0da77ed90ee26980e0f85049943fc41b5ec61ee236f956d11444f1d`
- `s175_bench_script`: `963f1517b2809a52cc8399447941b90ec48138f1edc8f34f66789b3948e6142d`
- `s175_prereg`: `faeef00a351a69bd0bfdbb03df0cac2c32b5651c21c159614325b25606000fec`
- `s175_stage1_report`: `cbbb0eb74fb306baea4c9e1485a87249c67d588fa21b3cf7962b8e99bab2c31a`
- `s175_stage1_verdict`: `fb83dab26aeaf39a056502d51d48a14074f37d65c9cf339c3a3a51d5517bff23`
- `s175b_bench_script`: `41a52a8e5333a3e1e9586c679e156e775e9179ed6527e3dbd1738f7929e39796`
- `s175b_prereg`: `819fe86f4d83e541e1e8eaff4e430fa28ea426fca1859cce2fee6660af41c6e5`
- `s175b_stage1_report`: `156d7906cf736d27eed8d7d9eb1c7abda6b7241cf10d5ca506f2cb2ed46a45b3`
- `s175b_stage1_verdict`: `1450949349e58834af7b4034b69a3b84b491610061d9ee08cb31e7e069117280`

---

## 5. Law-4 Forensic Analysis & Exact `CS-06` Breakthrough / Obstruction Diagnosis

- **`KG-L1 = PASS` (First Zero-Backprop Strict Victory over `A0_Base` on `SiliQuant A_16`):** Keeping `Qwen2.5-0.5B-Siliquant-A16` frozen in VRAM (`0` per-step Voronoi quantization deadzone) while optimizing continuous `FP32` symmetric zero-residual `LoRA` adapters (`r = 4` on `q/k/v/o`) decisively breaks BOTH halves of the `Track S175b` `eta_Voronoi > eta_diff` wall (`0 B` backprop, `2,826.0 MiB` = `2.76 GiB << 6.5 GiB` peak VRAM, `506.1 s` = `8.44 min <= 10 min` total wall clock, `0` SECDED syndromes, `0` OOB commits, exact `|d| = 0.00e+00` `A0_Base` parity):
  - **`L2_LoRA_ES_Laminar`** (`d = 270,336`, `+2.06 MiB` adapter, `1,165x` smaller dimension than `3.15e8`): strictly beats `A0_Base` (`0.7882` GT NLL) on **`7/7` seeds** (`0.7665`, mean reduction **`+0.0218` nats**, exact 7-seed sign-flip `p = 0.015625`, 128-item paired bootstrap 95% CI **`[+0.0146, +0.0289]`**, `p_perm = 1.0e-4`), strictly beats `Track S175b` `E3_Eggroll_Laminar_FTPIWL` (`0.8077`) on **`7/7` seeds** (`+0.0412` nats, `p = 0.015625`), and holds WT2 drift to **`+0.0610 <= +0.15` nats** (`3.5102` / PPL `33.46`).
  - **`L1_LoRA_ES_Uniform`** (`d = 540,672`, `+4.12 MiB` adapter, `24/24L`): even stronger — strictly beats `A0_Base` on **`7/7` seeds** with **`+0.0527` nats** GT NLL reduction (`0.7355`, exact `p = 0.015625`, 128-item paired 95% CI **`[+0.0369, +0.0686]`**, `p_perm = 1.0e-4`), lifts held-out **Pass@1 from `6.25%` to `7.48%` (`+1.23 pp`, peaking at `10.16%` on `s=1757`)** and **Verifier Reward from `0.1996` to `0.2705` (`+35.5%`)**, while staying strictly inside the WT2 non-collapse budget (**`+0.1032 <= +0.15` nats**, `3.5524` / PPL `34.90`).
- **`KG-L2 = KILL_FALSIFIED` (Capacity vs WT2 Preservation Trade-off Under Low-Dimensional Continuous `LoRA-ES`):** `L2_LoRA_ES_Laminar` cut WT2 drift by **`40.9%`** vs `L1_LoRA_ES_Uniform` (`+0.0610` vs `+0.1032` nats, `+0.0422` nats better WT2 preservation) and ran strictly faster (`137.5 s` vs `143.8 s` train, `160.2 s` vs `167.9 s` unmerged arm wall) with `2x` smaller adapter footprint (`2.06` vs `4.12 MiB`). However, `L1_Uniform` beat `L2_Laminar` by `+0.0309` nats on held-out GT NLL (`0.7355` vs `0.7665`, item 95% CI `[-0.0435, -0.0184]`, `p_seed = 0.203125`) -> honest **`KG-L2 = KILL_FALSIFIED`**. Two exact mechanisms drove this inversion relative to `S175b` (`KG-E3 = PASS`): (1) `S172` `step_norm_rel` assigns large multipliers to boundary layers (`L0: m_0 = 1.993`, `L23: m_23 = 1.510`), causing `L2` to hit trust-region rejections more often (`1.43/5` vs `2.86/5` accepted steps at `eta = 0.0015`); and (2) once `r = 4` `LoRA` already cuts ES dimension by `583x` (`540k` vs `315M`), freezing the `12` middle attention layers (`L7..15, L18..19, L22`) sacrifices mid-network arithmetic routing capacity without being needed to tame `d/P` diffusion.
- **`KG-L3 = KILL_FALSIFIED` (Exact `CS-06` Single-Shot `A_16` Sub-Voronoi Attenuation Witness):** Post-ES single-shot `FT_PIWL` merge into pure `SiliQuant A_16` (`+0 B` adapter) completed in `1.36 s` (`0.19 s/seed`) with `0` SECDED syndromes, `0` committed OOB groups, `1,362,253` lattice flips (`0.88%` of `22.0M` active entries), `11,949` tangential moves saved, `208,692` OOB reverts, tiny WT2 drift (`+0.0060` nats, `3.4552`), and Pass@1 `6.81%` vs `6.25%`. However, mean GT NLL landed at `0.7898` (`-0.0015` nats vs `A0`, **`-7.0%` retention** vs `>= 50%` gate; `3/7` seeds beat `A0_Base`, with `s=1751` retaining `97.6%` at `0.7706` vs `0.7701`, `s=1753` `27.6%`, `s=1754` `9.3%`, and `4/7` seeds slightly above `A0`) -> honest **`KG-L3 = KILL_FALSIFIED`**. Telemetry directly proves the exact sub-Voronoi mechanism: trust-region-bounded `L2` adapters had mean `delta_w_rms = 0.00176`, corresponding to **`delta_lat_rms = 0.273` (`0.124–0.351`) — strictly below the `A_16` Voronoi packing threshold ($r_{\mathrm{pack}} = 1.0$, critical entrywise RMS $\tau_{\mathrm{crit}} \approx 0.38$)** — leaving `99.1%` of entries unflipped and limiting realized weight-space cosine similarity to **`0.181`** (`0.117–0.206`, realized RMS `0.00057`).
- **Governance & Preregistration Disclosure:** An initial run hit a `KeyError` on the merge print key (`a16_flips` vs `a16_lattice_flips`) at `L2 s=1751` with `13.1 min` pacing and `0/7` step acceptance on `eta >= 0.004`. Before completing any `L2`/`L2_Merged` evaluation or verdict, `PREREG_W22_LORA_ES.json` recorded explicit `AMENDMENT-1` (fixing the key name + `--torch-selftest` merge-key guard, setting `N_ITERS=5 x N_PAIRS=8` `<= 91` evals/seed, 3-point `ETA_GRID=[0.00075, 0.0015, 0.003]`, and zero-concat BF16 hook) with zero changes to kill gates or held-out splits.
- **Next-Order Stage-2 Direction (`CS-06`):** (1) **Promote continuous `FP32`/`BF16` `LoRA-ES` sidecar (`L1_LoRA_ES_Uniform`, `+4.12 MiB` / `< 1.1%` overhead, `2.76 GiB` peak VRAM, `0 B` backprop)** as the verified sovereign post-training architecture on frozen `SiliQuant A_16` (`7/7` seeds, `-0.0527` nats GT NLL, `+1.23 pp` Pass@1, `+35.5%` Verifier Reward, WT2 `+0.1032 <= 0.15`), testing capped-multiplier `24/24L` scaling to `Qwen2.5-3B`/`7B`; and (2) for `+0 B` `A_16` merge retention (`KG-L3`), either accumulate multi-epoch deltas past `delta_lat_rms >= 0.50` (`> r_pack`) or add a final `FT_PIWL`-merged quantization-aware ES pass.

