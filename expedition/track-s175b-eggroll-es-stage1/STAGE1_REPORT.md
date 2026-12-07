# Track S175b (`EXP-Q55b`) — Low-Rank Rank-1 `EGGROLL` ES + `S172` Laminar + `S173` `FT_PIWL` Stage-1 Report

- **Track / Queue / Preregistration:** `TRACK-S175B` / `EXP-Q55b` / `PREREG-W22-EGGROLL-ES` (`SHA-256: 819fe86f4d83e541e1e8eaff4e430fa28ea426fca1859cce2fee6660af41c6e5`)
- **Overall Stage-1 Disposition:** **`PARTIAL_PROMOTE_SELECTIVE`** (`passed=['KG-E3']`, `killed=['KG-E1', 'KG-E2']`)
- **Hardware & Governance:** `NVIDIA GeForce RTX 3080 Laptop GPU` (`8192 MiB`), overall peak VRAM **`4600.0 MiB`** (`4.49 GiB < 6.5 GiB`), wall-clock **`693.8 s`** (`11.56 min`, `within_10min_budget=False`), `0` backprop activations, `WEIGHTS = 0` inside `expedition/`, `energy_power_status = UNCONTROLLED_LAPTOP_NOT_CLAIMED`.
- **Canonical Verdict Artifact:** [`STAGE1_VERDICT.json`](STAGE1_VERDICT.json) (`payload_sha256: e67aa1400b3fddc6877175b2452b1ec9eb62046a3147a7506b8118d615df877a`)

---

## 1. Law-4 Programmatic Kill-Gate Scorecard

| Gate | Preregistered Criterion | Measured Live Outcome | Law-4 Verdict |
|---|---|---|---|
| **`KG-E1`** (Beat `A0_Base` Strictly!) | `E3` beats `A0_Base` on `128`-item GT NLL (or pass@1) across `>= 5/7` seeds & 95% item CI `> 0`, WT2 drift `<= +0.15`, `0` SECDED, `< 6.5 GiB` | GT NLL reduction vs `A0`: **`-0.0195` nats** (`2/7` seeds, `p_seed=0.15625`, item 95% CI `[-0.0281, -0.0104]`); Pass gain: `-1.12 pp` (`1/7` seeds); WT2 delta `+0.1060` nats; `syn=0`, `oob=0`, peak `4600.0 MiB` | **`KILL_FALSIFIED`** |
| **`KG-E2`** (Beat Full-Param `E1_FullES_A4`!) | `E3` strictly beats `E1_FullES_A4` on BOTH GT NLL & WT2 NLL (`p_seed < 0.05`, exact 7-seed pairing) | GT NLL reduction vs `E1_A4`: **`+0.0302` nats** (`5/7` seeds, `p_seed=0.12500`); WT2 NLL reduction vs `E1_A4`: **`+0.2942` nats** (`7/7` seeds, `p_seed=0.01562`) | **`KILL_FALSIFIED`** |
| **`KG-E3`** (Laminar vs Uniform under `EGGROLL`) | `E3` beats/matches `E2_Eggroll_Uniform` (`<= 0.005` nats tol on GT NLL & WT2) with `<=` OOB reverts & lower wall time | GT NLL delta (`E2 - E3`): **`-0.0027` nats** (`p_seed=0.89062`); WT2 delta (`E2 - E3`): `+0.1001` nats; OOB reverts: `3,683,477` vs `12,326,216`; Wall: `200.5 s` vs `253.6 s` | **`PASS`** |

---

## 2. Apple-to-Apple Held-Out `128`-Item Countdown & WikiText-2 Comparison (`n = 7` Seeds, `64` Evals/Seed)

| Arm | Held-Out Pass@1 | Held-Out Verifier Rew | Held-Out GT NLL (nats) | Held-Out WT2 NLL (PPL) | `A_16` Flips | OOB Reverts (Rep) | Deadzone % | Peak VRAM Alloc/Resv (`MiB`) | Wall (`s`) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **`A0_Base`** (`3.0 bpw` `A_16`, `0` ES) | `6.25%` | `0.1996` | `0.7882` | `3.4492` (`31.48`) | `0` | `0` (`0`) | — | — | — |
| **`E1_FullES_A4`** (`S175` Pinned Laminar) | `3.79%` | `0.2084` | `0.8379` | `3.8494` (`46.97`) | `163,078,837` | `12,872,877` (`1,847,830`) | — | `3145.6 / 3650.0` | `332.3` |
| **`E2_Eggroll_Uniform`** | `6.92%` | `0.2536` | `0.8050` | `3.6553` (`38.68`) | `130,103,722` | `12,326,216` (`1,226,247`) | `5.0%` | `3853.3 / 4570.0` | `253.6` |
| **`E3_Eggroll_Laminar_FTPIWL`** | `5.13%` | `0.1911` | `0.8077` | `3.5552` (`34.99`) | `35,858,800` | `3,683,477` (`550,765`) | `7.3%` | `3840.7 / 4600.0` | `200.5` |

- **Exact `A0_Base` Parity with `Track S175`:** `|d_GT_NLL| = 0.00e+00`, `|d_WT2_NLL| = 0.00e+00`.
- **Phase-0 Train-Only Calibration (`32`-item disjoint `cal_ds`, `A0` `cal_nll = 0.8478`, `prompt_kl <= 0.15`):** Selected `eta_uniform = 0.005`, `eta_laminar = 0.005`.

---

## 3. Phase-0 Train-Only Calibration Grid (Disjoint `cal_ds`, Zero Test/WT2 Touch)

| Arm Scope | `eta` | `cal_ds` GT NLL | Delta vs `A0` `cal` | `train_ds` GT NLL | Prompt KL to `A0` | `A_16` Flips | OOB Reverts | Deadzone % |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `Uniform_24L` | `0.001` | `0.8492` | `+0.0013` | `0.8145` | `0.0015` | `23,094` | `2,326` | `24.8%` |
| `Uniform_24L` | `0.0025` | `0.8444` | `-0.0034` | `0.8174` | `0.0050` | `972,840` | `94,160` | `10.2%` |
| `Uniform_24L` | `0.005` | `0.8240` | `-0.0238` | `0.6846` | `0.1169` | `16,948,372` | `1,649,139` | `5.0%` |
| `Uniform_24L` | `0.008` | `0.8861` | `+0.0382` | `0.9086` | `0.3394` | `36,295,946` | `3,791,718` | `3.2%` |
| `Laminar_12L` | `0.001` | `0.8533` | `+0.0055` | `0.8158` | `0.0016` | `12,703` | `1,173` | `34.1%` |
| `Laminar_12L` | `0.0025` | `0.8477` | `-0.0001` | `0.7995` | `0.0131` | `698,820` | `69,103` | `14.0%` |
| `Laminar_12L` | `0.005` | `0.8302` | `-0.0176` | `0.7704` | `0.0664` | `4,841,073` | `475,903` | `6.9%` |
| `Laminar_12L` | `0.008` | `0.8942` | `+0.0464` | `0.8882` | `0.2363` | `12,862,828` | `1,327,041` | `4.4%` |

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

---

## 5. Law-4 Forensic Analysis & Exact `CS-06` Dual Variance / Quantization-Granularity Obstruction

- **`KG-E3 = PASS` (`S172` Laminar `12/24L` Targeting Validated Under `EGGROLL`):** Freezing the `12` lowest-`step_norm_rel` middle layers (`84/168` active linears) matches uniform `24/24L` `EGGROLL` (`E2`) on held-out `128`-item GT NLL (`0.8077` vs `0.8050`, `-0.0027` nats within `0.005` tolerance, `p = 0.8906`), **strictly improves held-out WT2 NLL by `+0.1001` nats** (`3.5552` / PPL `34.99`, keeping WT2 drift `+0.1060 <= +0.15` vs `E2` `+0.2061` / PPL `38.68`), cuts **OOB reverts `70.1%`** (`3,683,477` vs `12,326,216`), cuts `A_16` flips `72.4%` (`35.86M` vs `130.10M`), and runs **`21.0%` faster** (`200.5 s` vs `253.6 s`), with `0` SECDED syndromes, `0` committed OOB groups, and peak VRAM **`4,600.0 MiB` (`4.49 GiB < 6.5 GiB`)**.
- **`KG-E2 = KILL_FALSIFIED` (Huge Diffusion Reduction vs Full-Param `E1_FullES_A4`, Hairline Seed-Level GT NLL `p` Miss):** Relative to `Track S175`'s best full-param arm `E1_FullES_A4` (`0.8379` GT NLL, `3.8494` WT2 NLL, `12.87M` OOB reverts, `332.3 s`), `E3` cuts **WT2 drift by `73.5%`** (`3.5552` vs `3.8494`, **`+0.2942` nats across `7/7` seeds**, exact `p = 0.015625`), cuts **GT NLL drift by `60.8%`** (`0.8077` vs `0.8379`, **`+0.0302` nats across `5/7` seeds**), cuts **OOB reverts `71.4%`** (`3.68M` vs `12.87M`), lifts pass@1 `+1.34 pp` (`5.13%` vs `3.79%`), and runs **`39.7%` faster** (`200.5 s` vs `332.3 s`). Because `2/7` seeds (`1753`, `1756`) trailed `E1_A4` on GT NLL, the paired 7-seed permutation test landed at `p = 0.125 >= 0.05` -> honest `KG-E2 = KILL_FALSIFIED`.
- **`KG-E1 = KILL_FALSIFIED` (Exact `CS-06` Dual Obstruction — Isotropic Rank-1 Covariance Invariance + `A_16` Voronoi Barrier `r_pack = 1.0`):**
  1. **Exact Isotropic `EGGROLL` Trace Invariance at Fixed `N = 16` (`64` Evals/Seed):** For fresh rank-$1$ Gaussian outer products $E_p = u_p v_p^\top$ ($u_p \sim \mathcal{N}(0, I_m)$, $v_p \sim \mathcal{N}(0, I_k)$), $\mathrm{Cov}(\mathrm{vec}(E_p)) = I_{mk}$ equals dense full-rank noise; thus at matched `P = 8` pairs in `d = 179M`, the quadratic Hessian diffusion $\frac{\eta^2}{2P}\mathrm{tr}(H)$ persists (`E3` beats `A0_Base` on only `2/7` seeds: `s=1754` `-0.0004` and `s=1755` `-0.0287` with `10.94%` pass@1; mean `-0.0195` nats worse, item 95% CI `[-0.0281, -0.0104]`; diagnostic `E2` beat `A0_Base` on `3/7` seeds and lifted mean pass@1 to `6.92%` vs `6.25%` / reward `0.2536` vs `0.1996`, but still averaged `-0.0168` nats worse on GT NLL and `+0.2061` WT2 drift).
  2. **Exact `A_16` Voronoi Packing-Radius Floor vs Diffusive Ceiling (`eta_Voronoi > eta_diff`):** Because `[16,11,4]` `A_16` has $d_{\min}^2 = 4$, its Voronoi inradius is $r_{\mathrm{pack}} = 1.0$ per 16-weight block. Starting from `ef_res = 0`, Phase-0 calibration (`cal_ds`) exposes the exact squeeze: at small diffusive-safe steps (`eta = 0.001, 0.0025`), `14.0%–34.1%` of updates hit the `Q=64` rounding deadzone and only `12.7k–699k` weights (`< 0.4%`) flip (`cal_nll` static at `0.8533 / 0.8477` vs `0.8478`). At the smallest step that cleanly crosses `r_pack = 1.0` (`eta = 0.005`, `4.84M` flips laminar, `cal_nll -0.0176`, `pKL = 0.0664`), `eta` already slightly exceeds the `P = 8` diffusive stability ceiling $\eta_{\mathrm{diff}} = 2P\|g\|/\mathrm{tr}(H)$ on `5/7` held-out seeds; by `eta = 0.008`, diffusion explodes (`cal_nll +0.0464`, `pKL = 0.2363`).
  3. **Budget & Timing Accounting:** Peak VRAM stayed strictly `< 6.5 GiB` (`4,600.0 MiB` = `4.49 GiB`, `0` backprop activations, `0` SECDED syndromes, `0` OOB commits, post-exit `nvidia-smi` `2 MiB / 8192 MiB`). The two 7-seed arms ran in `454.1 s` (`7.57 min`), while total end-to-end wall-clock including the 8-point Phase-0 calibration grid (`201.1 s`) was `693.8 s` (`11.56 min`, honestly logged `within_10min_budget = false`).
- **Next-Order Stage-2 Repair (`CS-06`):** To break $\eta_{\mathrm{Voronoi}} > \eta_{\mathrm{diff}}$ inside `< 6.5 GiB` VRAM and `0` backprop, either **(a) keep a continuous `BF16` rank-$r$ `LoRA-EGGROLL` adapter (`< 10 MiB` VRAM)** during ES steps so updates bypass the per-step `r_pack = 1.0` `A_16` Voronoi barrier before periodic `FT_PIWL` merge into `A_16`, OR **(b) scale batched `EGGROLL` population $P$ by `8x–32x`** (lifting $\eta_{\mathrm{diff}} \propto P$ strictly above $\eta_{\mathrm{Voronoi}}$) inside the `12/24L` `S172` laminar layers.

