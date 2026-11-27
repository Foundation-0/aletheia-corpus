# Track S175d (`EXP-Q55d`) — Scaling Zero-Backprop `LoRA-ES` to Full `28/28L` `Qwen2.5-1.5B-Siliquant-A16-BlockH4` (`< 6.5 GiB` VRAM) + Portal 216 Mid-Stack Ablation Stage-1 Report

- **Track / Queue / Preregistration:** `TRACK-S175D` / `EXP-Q55d` / `PREREG-W22-1P5B-LORA-ES` (`SHA-256: 9851ce4a669309e896c6d960b305319afc8146597ba8bcf4efdebfcfd151132b`)
- **Overall Stage-1 Disposition:** **`PROMOTE_TO_STAGE2`** (`passed=['KG-1p5B-1', 'KG-1p5B-2']`, `killed=[]`)
- **Hardware & Governance:** `NVIDIA GeForce RTX 3080 Laptop GPU` (`8192 MiB`), overall peak VRAM **`5214.0 MiB`** (`5.09 GiB < 6.5 GiB`, alloc `4291.1 MiB`), wall-clock **`562.6 s`** (`9.38 min`, `within_12min_budget=True`), `0 B` backprop activations, `0` SECDED syndromes across all `81,887,232` `A_16` blocks (pre & post), `WEIGHTS = 0` inside `expedition/`, `energy_power_status = UNCONTROLLED_LAPTOP_NOT_CLAIMED`.
- **Canonical Verdict Artifact:** [`STAGE1_VERDICT.json`](STAGE1_VERDICT.json) (`payload_sha256: 117e5d2e0715aeb422ba87f9045a835fb39b2298a66d03f01a7a5ae7f7edbee0`)

---

## 1. Law-4 Programmatic Kill-Gate Scorecard

| Gate | Preregistered Criterion | Measured Live Outcome | Law-4 Verdict |
|---|---|---|---|
| **`KG-1p5B-1`** (Strict Zero-Backprop Victory on `1.5B` `< 6.5 GiB`) | `B1_LoRA_ES_Uniform_28L` (or `B2`) strictly beats `B0_Base_1p5B` (`0.5341` GT NLL) across `5/5` seeds (`p_1sided=0.03125`) & item 95% CI `> 0`, WT2 drift `<= +0.15`, sidecar `< 10 MiB`, peak `< 6.5 GiB`, `0` SECDED, `0 B` backprop | `B1`: **`+0.0489` nats** (`5/5` seeds, `p_1s=0.03125`, CI `[+0.0378, +0.0605]`, WT2 `+0.0800`); `B2`: **`+0.0619` nats** (`5/5` seeds, `p_1s=0.03125`, CI `[+0.0499, +0.0748]`, WT2 `+0.0345`); peak `5214.0 MiB`, `syn=0` | **`PASS`** |
| **`KG-1p5B-2`** (Portal 216 Mid-Stack Band Efficiency) | `B2_LoRA_ES_MidStack_P216` (`14/28L`, `L10..23`) retains `>= 75%` of `B1`'s GT NLL gain at strictly lower WT2 drift (`<= +0.15`) and strictly lower train & arm wall time | Retention: **`126.6%`** (`+0.0619` vs `+0.0489` nats); WT2 drift: `+0.0345` vs `+0.0800` (`B1-B2=+0.0455`); Train wall: `164.5 s` vs `170.5 s`; Arm wall: `189.9 s` vs `198.1 s` | **`PASS`** |

---

## 2. Held-Out `128`-Item Countdown & WikiText-2 Comparison (`n = 5` AB/BA Seeds, `<= 57` Evals/Seed)

| Arm | Active Subspace (`d`) | Adapter Footprint | Held-Out Pass@1 | Held-Out Verifier Rew | Held-Out GT NLL (nats) | Held-Out WT2 NLL (PPL) | Peak VRAM Alloc/Resv (`MiB`) | Train / Arm Wall (`s`) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| **`B0_Base_1p5B`** (`4.5 bpw` `A_16`, `28/28L`, `0` ES) | `0` | `+0 B` | `7.03%` | `0.3434` | `0.5341` | `2.6423` (`14.04`) | `3767.5 / —` | `— / 5.2` |
| **`B1_LoRA_ES_Uniform_28L`** | `1,089,536` (`28/28L`) | `+8.31 MiB` | `7.97%` | `0.3485` | `0.4852` | `2.7223` (`15.21`) | `4291.1 / 5214.0` | `170.5 / 198.1` |
| **`B2_LoRA_ES_MidStack_P216`** | `544,768` (`14/28L`, `L10..23`) | `+4.16 MiB` | `8.91%` | `0.3618` | `0.4722` | `2.6767` (`14.54`) | `4291.1 / 5214.0` | `164.5 / 189.9` |

- **Cross-Scale Context (`Track S175c` `0.5B` Pinned Reference):** `0.5B` `A0_Base` GT NLL `0.7882` -> `L1_Uniform` `0.7355` (`+0.0527` nats, Pass@1 `6.25%` -> `7.48%`, peak `2826.0 MiB`).
- **Phase-0 Train-Only Calibration (`32`-item disjoint `cal_ds`, `B0` `cal_nll = 0.6212`, `prompt_kl <= 0.15`):** Selected `eta_B1 = 0.002`, `eta_B2 = 0.002`.

---

## 3. Per-Seed Results (`SEEDS = [1751..1755]`, AB/BA Thermal-Balanced Interleaving)

| Arm | Seed | Slot | Pass@1 | Verifier Rew | GT NLL (dB0) | WT2 NLL (dB0) | Prompt KL | Accepted | `Delta_W` RMS | Evals | Train / Arm (`s`) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `B1_LoRA_ES_Uniform_28L` | `1751` | `0` | `7.81%` | `0.3586` | `0.5015` (`-0.0326`) | `2.7174` (`+0.0751`) | `0.0300` | `4/4` | `0.0036` | `54` | `34.7 / 40.5` |
| `B1_LoRA_ES_Uniform_28L` | `1752` | `1` | `8.59%` | `0.3645` | `0.4878` (`-0.0463`) | `2.7411` (`+0.0989`) | `0.0445` | `4/4` | `0.0040` | `53` | `33.8 / 38.9` |
| `B1_LoRA_ES_Uniform_28L` | `1753` | `0` | `6.25%` | `0.3136` | `0.5014` (`-0.0327`) | `2.6986` (`+0.0564`) | `0.0441` | `4/4` | `0.0040` | `53` | `33.6 / 38.7` |
| `B1_LoRA_ES_Uniform_28L` | `1754` | `1` | `8.59%` | `0.3572` | `0.4554` (`-0.0787`) | `2.7320` (`+0.0898`) | `0.0676` | `4/4` | `0.0040` | `53` | `34.3 / 40.2` |
| `B1_LoRA_ES_Uniform_28L` | `1755` | `0` | `8.59%` | `0.3487` | `0.4799` (`-0.0542`) | `2.7220` (`+0.0798`) | `0.0709` | `4/4` | `0.0040` | `53` | `34.2 / 39.8` |
| `B2_LoRA_ES_MidStack_P216` | `1751` | `1` | `7.03%` | `0.3551` | `0.4750` (`-0.0591`) | `2.6688` (`+0.0266`) | `0.0254` | `4/4` | `0.0040` | `53` | `32.9 / 37.7` |
| `B2_LoRA_ES_MidStack_P216` | `1752` | `0` | `10.94%` | `0.3709` | `0.4821` (`-0.0520`) | `2.7010` (`+0.0587`) | `0.0182` | `4/4` | `0.0040` | `53` | `32.6 / 37.5` |
| `B2_LoRA_ES_MidStack_P216` | `1753` | `1` | `9.38%` | `0.3652` | `0.4687` (`-0.0654`) | `2.6573` (`+0.0150`) | `0.0257` | `4/4` | `0.0040` | `53` | `32.9 / 38.3` |
| `B2_LoRA_ES_MidStack_P216` | `1754` | `0` | `8.59%` | `0.3543` | `0.4732` (`-0.0609`) | `2.6864` (`+0.0441`) | `0.0228` | `4/4` | `0.0040` | `53` | `33.0 / 38.6` |
| `B2_LoRA_ES_MidStack_P216` | `1755` | `1` | `8.59%` | `0.3633` | `0.4620` (`-0.0721`) | `2.6702` (`+0.0279`) | `0.0271` | `4/4` | `0.0040` | `53` | `33.0 / 37.8` |

---

## 4. Phase-0 Train-Only Calibration Grid (Disjoint `cal_ds`, Zero Test/WT2 Touch)

| Arm Scope | `eta` | `cal_ds` GT NLL | Delta vs `B0` `cal` | `train_ds` GT NLL | Prompt KL to `B0` | Accepted Steps | `Delta_W` RMS | Evals |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `B1_Uniform_28L` | `0.0005` | `0.5926` | `-0.0286` | `0.5903` | `0.0038` | `3/3` | `0.0009` | `40` |
| `B1_Uniform_28L` | `0.001` | `0.5713` | `-0.0499` | `0.5589` | `0.0103` | `3/3` | `0.0017` | `40` |
| `B1_Uniform_28L` | `0.002` | `0.5384` | `-0.0828` | `0.5160` | `0.0314` | `3/3` | `0.0035` | `40` |
| `B2_MidStack_P216_14L` | `0.0005` | `0.5924` | `-0.0288` | `0.5883` | `0.0015` | `3/3` | `0.0009` | `40` |
| `B2_MidStack_P216_14L` | `0.001` | `0.5627` | `-0.0585` | `0.5588` | `0.0035` | `3/3` | `0.0017` | `40` |
| `B2_MidStack_P216_14L` | `0.002` | `0.5240` | `-0.0972` | `0.5074` | `0.0124` | `3/3` | `0.0035` | `40` |

---

## 5. Pinned Anchor Provenance (`SHA-256` Verified on Disk)

- `portal216_dossier`: `867449dc2a803ed151162f5c0d5e0a2fef2e8d9f616e276d8bbc22b3bde26757`
- `portal216_interpose`: `01bf381dfc570ecae60f91a0d6931f4eff8923d8e7dfb7c42ddafe43e635f85e`
- `s171_stage1_verdict`: `99b095bb8e07a93c934670591a658686764cabcab71d50320e769bf65d8adbd3`
- `s172_exp_q63a_results`: `a18d0ae441fc7d6d2416d256594e163e13adf710078f3c83d780e52cffadf016`
- `s172_stage1_verdict`: `bc6f8db6057cfcd438d4f3a4198de9fea8203162b613f6562920fd936adad9de`
- `s175_stage1_verdict`: `fb83dab26aeaf39a056502d51d48a14074f37d65c9cf339c3a3a51d5517bff23`
- `s175b_stage1_verdict`: `1450949349e58834af7b4034b69a3b84b491610061d9ee08cb31e7e069117280`
- `s175c_bench_script`: `50af2516d47d40115176b64d3b0730b0fdfa5d8c9a3e5683471a7e7aa4129680`
- `s175c_prereg`: `e223520141756b070b0ff9a298a5cfd5c999b76d31af7ce08e8711973b3eb1b0`
- `s175c_stage1_report`: `cb0e78d429e0f59e79891cb7349715b28b30908dbcfd135e24969f6003e87d42`
- `s175c_stage1_verdict`: `0a6e7bd8ae33e5e4ab48d121de3e6534d69485029b7fa60edb950ab762565ff5`
- `siliquant_1p5b_receipt`: `65f5628258929fbbdecab38a7c861d0f7a863ddb6a315e929741faa9d59744f9`
- `model_safetensors_1p5b_siliquant`: `3dce94e402ce4a23c36a47d0a1187b5f7242ddb5c87a09d27925c048822d97a4`

---

## 6. Law-4 Forensic Analysis & `S175c × Portal 216` Breakthrough Mechanism

- **`KG-1p5B-1 = PASS` (Zero-Backprop Scaling Victory on Full `28/28L` `Qwen2.5-1.5B-Siliquant-A16-BlockH4` Strictly `< 6.5 GiB`):** Both `B1_LoRA_ES_Uniform_28L` (`+8.31 MiB`) and `B2_LoRA_ES_MidStack_P216` (`+4.16 MiB`) independently beat frozen `B0_Base_1p5B` (`0.5341` GT NLL) across **`5/5` seeds** (exact one-sided `p_seed = 0.03125`, two-sided `0.0625`, `128`-item paired bootstrap 95% CI strictly `> 0`, `p_perm = 1.0e-4`) with **`0 B` backprop activations**, **`0` SECDED syndromes** across all `81,887,232` `A_16` blocks (pre- and post-run), peak VRAM **`5,214.0 MiB` (`5.09 GiB < 6.5 GiB`)**, and total wall-clock **`562.6 s` (`9.38 min <= 12 min`)** — scaling Track S175c's `0.5B` breakthrough (`2.76 GiB`) directly to `1.5B` where standard BPTT OOMs on `8 GiB` consumer GPUs, with zero preregistration amendments.
- **`KG-1p5B-2 = PASS` (`126.6%` Super-Retention — Portal 216 Mid-Stack Band Strictly Dominates Full `28/28L` Uniform Across Every Axis):** Directly validating the `Track S175c × Portal 216` hypothesis, restricting zero-backprop `r = 4` `LoRA-ES` to the mid-stack + upper routing band (`layers 10..23`, `14/28L`, uniform `m_l = 1.0`, freezing turbulent edge boundaries `L0..9` and `L24..27`) does not merely retain `>= 75%` of `B1`'s gain — it **strictly outperforms full `28/28L` `B1_Uniform`**:
  1. **Stronger Held-Out Reasoning Gain (`126.6%` retention):** `B2` achieves **`+0.0619` nats** GT NLL reduction (`0.5341 -> 0.4722`, 95% item CI `[+0.0499, +0.0748]`) vs `B1`'s `+0.0489` nats (`0.5341 -> 0.4852`, CI `[+0.0378, +0.0605]`), beating `B1` by **`+0.0130` nats** (`4/5` seeds, item 95% CI **`[+0.0078, +0.0182]`**, `p_perm = 1.0e-4`). Held-out Pass@1 lifts from `7.03%` to **`8.91%` (`+1.88 pp` / `+26.7%` relative, peaking at `10.94%` on `s=1752`)** vs `B1`'s `7.97%` (`+0.94 pp`), and Verifier Reward lifts to **`0.3618` (`+0.0183`, `5/5` seeds > `B0`)** vs `B1`'s `0.3485` (`+0.0051`).
  2. **`56.9%` Less General-Language Drift (`5/5` Seeds):** Freezing the lexical (`L0..9`) and unembedding (`L24..27`) boundary layers slashes WikiText-2 NLL drift from `+0.0800` (`B1`) to **`+0.0345` nats (`B2`, `B1 - B2 = +0.0455` nats, `5/5` seeds strictly lower, PPL `14.54` vs `15.21`)** and slashes prompt KL drift by **`53.6%`** (`0.0238` vs `0.0514`).
  3. **Strictly Faster & `2x` Smaller Sidecar (AB/BA Thermal-Balanced):** `B2` ran strictly faster than `B1` on **`5/5` seeds** (`164.5 s` vs `170.5 s` train wall, `189.9 s` vs `198.1 s` total arm wall) using **`2x` fewer ES parameters** (`544,768` vs `1,089,536`, `2,405x` reduction vs `1.31B` weights) and a **`+4.16 MiB`** FP32 sidecar (`< 0.33%` of the `1,258.6 MiB` quantized checkpoint).
- **Exact Structural Synthesis (`S172` × `S175c` × `Portal 216`):** Reconciles why `S175c`'s edge-weighted `L2_Laminar` lost to `L1_Uniform` (`-0.0309` nats) while `S175d`'s `B2_MidStack_P216` beats `B1_Uniform` (`+0.0130` nats, `126.6%` retention): in finite-population zero-backprop ES (`P = 6`), perturbing boundary layers (`L0..9`, `L24..27`) injects variance into general-English representations and dilutes gradient SNR across `2x` larger subspace dimension, whereas locking `LoRA-ES` strictly to the **Portal 216 mid-stack + upper routing band (`[0.36N, 0.82N]`, spanning `[0.45N, 0.60N]`)** cuts isotropic ES noise by $\sqrt{2}$ while concentrating 100% of updates on arithmetic composition layers.
- **Honest Limitations & Stage-2 Direction:** Individual `Pass@1` item-level bootstrap CIs (`B2`: `[-0.0047, +0.0453]`, `p = 0.179`) are positive in expectation (`+1.88 pp`) yet remain statistically underpowered at `N = 128` discrete binary items; Stage-2 should evaluate `B2_LoRA_ES_MidStack_P216` across larger multi-task verifiable suites (`N >= 512`, `GSM8K`/`MBPP`/Countdown) and test scaling this exact `[0.36N, 0.82N]` mid-stack band to `Qwen2.5-3B-Siliquant-A16` strictly `< 6.5 GiB` VRAM!

