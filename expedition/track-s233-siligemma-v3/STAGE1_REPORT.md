# Track S233 (`SiliGemma-3.0`) Stage-1 Live RTX 3080 Verification Report

- **In-Script Decision:** `HONEST_PARTIAL_KILL_GATE_DISCLOSURE` (`KG-SG3-1=False`, `KG-SG3-2=False`, `KG-SG3-3=True`, `KG-SG3-4=True`, `KG-SG3-5_in_script=True`)
- **External CLI Gates Required:** `aletheia_audit_check, publish_hf_artifact_dry_run, blinded_2cli_r2_audit_0H_0M`
- **Default Runtime KV Mode:** `had163_3b3b` (Compressed `H_16`/`H_32 x Had.16.3` `3bK/3bV` promoted=`True`, exact `49/16 = 3.0625 bpw`, `256/49 = 5.2245x`)
- **Reused R2-Cleared `.slgb v4` (`0.0 s` pack):** `gemma4_e4b_s204_farkas.slgb` (`3042551676` B, SHA-256 `6cab2be2f0a6280e0b693a7edaa65e09a92502bb9ee1f5eb7f19a25a69886dd5`, `118` `8.5 bpw` Farkas linears, `305,561,600` `SECDED(72,64)` words, `0` errors)
- **PREREG SHA-256:** `4322ccd8316e6373a80d4224c94e4061d6e493a44d9020b3b6887f78426625d3` | **S204 R2 Audit SHA-256:** `a21afcd0f9e6722213d52f682009ffa9f0bd0e2e1c9679458d1a1ef17f4b5099`

## 1. Matched `\n` Quality, Cosine Anchor, `S200 L_ans`, Passkey & ARC-Easy (`KG-SG3-1`)

- **WT2 Split Parity Fixed (`\n` join, `12,240` tok):** eval seq SHA-256 `fd16cf01f0a169eab90138cc4decec76424ef998798609745cf42fe1ad1e3847` (exact S193 parity), GSM8K (`11,701` tok) SHA-256 `5cbab3c7f5bd9a1553dfbd551b5cbe0906fd2f869f0b32d912153dec78facdfb`
- **Raw-262K HF BF16 Cosine:** Canonical `0.954795` (`cos_cent=0.978718`, `top1=568/568`) | `N=24` held-out mean **`0.992656`** vs S193 `0.989912` (`delta=+0.002744`, `p=0.06048`)
- **`S200` Calibrated `L_ans` (`64` MCQ items):** Spearman `rho(L_ans)=0.952976`, `rho(L_MCF)=0.964515`

| Model / KV Arm | `WT2` (`\n`, `12,240` tok) NLL / PPL | Delta vs BF16 | `GSM8K` (`11,701` tok) NLL | Delta vs BF16 | Passkey (`N=40`, `1K/2K`) | `ARC-Easy` (`N=64`) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| `google/gemma-4-E4B-it` BF16 Anchor | `4.8152` / `123.367` | `+0.0000` | `2.3646` | `+0.0000` | `N/A (anchor)` | `96.88%` (`62/64`) |
| **`.slgb v4` BF16-KV (Shipped)** | **`4.8166` / `123.542`** | **`+0.0014`** | **`2.3686`** | **`+0.0039`** | **`100.00%` (`40/40`)** | **`95.31%` (`61/64`)** |
| `.slgb v4` `H_16`/`H_32 x Had.16.3` `3bK/3bV` | `4.8444` / `127.032` | `+0.0293` | `2.4120` | `+0.0474` | `100.00%` (`40/40`) | `95.31%` (`61/64`) |

## 2. CUDA `.slgb v4` Parity, SECDED/IRIS & Zero-Spill `sm_86` SASS (`KG-SG3-2`)

- **CUDA vs Python `.slgb v4` Parity (BF16-KV):** `B=1` (`6` steps) min cos `0.999427`, top-1 `6/6`; `B=16` (`48` steps) min cos `0.998625`, top-1 `48/48` (`100.00%`)
- **CUDA vs Python `.slgb v4` Parity (`3bK/3bV`-KV):** `B=1` min cos `0.938155`, top-1 `5/6`; `B=16` min cos `0.907610`, top-1 `44/48`
- **Zero-Spill `sm_86` SASS (`bench`/`obj`/`so`):** entries `57/50/50`, max regs `48/48/48`, stack `0 B`, spill `0 B`, `LDL/STL=0`
- **SECDED(72,64), IRIS & Traps:** clean SEC/DED `0/0`, 4b SEC `3/3` & `4/4`, 8b Farkas SEC `3/3` & `4/4`, DED rollback `3/3`, live 4b+8b DED rollback=`True`, live multi-step IRIS `27/27`, BOS!=2 trap=`True`, `H_16`/`H_32` GPU rt err `1.19e-06` / `1.19e-06`

## 3. `128K` Static Arena Envelope (`KG-SG3-3`)

- **`B=1 @ 128K` BF16-KV Arena:** `4994.31` MiB (`layout=4994.31` MiB `<= 5,300.0` MiB, `pos=131068..131071` finite/distinct, `pos=131072` rejected=`True`)
- **`B=1 @ 128K` `3bK/3bV`-KV Arena:** `3322.14` MiB (`layout=3322.14` MiB `<= 3,500.0` MiB, `pos=131068..131071` finite/distinct, `pos=131072` rejected=`True`)
- **Dynamic VRAM Allocation (`1,000` steps):** `0` B | **Packed `.slgb v4`:** `3042551676` B (`<= 3.10 GB`)

## 4. Live `100 Hz` NVML Throughput & Provisional Laptop Telemetry (`KG-SG3-4`, `UNCONTROLLED_LAPTOP_NOT_CLAIMED`)

| Arm (`T=128`, `K=1`) | `tok/s` | `ms/step` | `Avg Power` (`W`) | `J/tok` | `tok/J` | `Wh/run` | `Temp Mean/Max` (`C`) | `NVML Hz` (`samples`) | `unknown_bits` |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `B=1` BF16-KV | `72.38` | `13.815` | `79.74` | `1.10911` | `0.9016` | `0.053607` | `67.1/68.0` | `100.0` (`242`) | `0` |
| `B=16` BF16-KV | `458.89` | `34.867` | `79.70` | `0.17473` | `5.7232` | `0.053583` | `70.3/71.0` | `100.0` (`242`) | `0` |
| `B=1` `3bK/3bV`-KV | `68.31` | `14.638` | `79.83` | `1.17325` | `0.8523` | `0.053448` | `77.0/77.0` | `100.0` (`241`) | `0` |
| `B=16` `3bK/3bV`-KV | `400.10` | `39.990` | `79.58` | `0.19979` | `5.0051` | `0.054166` | `78.0/78.0` | `100.0` (`245`) | `0` |

- **Mandatory Energy Disclaimer (`UNCONTROLLED_LAPTOP_NOT_CLAIMED`):** Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).
- **Hygiene & R5 Negative Controls (`KG-SG3-5_in_script`):** `R5 probes=53/53`, `weights=0`, `pycache=0`, `elf=0`, `symlinks=0`, `home_leaks=0`, `backprop_bytes=0`, `post_teardown_alloc_bytes=0`.
