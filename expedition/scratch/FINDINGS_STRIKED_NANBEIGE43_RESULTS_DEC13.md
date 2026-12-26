# FINDINGS: Nanbeige/Nanbeige4.3-3B Dual-Loop PC-WSC + DRQ + DMO (2026-12-13)

- **Jobs & Cost (`1×L4`, `$0.80/hr`, `$1.00` cap):** Part-1 `6b1e70bccc12545d65667c1d` (`2,396s` = `$0.5324` + `$0.0120` v1 = `$0.5444`); Part-2 `6b1e7dfbcc12545d656689cd` (`COMPLETED`, `815s` GPU / `794.22s` script = **`$0.1811`**). **Combined cost: `$0.7256`** (`27.4%` under `$1.00` cap). `WEIGHTS=0`; zero public HF uploads.
- **Provenance & Bit-Exact Parity:** Prereg `7bcb7d67e168947d...` (untouched); Part-1 script `ec6aeb11e28ad1ba...`, Part-2 script `c09402ba2ccdf53c...`; `6/6` sealed receipts self-hash OK (`D0`: `f582b15e00da`, `D1`: `d2e8e75a7bda`, `D2`: `337ac7488975`, `P2-D2`: `116ed18bcedf`, `P2-D3`: `ababb028c156`, `P2-Sum`: `445a4b1c1a60`). Part-1 <-> Part-2 parity is bit-exact (`0.0` diff on `BF16` PPL/prompts/holonomy, `D1 L0 qkv`, `Q1_rtn_3b`, `Q3_pcwsc_joint_3b`, token hashes, and `weights_sha256_before == weights_sha256_after == f013136a0fda9f48`).
- **NVML (10 Hz, NVIDIA L4):** Part-1 (`2,313.32s`, `22,999` samples): `44.806 W` avg (`77.956 W` peak), `28.79216 Wh` (`103,651.769 J`), `353,379` tok, `0.293316 J/tok` (`3.409291 tok/J`), peak VRAM `16.680 / 15.943 GiB`. Part-2 (`793.86s`, `7,873` samples): **`53.491 W`** avg (`79.212 W` peak), **`11.79576 Wh`** (`42,464.728 J`), `268,504` tok, **`0.158153 J/tok`** (`6.322989 tok/J`), peak VRAM `14.510 / 13.789 GiB`. Combined: `40.58792 Wh` (`146,116.5 J`, `621,883` tok). *Board-level GPU power only; excludes CPU/DRAM/NIC/storage/PUE.*
- **Overall Prereg Verdict (`N0`, single-seed fake-quant):** **`VERIFIED` — `11/11` VERIFIED, `0/11` FALSIFIED, `0/11` UNRUN**.

## Stages D0 & D1 (`gate_D0`, `gate_D1`: BOTH `VERIFIED`)
- **D0:** `22L × 2 = 44` virtual layers (`live_forward: layer0=2, norm=2`, `skip_loop_final_norm=false`), `4,169,800,704` unique / `7,318,809,600` effective params (`3,148,873,728` dec linear = `968,884,224` attn + `2,179,989,504` MLP). `BF16 WT2_PPL = 31.7334` vs `Loop1_PPL = 5013.9518` (`9/16` prompts; `BF16` holonomy `5.341537`). Exact `float64` DMO (`arXiv:2612.14712`) Jensen-gap max abs err **`7.11e-15`** (`< 1e-12`, FD grad `1.46e-09`); `pi_1* = 0.025613` gives mixture `PPL = 31.2923`.
- **D1 (`88` sites):** Matched-16 `H1_A vs H2_B` Frob `1.051105` vs split-half null `0.463756` = **`2.2665×`** (`>= 1.5×`); GenCond **`1617.989`** vs **`217.550`** = **`7.4373×`** (`87/88` = `98.86%` sites > null; `qkv` **`15.423×`**, `L0 qkv` cos `0.0145`, `eigvalsh` cross-check `rel_err = 3.1e-07`).

## Stage D2 — Complete 10-Arm Showdown (Held-Out WT2 Val `16,352` Pred Tokens, `g=128`)
| Arm | Dec bpw | All bpw | WT2 PPL | WT2 KLD | Top-1 | 16-Prompt | Run |
|---|---:|---:|---:|---:|---:|---:|---|
| `Q0_bf16` | 16.000 | 16.000 | 31.7334 | 0.00000 | 1.0000 | 9/16 | P1+P2 |
| `Q1_rtn_4b` | 4.125 | 7.032 | 35.2420 | 0.47453 | 0.7054 | 5/16 | P1 |
| `Q2_pcwsc_p1_4b` | 4.125 | 7.032 | 33.0871 | 0.27997 | 0.7735 | 8/16 | P1 |
| `Q3_pcwsc_joint_4b` | 4.125 | 7.032 | 32.2572 | 0.19729 | 0.8162 | 8/16 | P1 |
| `Q4_pcwsc_drq_4b` | 4.125 | 7.032 | **31.8222** | **0.19311** | **0.8170** | **9/16** | P1 |
| `Q1_rtn_3b` | 3.125 | 6.277 | 467.2556 | 3.59069 | 0.2981 | 0/16 | P1+P2 |
| `Q2_pcwsc_p1_3b` | 3.125 | 6.277 | 95.1522 | 1.63932 | 0.4937 | 2/16 | P1 |
| `Q3_pcwsc_joint_3b` | 3.125 | 6.277 | 59.4019 | 1.17436 | 0.5925 | 1/16 | P1+P2 |
| `Q4_pcwsc_drq_3b` | 3.125 | 6.277 | **57.9821** | **1.15602** | 0.5923 | 2/16 | P2 |
| `Q5_ablation_control_3b` (Attn BF16 + Q4 MLP) | 7.087 | 9.269 | **40.8793** | **0.50637** | **0.7095** | 2/16 | P2 |

## Stage D3 — Cross-Loop Error Amplification & Holonomy (44 Virtual Layers, 8 Val Chunks = 4,096 Tok)
| Arm | L1 Mean Rel L2 | L2 Mean Rel L2 | Mean Amp (L2/L1) | L21 L1 -> L2 Rel L2 (Amp) | Layers Amp>1 | Post-Norm L2 Rel L2 (Cos) | Holonomy Ratio (`BF16=5.3415`) |
|---|---:|---:|---:|---|---:|---:|---:|
| `Q1_rtn_3b` | 0.6227 | 0.8062 | 1.2947× | `0.4020 -> 1.4471` (`3.5997×`) | 22/22 | 0.6505 (`0.7640`) | 4.0301 (`-24.6%`) |
| `Q3_pcwsc_joint_3b` | 0.3903 | 0.5142 | 1.3172× | `0.2620 -> 0.7640` (`2.9158×`) | 22/22 | 0.3657 (`0.9326`) | 5.3375 (`-0.08%`) |
| `Q4_pcwsc_drq_3b` | 0.3875 | 0.5105 | 1.3172× | `0.2855 -> 0.7193` (`2.5196×`) | 22/22 | 0.3546 (`0.9369`) | 5.3600 (`+0.35%`) |
| `Q5_ablation_control_3b` | **0.2522** | **0.2684** | **1.0644×** | `0.2135 -> 0.2938` (`1.3759×`) | **8/22** | **0.2237** (`0.9749`) | 5.4612 (`+2.24%`) |

## Key Findings, Complete 11/11 Gate Scorecard & Honest Caveats
- **`Q4_pcwsc_drq_3b` (`gate_D2d` VERIFIED):** DRQ improved `154/154` matrices (`-16.39%` Rayleigh `lmax`, `-18.99%` attn / `-12.91%` MLP, `-2.87%` cal MSE, `2.312M` pair updates), trimming KLD `-1.56%` vs `Q3_3b` (`1.17436 -> 1.15602`, `-29.48%` vs `Q2_3b`, `-67.81%` vs `Q1_3b`), PPL `-2.39%` (`59.40 -> 57.98`), L21 amp `2.92× -> 2.52×`, and prompts `1/16 -> 2/16`.
- **`Q5_ablation_control_3b` (`gate_D2g` VERIFIED) & Stage D3 (`gate_D3` VERIFIED):** Pinning only shared-weight attention (`30.77%` of dec linear params, `66` MLP mats left at 3-bit) slashes KLD **`-56.20%`** (`1.15602 -> 0.50637`, `2.283×`), cuts Loop-2 L21 divergence `-59.15%` (`0.7193 -> 0.2938`), flips `14/22` middle layers (`L5..L18`) from error amplification to attenuation (`min 0.9128×`), and drops mean amp `1.317× -> 1.064×`. **Honest caveat:** pinning attention does **NOT** rescue 3-bit exact short-answer reasoning (`2/16` prompts unchanged; `0/4` arith/logic/code, `2/4` factual), because 3-bit symmetric MLP alone still leaves `0.506` KLD (`PPL 40.88`, worse than 4-bit RTN `0.475` / `35.24`).
- **Complete 11/11 Prereg Gates (`ALL VERIFIED`):** `D0` (`7.11e-15`), `D1` (`2.2665×` Frob, `7.4373×` GenCond), `D2a` (`1.174 < 1.639`), `D2b` (`-28.36% >= 10%`), `D2c` (`0.197 < 0.280`, `-29.53%`), `D2d` (`1.156 < 1.174`, `-1.56%`), `D2e` (`0.193 < 0.197`, `-2.12%`, `9/16`), `D2f` (`Q3<Q1` both widths: `-58.4%`/`-67.3%`), `D2g` (`0.506 < 1.156`, `-56.20%`), `D3` (`4/4` 44-layer profiles), `zero_weight_drift_verified` (`f013136a0fda9f48 == f013136a0fda9f48`).
- **Shipped:** `Moissanite-Labs/siliquant#162` unsquashed completion commit `00e44e9202b1d800cb37b5fc77c71b78a50e34af` (`./check.sh` `3x -I` + `60/60` mutants + `11/11 SHA256SUMS`, `build_hub --check`, `make test-3mode`, `permlib 43/43`, `aletheia audit-check PASS`).
