# Track S217 Stage-1 Report (`EXP-Q107b`: Confirmatory 3-Seed Replication & Mechanism Ablation of `ZO-BOLT (L_ans)` on `L16-26 + lm_head`)

- **Model:** `SiliQwen 2.0` (`siliqwen_2.0_u1_mxfp8.slqw`, `rot_mode=1`, `4.7304 bpw`, SHA-256 `b3746ebdf3a2bc68...`) | `S210` BF16 Anchor: `7472b74e571a3819...` | `S215` Post-Hoc Anchor: `9c1cb73c60339b1c...`
- **PREREGISTRATION.md SHA-256:** `03e0ed5a139fd3fec72ec051ca2a2905310b8c9700188ad73c8070bc517328d8` | **Paired Outcomes SHA-256:** `22f565cc196ba955991b45ecfb935b65bff8d9de3a02e13e947c4c7410348829`
- **Decision:** `FALSIFIED` (`overall_pass=False`)
- **Kill Gates:** `KG-1=False`, `KG-2=False`, `KG-3=True`, `KG-4=True`
- **3-Seed Primary Arm 1 (`101/202/303`):** `acc_norm=0.6561 +/- 0.0022`, `L_ans=-2.5497 +/- 0.0198`, `WT2 PPL=25.921 +/- 0.107` (BF16 gap recovery `0.736x`).
- **Budget:** Readout `L16..L26 (o, down, r=6) + lm_head (r=8)` (`d=856`, `+0.000009 bpw`, `backprop_bytes=0 B`); `lm_head`-only (`d=64`); `LoopQuant L12..L15` (`+0.00508 bpw`, MSE cut `49.8-78.8%`, cal `H15` drift cut `+25.77%`).

## 1. Held-Out Eval Summary (`N_eval=1164`: ARC-Easy `800` + ARC-Challenge `300` + S200 `64` + WT2 `32x128`)

| Arm | `acc_norm` | `acc_01` | `L_ans` | `L_margin` | `WT2 PPL` | `Pooled SNR` | `||theta||_2` | `||head||_2` | `Best Step` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `bf16_k1 (S210 ref)` | `0.6357` | `—` | `-2.8123` | `—` | `23.657` | `—` | `—` | `—` | `—` |
| `bf16_k2 (S210 ref)` | `0.6564` | `—` | `-2.7649` | `—` | `24.014` | `—` | `—` | `—` | `—` |
| `s215_zo_bolt_lans (post-hoc)` | `0.6615` | `—` | `-2.4799` | `—` | `25.921` | `—` | `—` | `—` | `—` |
| `slqw_base_k1` | `0.6409` | `0.6392` | `-2.8263` | `-0.8105` | `25.177` | `—` | `—` | `—` | `—` |
| `slqw_base_k2` | `0.6435` | `0.6503` | `-2.8391` | `-0.7732` | `25.680` | `—` | `—` | `—` | `—` |
| `slqw_loopquant_k2` | `0.6478` | `0.6529` | `-2.8896` | `-0.7726` | `25.810` | `—` | `—` | `—` | `—` |
| `**arm1_lans_k2_s101**` | `0.6538` | `0.6503` | `-2.5726` | `-0.7734` | `25.828` | `2.663` | `6.000` | `1.618` | `28` |
| `**arm1_lans_k2_s202**` | `0.6581` | `0.6598` | `-2.5384` | `-0.7731` | `25.897` | `2.296` | `6.000` | `1.624` | `28` |
| `**arm1_lans_k2_s303**` | `0.6564` | `0.6607` | `-2.5380` | `-0.7750` | `26.038` | `2.462` | `6.000` | `1.767` | `21` |
| `arm2_lans_k1_s101` | `0.6366` | `0.6314` | `-2.7756` | `-0.8130` | `25.577` | `7.918` | `2.955` | `0.784` | `21` |
| `arm3_lans_lmhead_only_s101` | `0.6486` | `0.6546` | `-2.6824` | `-0.7709` | `25.881` | `10.084` | `2.497` | `2.497` | `14` |
| `arm4_lq_lans_k2_s101` | `0.6615` | `0.6624` | `-2.5632` | `-0.7686` | `25.715` | `3.426` | `6.000` | `1.503` | `28` |
| `arm5_r5_1bit_acc01_s101` | `0.6435` | `0.6503` | `-2.8391` | `-0.7732` | `25.680` | `0.000` | `0.000` | `0.000` | `0` |
| `arm6_r5_shuffled_lans_s101` | `0.6512` | `0.6495` | `-2.5385` | `-0.7831` | `25.524` | `2.160` | `6.000` | `1.581` | `28` |
| `**arm1_3seed_mean (101/202/303)**` | `0.6561` | `0.6569` | `-2.5497` | `-0.7738` | `25.921` | `2.474` | `6.000` | `1.670` | `—` |

## 2. Kill-Gate Statistical Verification (`10,000` Paired Sign-Flip Permutations)

- **`KG-1` (`False`, 3-Seed Confirmatory Replication — `101, 202, 303`):**
  - 3-seed mean vs `Base K=1`: `+1.52 pp` (`p=0.02960`); vs `Base K=2`: `+1.26 pp` (`p=0.00380`); `L_ans`: `+0.2894` (`p=0.00010`).
  - Seed `101` (`arm1_lans_k2_s101`): vs `Base K=1` `+1.29 pp` (`p=0.07369`), vs `Base K=2` `+1.03 pp` (`p=0.04310`), `d_L_ans=+0.2665` (`p=0.00010`).
  - Seed `202` (`arm1_lans_k2_s202`): vs `Base K=1` `+1.72 pp` (`p=0.03000`), vs `Base K=2` `+1.46 pp` (`p=0.00620`), `d_L_ans=+0.3007` (`p=0.00010`).
  - Seed `303` (`arm1_lans_k2_s303`): vs `Base K=1` `+1.55 pp` (`p=0.04580`), vs `Base K=2` `+1.29 pp` (`p=0.01600`), `d_L_ans=+0.3010` (`p=0.00010`).
- **`KG-2` (`False`, Beats Matched `lm_head` Controls — Anti-Artifact Gate):**
  - 3-seed mean vs `R5-1Bit`: `+1.26 pp` (`p=0.00420`), `d_L_ans=+0.2894` (`p=0.00010`).
  - 3-seed mean vs `R5-Shuffled-L_ans`: `+0.49 pp` (`p=0.11549`), `d_L_ans=-0.0112` (`p=0.99650`).
  - Matched `s101` vs `R5-1Bit`: `+1.03 pp` (`p=0.04370`); vs `R5-Shuffled-L_ans`: `+0.26 pp` (`p=0.34007`); `R5-Shuffled` `||theta||=6.000` (`||head||=1.581`, vs `Base K=2`: `+0.77 pp`, `d_L_ans=+0.3006`).
- **`KG-3` (`True`, WT2 Preservation & Mechanism Decomposition):**
  - `WT2 dPPL vs Base K=2` (`101/202/303`): `+0.148` / `+0.218` / `+0.359` (mean `+0.242`, max `+0.359` <= `+0.500`).
  - **`K=2` vs `K=1` Adapted (`Arm 1 - Arm 2`):** matched `s101` `+1.72 pp` (`p=0.03170`, `d_L_ans=+0.2031`); 3-seed mean vs `Arm 2`: `+1.95 pp` (`p=0.01200`); `Arm 2 (K=1) - Base K=1`: `-0.43 pp` (`p=0.83042`); 2x2 Loop x Adapt interaction: `+1.46 pp` (`p=0.04050`).
  - **`L16-26 + lm_head` vs `lm_head ONLY` (`Arm 1 - Arm 3`):** matched `s101` `+0.52 pp` (`p=0.22888`, `d_L_ans=+0.1099`); `Arm 3 (lm_head ONLY) - Base K=2`: `+0.52 pp` (`p=0.15868`, `d_L_ans=+0.1566`).
  - **`LoopQuant L12-15 + L_ans` (`Arm 4 - Arm 1`):** `+0.77 pp` (`p=0.11389`, `d_L_ans=+0.0094`); `Arm 4 - Base K=1`: `+2.06 pp` (`p=0.00850`); 2x2 LQ x `L_ans` synergy: `+0.34 pp` (`p=0.34637`).
  - Step-0 Probe (`K=12`): `ZO-BOLT L_ans` var cut `368.9x`, `Q-RGE2` bias `0.0133` vs `Q-RGE1` `0.0710`, SNR `L_ans=0.402` / `L_margin=0.000` / `1-bit=0.000`.

## 3. Suite Breakdown (`ARC-Easy`, `ARC-Challenge`, `S200 MCQ`)

| Arm | `ARC-Easy acc_norm` | `ARC-Chal acc_norm` | `S200 acc_norm` | `ARC-Easy L_ans` | `ARC-Chal L_ans` |
|---|---:|---:|---:|---:|---:|
| `slqw_base_k1` | `0.7475` | `0.4300` | `0.2969` | `-2.7685` | `-3.1314` |
| `slqw_base_k2` | `0.7500` | `0.4300` | `0.3125` | `-2.7767` | `-3.1483` |
| `slqw_loopquant_k2` | `0.7525` | `0.4367` | `0.3281` | `-2.8347` | `-3.1805` |
| `arm1_lans_k2_s101` | `0.7600` | `0.4433` | `0.3125` | `-2.4737` | `-2.9633` |
| `arm1_lans_k2_s202` | `0.7625` | `0.4500` | `0.3281` | `-2.4402` | `-2.9312` |
| `arm1_lans_k2_s303` | `0.7638` | `0.4400` | `0.3281` | `-2.4402` | `-2.9391` |
| `arm2_lans_k1_s101` | `0.7475` | `0.4333` | `0.2031` | `-2.7185` | `-3.0966` |
| `arm3_lans_lmhead_only_s101` | `0.7525` | `0.4467` | `0.2969` | `-2.6022` | `-3.0225` |
| `arm4_lq_lans_k2_s101` | `0.7675` | `0.4500` | `0.3281` | `-2.4655` | `-2.9405` |
| `arm5_r5_1bit_acc01_s101` | `0.7500` | `0.4300` | `0.3125` | `-2.7767` | `-3.1483` |
| `arm6_r5_shuffled_lans_s101` | `0.7550` | `0.4467` | `0.3125` | `-2.4432` | `-2.9315` |
| `**arm1_3seed_mean**` | `0.7621` | `0.4444` | `0.3229` | `-2.4514` | `-2.9445` |

## 4. Hardware Resources, Live NVML Telemetry (`KG-4`), & Scope

- **Resources:** `peak_vram_gib=5.512`, `backprop_bytes=0 B`, `cuda_alloc_after_bytes=0 B`, `total_tokens=7300357`.
- **Live NVML (`UNCONTROLLED_LAPTOP_NOT_CLAIMED`):** `75.80 W`, `0.00972 J/tok`, `102.86 tok/J`, `19.714743 Wh`, `peak=78.0 C` (`92427` samples @ `98.7 Hz`) — Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).
- **Verification Scope:** `--check` verifies `PREREGISTRATION.md` SHA-256, `paired_outcomes.json` SHA-256, 10,000-perm `KG-1..KG-4` & mechanism attribution re-derivation, `STAGE1_REPORT.md` exact parity, and AST/text hygiene offline in pure stdlib; live GPU scores, LoopQuant calibration, 0-backprop trajectories, VRAM, and NVML are immutable live-GPU measurements.
