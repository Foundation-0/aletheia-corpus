# EXP-LPI61B-V32 Findings — SiliGoedel-V3.2 Track 2 (PC-WSC+DRQ + K=1 LoRA + Schmitt)

- **Verdict:** **NO-GO** (fail-closed; `ahrazzle/SiliGoedel-V3.2` NOT published on HF; private staging `ahrazzle/siligoedel-v3-2-staging` deleted).
- **Companion Study PR:** https://github.com/Moissanite-Labs/siliquant/pull/179 (`feat/siligoedel-v32-pcwsc-lora-schmitt`, SHA `4d55afda1aadf20e9ce8a4f46aa42a13f93e4f32`, `studies/siligoedel-v32-pcwsc-lora-schmitt/`, `WEIGHTS=0`, **11/11 CI GREEN**, `check.sh` 3-mode R4 + `6/6` mutants + `aletheia audit-check --safety-scan PASS`).
- **HF Cloud Spend:** **`$2.93`** (`$2.934 <= $3.50` cap: `a100-large` job `ahrazzle/6b1f586c83f78225c4a3f2a8` `4,221 s` + cancelled launch `6b1f5847cc12545d6567e0ac` `4 s`). OOM fixed via `_layer_tok_mix`/`_layer_mlp` split + `prefill_chunk_bs=16`: peak decode VRAM `64.922 GiB / 79.25 GiB`; `.slqw v4` archive `7.9215 GiB` (`6.7002` GPU + `1.2211` CPU, `2.5299 bpw`, `max_lattice_rt_err=0.0`); cold subprocess reload `delta_max_abs = 0.0` (`logits_sha256 = 886117b672bbd75f...`). Receipts cached in `hf://buckets/ahrazzle/jobs-artifacts/lpi61b_siligoedel_v32/receipts/`.

## Head-to-Head `lean 4.36.0` + `leanchecker --fresh` (`test_eval_80`, `k=4`, `[]` axioms, `0` violations) & `10 Hz` NVML

| Arm (`320` attempts) | Pass@1 | Pass@4 | Verified | Loops | Trunc | Mean Tok | p1..p6 | A100 NVML (`10 Hz` uncontrolled) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| `SiliGoedel-V3` (`Arm_V3_Base`) | `8/80` | `20/80` | `30/320` | `21` | `189` | `284.62` | `3/6` | `328.59 W \| 2.9064 J/tok \| 0.3441 tok/J \| 73.53 Wh` |
| `SiliGoedel-V3.1` (`Arm_T1_V3_Schmitt`) | `8/80` | `20/80` | `30/320` | `15` (`-28.57%`) | `185` | `283.07` | `3/6` | `319.38 W \| 2.8308 J/tok \| 0.3533 tok/J \| 71.23 Wh` |
| `Track 2 LoRA` (`Arm_T2_LoRA`) | `3/80` | `15/80` | `23/320` | `14` | `216` | `316.73` | `3/6` | `327.77 W \| 2.5409 J/tok \| 0.3936 tok/J \| 71.53 Wh` |
| `Track 2 + Schmitt` (`Arm_T2_LoRA_Schmitt`) | `3/80` | `15/80` | `23/320` | `8` (`-42.86%`) | `210` | `312.92` | `3/6` | `327.47 W \| 2.5758 J/tok \| 0.3882 tok/J \| 71.65 Wh` |

> Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).

## Key Findings & Next-Wave Unlock
1. **Surrogate–Oracle Dissociation (Exact Root Cause Isolated):** `PC-WSC+DRQ` (`130` rounds, `265,764` flips) cut ZS Numina KLD **`5.04x`** (`0.387614 -> 0.076899`), and Multi-Corpus `K=1` LoRA beat BF16 teacher NLL on BOTH Numina (`1.0111` vs `1.0359`, `KLD=0.0651`) and Pure-`Init` `test_ppl_96` (`0.9206` vs `0.9345`, `KLD=0.0583`), yet live `Pass@4` fell `20/80 -> 15/80` (McNemar `p=0.2668`) and `Pass@1` fell `8/80 -> 3/80` (`p=0.125`). Cause: `build_pure_init_token_chunks` concatenated raw `context_trimmed + sig + body` and `train_k1_lora_multicorpus` applied unmasked KL loss across file-header prefix tokens (`namespace`/`def`/`abbrev`), causing the adapted model to re-echo prompt definitions inside the `384`-tok assistant budget (`\ndef`/`\nprivate` outputs `191 -> 253/320` `+62`, `ERR_BANNED_SECONDARY_DECL` `11 -> 22`, `ERR_STATEMENT_TAMPERED` `154 -> 186`, truncations `190 -> 216`), while `ERR_LEAN_TYPECHECK` actually fell `93 -> 68` (`-25`) and `ERR_LEAN_SYNTAX` fell `28 -> 19` (`-9`).
2. **Independent Schmitt Replication:** On the distinct Track 2 `.slqw v4` checkpoint, `SchmittProofLoopStabilizer` (`max_banned>=1`) cut rejected tactic loops **`14 -> 8` (`-42.86%`, `-61.90%` vs V3)**, saved `1,218` tokens (`101,352 -> 100,134`), intervened solely on `12/12` `384`-tok loops (`16` latches, `93` steps), with **`0/23` false positives** and bit-exact `Pass@1`/`Pass@4`/`p1..p6`.
3. **Next-Wave Fix (`V3.2b`):** Retain `PC-WSC+DRQ` (`5.04x` ZS KLD win) and mask `K=1` LoRA KL loss strictly to chat-formatted assistant proof tokens (or evaluate ZS `PC-WSC+DRQ` + Numina-only LoRA directly on `leanchecker --fresh`).
