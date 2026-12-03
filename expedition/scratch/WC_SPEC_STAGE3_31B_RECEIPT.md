# Receipt: `WC_SPEC_STAGE3_31B` — Big Run 2 (`EXP-HALO-STAGE3-31B`, `Foundation-0/wc-spec` Round 03)

- **Timestamp (UTC):** `2026-12-03 12:51Z`
- **Agent / Execution Policy:** `spec-bigrun-31b` (strict `H4`: `0` Claude models/tools; `0` local GPU usage `CUDA_VISIBLE_DEVICES=""`; all GPU training/eval executed remotely on Modal `1x NVIDIA H200 141GB`; Law 4: `N0`)
- **Repository & Commit:** `Foundation-0/wc-spec` (`isPrivate == true`) pushed to **`main@6603dfdd30522904cb0892a6053acad7981ffb83`** (`WEIGHTS=0`, `PYCACHE=0`)
- **Issue Signpost:** `https://github.com/Foundation-0/wc-spec/issues/1#issuecomment-7378937339` (`6` lines, link-only)
- **Modal Run & Persistent Volume:** `ap-qSp9DAh9WBURXCm8Sp4KN0` on `1x NVIDIA H200` (`public.ecr.aws/whitecircle/halo:hopper-1.3.0`, `PyTorch 2.11.0+cu130`, `transformers 5.24.1`, `peft 0.22.0`); Volume `wc-spec-scale-cache` (`HF_HUB_OFFLINE=1`, `$0` re-download, `/hf` and `/corpus_stage3/` strictly read-only); trained adapters persisted ONLY at `/stage3_runs/round_03_gemma31b/{sft_adapter, grpo_adapter}` (`343.1 MiB` each)
- **Live Lean Kernel (Modal + Local CPU):** `Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`
- **Held-Out Eval Anchor:** `120` unseen Pure-`Init` theorems (`seeds = [42, 1337, 2026]`, `T1–T4` x `30`, `fp = 5cf85359603e9b0c4ff648bf169b1ec78429d77228be28d417f79707568940a8`)
- **Raw Modal Dump (Local Scratch, Out of Git):** `$HOME/Projects/expedition/scratch/stage3_31b_modal_raw.json`

---

## 1. Headline Live Lean `4.36.0` Results (`100%` Modal / Local Parity)

| Stage / Model | `pass@1` (`CI95`) | `pass@4` (`CI95`) | `Riccati K=2 REPL` (`CI95`) | Combined `p@4 \| K=2` | `R_lex` (`T1 -> K2`) |
|---|---:|---:|---:|---:|---:|
| R02b `31B` Zero-Shot Anchor | `7/120` (`5.8%`, `[2.9, 11.6]`) | `15/120` (`12.5%`, `[7.7, 19.6]`) | `20/120` (`16.7%`, `[11.1, 24.4]`) | — | `0.1592 -> 0.2731` |
| R03 Stage-3A SFT-Only Diag | **`42/120` (`35.0%`, `[27.1, 43.9]`)** | — | — | — | — |
| **R03 Stage-3 Final (`31B`)** | **`40/120` (`33.3%`, `[25.5, 42.2]`)** | **`44/120` (`36.7%`, `[28.6, 45.6]`)** | **`53/120` (`44.2%`, `[35.6, 53.1]`, `+13`)** | **`55/120` (`45.8%`, `[37.2, 54.7]`)** | **`0.4164 -> 0.5172`** |
| Delta vs R02b Zero-Shot | **`+27.5 pp` (`5.71x`, `p < 1e-6`)** | **`+24.2 pp` (`2.93x`, `p = 1.0e-5`)** | **`+27.5 pp` (`2.65x`, `p = 3.0e-6`)** | — | **`+0.2572 / +0.2441`** |
| Frontier Ref `DeepSeek-V4.1-Flash` | `50/120` (`41.7%`) | — | — | — | — |

- **By Tier (`T1 / T2 / T3 / T4`, `/30` each):**
  - `pass@1`: **`10 / 0 / 24 / 6`** (R02b: `1 / 1 / 5 / 0`; SFT-only diag: `12 / 0 / 24 / 6`)
  - `pass@4`: **`14 / 0 / 24 / 6`** (R02b: `2 / 5 / 7 / 1`; delta `+12 / -5 / +17 / +5`)
  - `Riccati K=2 REPL`: **`16 / 1 / 24 / 12`** (R02b: `2 / 6 / 9 / 3`; delta `+14 / -5 / +15 / +9`; `+13` Turn-2 rescued: `T1=+6, T2=+1, T3=+0, T4=+6`)
  - Combined `p@4 | K=2`: **`18 / 1 / 24 / 12`**
- **By Seed (`42 / 1337 / 2026`, `/40` each):** `pass@1 = 13 / 13 / 14`, `pass@4 = 15 / 14 / 15`, `K=2 REPL = 18 / 18 / 17`, `p@4 | K=2 = 18 / 19 / 18`.
- **Behavioral Shift (`480` Turn-1 samples vs R02b):** `sorry` `11 -> 3`, `set_option` `4 -> 0`, Mathlib hallucinations `10 -> 1`, inline prose `142 -> 3`, `omega` `220 -> 413`, `simp only` `142 -> 281`, `have` `137`, `induction` `144`, `unfold` `36`.

---

## 2. Training, Geometry, Safety, Retention, NVML Energy & Spend

- **Stage-3A SFT (`GaugeWhitenedActGRA` + `rstation_p40` + `graph_init_guard` `K=2`):** `149` steps (`144,797` tok, `1,638.62s`, `1,835` tokenized, `0` prefix mismatch, `loss 2.2618 -> 0.0615`, `0` nonfinite); `259` LM modules (`89,911,296 / 31,362,997,808 = 0.2867%`, `100` writers, `0` non-LM / `L0..9` / `L15+ k,v`); `max_qr_orth_err = 7.72e-08`, `max_nullspace_leak = 1.05e-08` (live BF16 NS leak cut `724,900x`: `3.28e-03 -> 4.52e-09`), `max_radial_cos = 6.26e-09`, `max_eta_post = 8.00e-04 <= 8.00e-04`, live `L15` `act_red = 99.89%–99.97%` (`84.61%` total, `RoundingRemainder4Bit = 2.5 B/elem`), `peak_alloc = 66.047 GB`.
- **Stage-3B `OfflineGRPO` (`298` groups / `797` tokenized rollouts, `ADAPTERS_OFF`):** Precomputed ref logps in `183.37s`; `AntiGoodhartGate` escalated `beta_kl` `0.04 -> 0.32` and fired fail-closed **`HALT_GOODHART`** (`PROTECTED_ENTROPY_COLLAPSE`, `ent=0.0 < 0.05` on SFT-memorized teacher rollouts) at Step 3 (`max_kl = 0.00069`, `4,226` tok, `58.07s`), preserving the Stage-3A policy cleanly.
- **General-Capability Retention (`12` Neutral Prompts, `477` tok):** Base `60.59%` (`NLL=4.03159`) -> SFT `60.80%` (`NLL=3.60330`) -> Final **`60.59%` (`NLL=3.60156`, `delta_top1 = +0.00 pp`, `delta_nll = -0.43003`)**.
- **VRAM & NVML Energy (`telemetry_complete = True`, `8,374/8,374` samples, `0` fails):**
  - `peak_vram_allocated = 86.362 GB` / `140.401 GB` total -> **`54.039 GB` free VRAM headroom (`> 50 GB` PASS)**.
  - `nvml_avg_power_w = 406.43 W` (`max = 707.0 W`, `temp_mean = 51.31 C`, `temp_max = 71.0 C`), `energy_wh_run = 476.435 Wh` (`1,715.17 kJ`), `energy_j_per_tok = 5.9242 J/tok`, `energy_tok_per_j = 0.1688 tok/J` (`289,519` tokens).
  - *Disclaimer:* Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).
- **Modal `1x H200` Spend:** **`$5.3223 <= $8.00` cap** (`4,220.34s` container wall @ `$4.54/hr`; `~$5.47` cumulative including two short fail-closed preflight catches `ap-mdnc1ExFSs3NeK5M8NNUor` / `ap-Ro9KQj2AOmFhAYwvYB67Tq`).

---

## 3. Preregistered Kill Gates (`G1–G10`) & Verification Receipts

- **`G1–G5, G7–G8, G10`:** **PASS** (`14/14` R5 + `3/3` tripwires + `18/18` zero-escape R5 + `6/6` Goodhart R5 + `7/7` anti-doom R5; `153/153` passing proofs audited zero-escape; `0` forbidden axioms; `manifest.json` `938ba7a1...` `8/8` shards verified; `0` AST / `0` 13-gram overlap across `9,026` statements; `100%` Modal/local Lean parity; `3,627/3,627` BOS=2 checks `0` violations; `36/560` live doom loops caught with `0` FP on verified proofs; `P3` `0` B copied, `data_ptr` equal, `Δ=5.72e-06`, `3.73x` tree cut, `0.74x` raw H200 micro-kernel at short `P=328`).
- **`G6` (`AntiGoodhartGate`):** **`FAIL` (`HALT_SAFE`)** — `HALT_GOODHART` fired honestly at GRPO step 3 (`ent=0.0`); Round-04 fix: earlier SFT stop + on-policy 31B rollouts.
- **`G9` (`Primary Efficacy & Retention`):** **`PASS_PRIMARY_ARM2_DEFERRED`** — `+24.2 pp` `pass@4` (`p=1e-5`), `+27.5 pp` `K=2` (`p=3e-6`), `0.00 pp` retention drop; honest `T2` regression (`6 -> 1/30`, `-5`) diagnosed; Arm-2 Uniform LoRA deferred (`actgra_superiority_claimed = false`).
- **Determinism & Audit Gates:**
  - `experiments/round_03_gemma31b_stage3/verify.py`: **5/5 bit-identical** (`3x -I -B`, `-I -O -B`, `-I -B -W error` -> `490cffda15b157089589654cb91c496e5d9173f33353a96ffc10a79f2690b271`)
  - All 7 prior suites (`test_spec_v1`, `v2`, `v3`, `portal_harden`, `R01`, `R02`, `R02b`): **3x `-I` bit-identical PASS**
  - `scripts/check_submission_readiness.py`: **PASS (`85` files, `0` errors, `1.32 MB` total)**
  - `aletheia audit-check $HOME/Projects/wc-spec --safety-scan --include-host-hygiene`: **PASS (`80` files, `0` findings, `0` leaks, `0` host paths)**

---

## 4. Artifact SHA-256 Pin Table (`Foundation-0/wc-spec@6603dfdd3052`)

| File | `SHA-256` |
|---|---|
| `experiments/round_03_gemma31b_stage3/PREREGISTRATION.md` (unchanged) | `32cc8646c6a0743ddc541dcfe857e0fc301ecaf2f6c9545adb44611fa81f2838` |
| `experiments/round_03_gemma31b_stage3/REPORT.md` | `d695c8c4f07824ae05dc75cbd69890050905253198e4d6446507a8449071005e` |
| `experiments/round_03_gemma31b_stage3/results.json` (`29,237 B`) | `c56c4b682e31b3f3a26510546455417ff8f101ee1a234c45147cb5408fb0182d` |
| `experiments/round_03_gemma31b_stage3/verify.py` | `bd7bc8e23bec84176f51c15190b94eacc83d0059573357a8dfe733a9a895ba5c` |
| `infra/modal_stage3_gemma31b.py` | `fa4079cf978f8f890f6a472ee333efb9b1aa1ddcf8acdebc97bac7e8f034cb9` |
| `scripts/score_stage3_31b.py` | `55423dcf465cab052c0421200d515f2a5305e97730d09a750a2b8806a8175983` |
| `src/wc_spec/stage3_data.py` | `a1e1bdeee00c02162e9937629e884c9d8fb06a565a0ae095121efdeb1ace9c3e` |
| `experiments/INDEX.md` | `3ac74b655a693c16954afdca6b8a879a7a14235140ebad6a878414248ec18c84` |
| `README.md` | `6e07188fcf3e8e756d0f8c0e5dc3bfb26b985fb2274368d5f49b29592afccd68` |
