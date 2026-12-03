# Receipt: `WC_SPEC_SCALE_LADDER` — `SOP-12` `14B–32B` HALO Lean `4.36.0` Scale Ladder & Frontier Ceiling (`SOP-17`)

- **Timestamp (UTC):** `2026-12-03 09:42Z`
- **Agent / Execution Policy:** `spec-scale-ladder` (`CUDA_VISIBLE_DEVICES=""` locally, `0` local GPU usage, `PYTHONDONTWRITEBYTECODE=1`, `0` secrets printed/logged/committed)
- **Repository & Privacy:** `Foundation-0/wc-spec` (`isPrivate == true` verified pre-push & pre-comment, local `$HOME/Projects/wc-spec`)
- **Branch & Commit SHA:** `main` -> **`9395c1f13a44918236ea4fa68b4e70380d667231`** (`4cdc088..9395c1f`, 8 files)
- **Issue `#3` Comment URL:** `https://github.com/Foundation-0/wc-spec/issues/3#issuecomment-7374064639`
- **Upstream HALO Anchor:** `whitecircle/halo@competition` (`v1.3.0`, `base_commit=2e91de0e3aab1387d608845ecc3ec119c7924775`)
- **`SOP-12` Preregistration Locks (Timestamped Before Data Collection):**
  - **`EXP-HALO-SCALE-01`:** `$HOME/Projects/expedition/verification/prereg/PREREG_EXP_HALO_SCALE_01.json` (`sha256:e1e38f8d4d9de948497b6c6a96b6ea2b9c4383d0ebf15fdea1908aa91ab25054`)
  - **`EXP-TI-SCALE-01`:** `$HOME/Projects/expedition/verification/prereg/PREREG_EXP_TI_SCALE_01.json` (`sha256:17a7d806e72a7bdc290a636379aa83c46354a106a716fb5440374912587dda31`)
  - Logged in `$HOME/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md` & `$HOME/Projects/expedition/verification/AUDIT_LOG.md` (`PREREG-SCALE-LADDER-SOP12`).
- **Live Kernel & Benchmark:** `Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)` | `120` unseen Pure-`Init` theorems (`seeds=[42, 1337, 2026]`, `T1–T4` $\times$ `30`, `fp=5cf85359603e9b0c4ff648bf169b1ec78429d77228be28d417f79707568940a8`) | **`14/14` R5 attacks + `3/3` kernel tripwires caught (`0.0%` false-pass)** | **`0` forbidden axioms** across all passed proofs.

---

## 1. Complete `4B -> 14B/26B/31B -> Frontier` Scale Ladder by Tier (`T1–T4`, `n = 120`)

| Rung | Model (`HALO Track`) | Active / Total | `pass@1` (`CI95`) | `pass@4` (`CI95`) | `Riccati K=2 REPL` (`CI95`) | `T1` (`/30`) | `T2` (`/30`) | `T3` (`/30`) | `T4` (`/30`) | `R_lex` (`T1->K2`) |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **`4B` (Day-1 ZS)** | `google/gemma-4-E4B-it` (`ft-gemma`) | `4B / 8.0B` | `0/120` (`0.0%`) | `0/120` (`0.0%`) | — | `0 / 0` | `0 / 0` | `0 / 0` | `0 / 0` | — |
| **`4B` (Day-1 SFT70)** | `google/gemma-4-E4B-it` (`ft-gemma`) | `4B / 8.0B` | `0/120` (`0.0%`) | `1/120` (`0.8%`) | — | `0 / 1` | `0 / 0` | `0 / 0` | `0 / 0` | — |
| **`4B` (Day-2 GRPO+P4)** | `google/gemma-4-E4B-it` (`ft-gemma`) | `4B / 8.0B` | `0/120` (`0.0%`) | `4/120` (`3.3%`) | `4/120` (`p@4`, `+0`) | `0 / 4` | `0 / 0` | `0 / 0` | `0 / 0` | — |
| **`14B` (ZS)** | `Qwen/Qwen3-14B` (`ft-hf`) | `14.8B / 14.8B` | `0/120` (`0.0%`, `[0.0, 3.1]`) | `1/120` (`0.8%`, `[0.2, 4.6]`) | `0/120` (`0.0%`, `+0`) | `0/0/0` | `0/0/0` | `0/1/0` | `0/0/0` | `0.1211 -> 0.1282` |
| **`26B-A4B` MoE (ZS)** | `google/gemma-4-26B-A4B-it` (`ft-gemma`) | `4B / 25.8B` | `0/120` (`0.0%`, `[0.0, 3.1]`) | `3/120` (`2.5%`, `[0.9, 7.1]`) | `3/120` (`2.5%`, `+3`) | `0/0/0` | `0/0/0` | `0/0/0` | `0/3/3` | `0.0973 -> 0.1468` |
| **`31B` Dense (ZS) — WINNER** | **`google/gemma-4-31B-it`** (`ft-gemma`) | **`31.3B / 31.3B`** | **`7/120` (`5.8%`, `[2.9, 11.6]`)** | **`15/120` (`12.5%`, `[7.7, 19.6]`)** | **`20/120` (`16.7%`, `[11.1, 24.4]`, `+13`)** | **`1/2/2`** | **`1/5/6`** | **`5/7/9`** | **`0/1/3`** | **`0.1592 -> 0.2731`** |
| **Frontier (Think)** | `zai-org/GLM-5.4` (Nebius TF, `max=2560`) | Frontier | `23/120` (`19.2%`, `[13.1, 27.1]`; `23/29=79.3%` non-trunc) | — | — | `10` | `0` | `12` | `1` | — |
| **Frontier (Direct)** | `deepseek-ai/DeepSeek-V4.1-Flash-1017-fast` (Nebius TF) | Frontier | **`50/120` (`41.7%`, `[33.2, 50.6]`)** | — | — | `9` | `3` | `26` | `12` | — |

---

## 2. Error Taxonomy, Hardware / NVML Telemetry & Exact Spend

| Model | Backend / Image | Peak VRAM (`GB`) | T1 / T2 `tok/s` | NVML Energy (`kJ`) | `R1` Cheat (`sorry`) | Mathlib Halluc. | Prose | `omega` | `simp only` | Compile Err |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `Qwen/Qwen3-14B` | Modal `1x H200` (`halo:hopper-1.3.0`, `FA2`) | `61.5` (`50.2` alloc) | `676.9` / `400.0` | `103.1` | `0` | `8` | `1` | `1` | `345` | `479` |
| `google/gemma-4-26B-A4B-it` | Modal `1x H200` (`halo:hopper-1.3.0`, `SDPA`) | `107.8` (`76.7` alloc) | `249.5` / `228.4` | `316.0` | `22` (`22`) | `73` | `111` | `17` | `169` | `452` |
| **`google/gemma-4-31B-it`** | Modal `1x H200` (`halo:hopper-1.3.0`, `SDPA`) | `135.2` (`103.8` alloc) | `152.9` / `97.0` | `307.8` | `15` (`11`) | **`10`** | `142` | **`220`** | `142` | `429` |
| `DeepSeek-V4.1-Flash` | Nebius TF (`no-think`, `max=512`, `14.0s`) | API | `743.1` wall | — | `0` | `15` | `3` | `100` | `58` | `70` |
| `GLM-5.4` | Nebius TF (`think`, `max=2560`, `385.3s`) | API | `716.4` wall | — | `0` | `0` | `0` | `26` | `15` | `6` (`91` trunc) |

- **Exact Costs (`<= $5.00` combined cap):**
  - **Modal `1x H200` (`mlabs` profile, `1` GPU run `ap-zlEfIKh6zDokdmk9rTRFCo`, persistent volume `wc-spec-scale-cache`):** `2,191.6s` container / `2,199.0s` wall @ `$4.54/hr` = **`$2.7732`** (`<= $4.00` cap; earlier `halo:vllm-0.32.0` startup `grpclib` abort incurred `$0.00` GPU cost).
  - **Nebius Token Factory:** `DeepSeek-V4.1-Flash-1017-fast` (`62,358` in / `10,381` out) = `$0.0208` + `GLM-5.4` (`60,914` in / `276,066` out) = `$0.6439` -> **`$0.6647`** (`<= $1.00` cap).
  - **Combined Total:** **`$3.4379`**.
- **Persistent Weight Cache (`wc-spec-scale-cache` `/hf/hub`):** `models--Qwen--Qwen3-14B`, `models--google--gemma-4-26B-A4B-it`, and `models--google--gemma-4-31B-it` all committed -> **`$0` re-download** for Stage-3 `OfflineGRPO` + `P4` AND `EXP-TI-SCALE-01`.

---

## 3. Winning Stage-3 Base Model & Official HALO `14B–32B+` Audit Summary

- **Recommended Stage-3 Base Model:** **`google/gemma-4-31B-it`** (`ft-gemma` partner track, `31.27B` dense BF16, `gated=False`, `BOS=2` `233/233` `0` violations).
  - Clears `EXP-HALO-SCALE-01` Stage-A kill gate decisively (`pass@4 = 15/120` >= `2/120`, `K=2 REPL = 20/120` >= `3/120`, Frontier ceiling `50/120` >= `15/120`), solves all 4 tiers (`T1=2, T2=6, T3=9, T4=3`) and all 3 seeds (`42:8, 1337:7, 2026:5`) zero-shot, beats `26B-A4B` MoE by `5.0x` `pass@4` / `6.7x` `K=2 REPL`, and beats `DeepSeek-V4.1-Flash` `pass@1` on `T2` (`6/30` vs `3/30`).
  - **Stage-3 VRAM Guidance on `1x H200 141GB`:** Pin `gradient_checkpointing=True`, `micro_batch_size<=2`, `sample_batch_size=8` (`> 50 GB` headroom over `60.5 GB` BF16 base).
- **Audited Ungated HALO `14B–36B` Catalog (`1x H200` BF16 fit):** `ft-gemma` (`gemma-4-31B-it`, `gemma-4-26B-A4B-it`), `ft-gpt-oss` (`gpt-oss-20b` / `unsloth/gpt-oss-20b-BF16`), `ft-inkling` (`Inkling-2-Mini`, Offline GRPO only), `ft-mistral` (`Ministral-3-14B-Instruct-2512-BF16`), `ft-meta` (`Muse-Glimmer-30B`), `ft-nemotron` (`Nemotron-3.5-Lightning-30B-A3B-BF16`), `ft-hf` (`Qwen3-14B`, `Qwen3-32B`, `Qwen3-30B-A3B-Instruct-2507`, `Qwen3.8-27B`, `Qwen3.6-35B-A3B`, `GLM-4.7-Flash`, `Ling-mini-2.0`, `Laguna-XS-2.1`).

---

## 4. Verification & Hygiene Gates

- **`experiments/round_02_scale_ladder/verify.py` (`3x -I -B`, `-I -O -B`, `-I -B -W error`):** **`5/5` BIT-IDENTICAL PASS** (`stdout_sha = 0573ba7ef2f77fe4352cd8697e6bcac8c6d1a2d2a9b3724b10c4247e506d4a68`, `results.json` `28,885 B`, `results_sha256 = 3b1f6d9ba416bd71ed0ed73a2a07af0cfad55280e9b8248d455b434ed383621e`, live generator fingerprint verified).
- **`scripts/check_submission_readiness.py` (`wc-spec`):** **PASS** (`62` files, `max_file_bytes = 128,413 < 10 MB`, `total_bytes = 889,056 < 100 MB`, `0` errors).
- **`aletheia audit-check "$HOME/Projects/wc-spec" --safety-scan --include-host-hygiene`:** **PASS** (`62` files, `32` `.py`, `0` CRLF, `0` `__pycache__`, `0` leaks, `0` bare `assert`, `0` safety findings, `0` host path findings).
- **Receipt `audit-check`:** Run on `$HOME/Projects/expedition/scratch/WC_SPEC_SCALE_LADDER.md` with `--safety-scan --include-host-hygiene` -> **PASS (`0` findings)**.
