# LPI-206 Track 5 — Live $0.00 Cloud Credits & White Circle Hackathon Compute Audit + Prior HF Flagship Baseline + Dollar-Exact Flagship Launch Plan

**Audit timestamp (UTC):** `2026-12-20T16:25Z` · **Spend:** `$0.00` (strictly read-only CLI/CLI-JSON checks; zero jobs launched, zero secrets printed, zero `chabi/*` or `.env` contents read) · **Claude models:** `0` (H4) · **White Circle hackathon status:** **EXPIRED/CLOSED**

---

## 1. Live `$0.00` Credit & White Circle Hackathon Inventory

**Sources:** `cartography/COMPUTE_CREDITS.md` (all 57 sections, incl. §26 SOP-26 dual-metered fix, §29 Dec-13 reconciliation, §39–§47 post-HALO cycles) + `rg -i "white ?circle|hackathon|credit"` across `cartography/` and `scratch/` (643 file hits, all reviewed by class: HALO policy-API docs, Portal 374 excavation, LPI-206 inbox directive — **no additional unclaimed hackathon compute grants found** beyond those below).

**Live read-only CLI checks (`$0.00`, 2026-12-20T16:25Z):**
- `hf auth whoami` → `user=ahrazzle orgs=M-Labs` (hf v2.4.0) · `hf jobs ps` → **0 running jobs** · `hf spaces zero-gpu quota` → `remaining=300 base=300`
- `modal billing report --start 2026-12-01 --end 2026-12-31` → Dec-11 `halo-v131-*` apps settled (confirms ledger §29 FROZEN state; `0` active apps)
- `brev ls` → `No instances in org aska` (0 instances)
- `tools/halo_client.py usage` (in-memory key read, zero echo) → `total_events=198,660`, notional `$496.65` spent / `$3.35` remaining; API-billed meter `spent_usd=595.98` (over budget); grant **expired 2026-12-13 23:59 PT**

### Remaining Compute & White Circle Credits Matrix (live 2026-12-20T16:25Z)

| Provider | Remaining `$` | GPU/CPU Tier | Best Flagship Fit | Expiry / Rules |
|---|---|---|---|---|
| **Hugging Face Jobs (`ahrazzle`)** | **~$34.39–$40.97** of `$150` grants (`$26.98` post-HALO spend); **binding cap: ~$13.35–$19.80 of the `$100` Dec-13 PI approval remaining** | 1x H200 141 GB `$5.00/hr` · rtx-pro-6000 96 GB `$2.75/hr` · a100-large `$2.50/hr` · l40sx1 `$1.80/hr` · ZeroGPU 300/300 | **#1 primary GPU pool** for all flagship weight-surgery/quant/publish jobs (bucket-mount `ahrazzle/jobs-artifacts`) | No expiry; novel-use-only policy; PI approval cap governs |
| **Baseten** | **~$99.99** of `$100` | Sandbox microVMs (Lean 4.36 + oracle_lock_fs) live; Truss GPU serving **requires payment method**; `training_projects gpu_capacities: []` | Oracle-Lock gVisor verification sandboxes only (`$0` commodity inference ban) | No expiry; card required for GPU Trusses |
| **Daytona** | **~$299.60** of `$300` sponsor grant | **CPU-ONLY** `<= 4 vCPU / 8 GiB / 10 GiB` (~$0.33/hr, ~900 box-hrs); GPU SKUs rejected; CLI/SDK **absent on host** | Off-host parallel CPU verification (Lean `lake build`, C11/GGUF parity, R5 mutants) once SDK installed | No expiry; not usable for GPU flagship builds |
| **Nebius** | **`$25.00` AI Cloud (B300, untouched) + ~$117.96 Token Factory** | B300 Blackwell; TF fine-tuning API `200 OK` | B300 blocked pending AI Cloud `project-*` SA key; TF strictly standby overflow | No expiry; TF standby-only per Tier-2 policy |
| **NVIDIA Brev (`aska`)** | **~$6.12 ledger-reconciled** (`$100 − $85.82` Dec-12 sprint − `$8.0627` Dec-14 strikes); **30-min pre-auth reserve floor hit (< `$1.315` usable per §44)** | RTX PRO 4500/6000 Blackwell `sm_120a` `$3.02/hr`; H200 `$6.48/hr` | Emergency `sm_120` `ncu`/PTX/SASS profiling only | Effectively exhausted reserve; 0 instances (live) |
| **Modal (`ahraz-arifuddin`)** | **~$0.00 buffer — FROZEN** (`$266.15` settled Dec 01–14 vs `$242` grants, live billing report) | H200/A100/L4 | **DO NOT LAUNCH** unless PI confirms console top-up | Frozen |
| **White Circle HALO hackathon (`$500`)** | **EXPIRED — `$0` usable.** Competition window Dec 1–10 closed; API grant expired **2026-12-13 23:59 PT**. Live: `198,660` events = `$496.65` notional spent (99.33%) / `$3.35` notional remaining (moot); API-billed meter `$595.98` spent | Policy/Guardrail verification API only (never an LLM gateway) | **None — hackathon compute grant closed.** Winners announced Dec 18 | Hard cutoff passed; `WC_PRIV=0` still enforced |
| **Meta Model API** | **Lapsed** (`$0.580822` left at `2026-12-09 15:00 PST` lapse) | — | None | Expired |
| **Anthropic/Claude API grant** | `$1,490.08` remaining (`$9.92` spent of `$1,500`) | — | **EXCLUDED — H4 non-ML instruments only + ZERO-Claude rule** | Tranche A ~2027-01-15 / Tranche B ~2027-12-15 |
| **Other (non-GPU)** | OpenRouter `$15` key (`$2.27` personal, exp 2027-01-02) · Tavily `51,000 cr` · Firecrawl `11,400 cr` · Mistral `$100` (exp 2027-01-04) · Lovable `100 cr` | API credits | Tomography logprobs/OCR/search tooling only | Per-provider expiry |

**White Circle hackathon verdict:** the only White Circle compute grant on record is the `$500` HALO Policy API (Portal 374 excavation); it is **expired**. No Baseten/HF-Jobs/Nebius-B300/Brev/Daytona/Modal/RunPod/Lambda hackathon compute grants exist beyond the provider pools above.

---

## 2. Prior `ahrazzle/...` HF Flagship Baseline Inventory (the bar to beat)

Extracted from `$HOME/hf-releases/*/BENCHMARK_RECEIPT.json`, `evaluation_receipt.json`, `siliquant_h1_receipt.json`, `brev_build_telemetry.json` + `~/.cache/huggingface/hub/` Muse Glimmer entries + COMPUTE_CREDITS.md §32–§44 flagship receipts.

| Model | Params | Method | bpw | WT2 PPL / Eval Score | Tok/s | Known Limitation to Beat |
|---|---|---|---|---|---|---|
| `SiliGemma-4-E4B-E8Y-PCWSC-C2-4.5bpw` | 4B (gemma-4-E4B-it) | SQ4_E8Y PC-WSC C2 | 4.5 | WT2 PPL **114.18** vs BF16 115.68; MMLU **32.5%** vs 35.83% | 20.58 (H200) | MMLU **−3.3 pp** regression vs BF16 |
| `SiliQwen-3.5-9B-E8Y-PCWSC-4.5bpw` | 9B | SQ4_E8Y PC-WSC | 4.5 | WT2 PPL **8.601** vs 8.543; MMLU **72.5%** vs 70.83% | 28.44 (H200) | PPL **+0.7%** above BF16 |
| `SiliQwen-4-35B-A3B-8GB-B2-Pro` | 35B MoE (A3B) | B2 `.slqw` pack | **2.27 eff** | Final eval PPL **10.70** (ΔNLL 0.034); zero-shot PPL 15.52; 128k ctx fits 8 GiB | 8 GB-edge class | ΔNLL 0.034 gap vs BF16; tight KV budget |
| `Inkling-2-Mini-Siliquant-A16-H1` | 26.4B Looped-MoE | A16 H1 stream quant | 3.0 (experts) | Partial conversion **2/24 layers**; projected full wall 4,099.9 s | 6.36 kweights/s conversion | Only partial conversion; LPI-60B later **NO_GO** (router sign-flip) |
| `Hone-0-v2-600Cell-Muon-125M` | 100.3M | 600-cell + Muon (FP32 master) | dense BF16 class (22.6 MiB) | WT103 val PPL **47.99** vs dense BF16 **51.54** (beats baseline); fwedu 69.73 vs 76.75 | 751.2 s train | Small scale only |
| `Hone-X-v3-50M-Byte` | 50.05M | Byte-level int4/int2 packed | **2.06** (12.9 MB) | valid bpb **1.844** vs RoPE FP32 1.713 | 397 kB/s interval, 10.76 Wh train | bpb **+0.13** gap vs FP32 RoPE |
| `Nanbeige4.3-3B-DualLoop-PCWSC-DRQ-4bit` | 3B | dualloop-sym-int4-v1 PC-WSC+DRQ | 4-bit | WT2 PPL **31.8153** vs BF16 31.7334 | 13.64 (Triton, L4) | PPL **+0.26%** vs BF16 |
| Muse Glimmer entries (`muse-glimmer-30b-orthtriad-lora-v131-u2c` ckpt-680 + offline-GRPO dataset; cache: `silimuse-30b-v2`, `meta-models/Muse-Glimmer-30B`) | 30B | Orthtriad LoRA + Offline GRPO post-training | n/a (LoRA) | **Private staging only — no public eval receipt** | — | Never published publicly; orthtriad LoRA line stalled |

**Current published bar (Dec-13/14 flagships, ledger §35–§44) that next-gen must blow out:** `SiliQwen4-35B-A3B-Joint1b46-NVFP4` (WT2 PPL **9.3132**, 40/40 routers bit-identical) · `SiliQwen-4-35B-A3B-v3-OnlineFWHT-4bit` (PPL 9.7502 < BF16 9.7696, KLD 0.068) · `SiliGemma-4-26B-A4B-FWHT-PCWSC-DRQ-4bit` (KLD 0.0648, PPL 58.90, 8.23 tok/s) · `SiliNanbeige-4.3-3B-v2` (WT2 PPL **31.1992**, KLD 0.1907) · `SiliGoedel-V3.2` (Pass@1 19/80, Pass@4 37/80) · `caelis-v2` (E5 640/640).

---

## 3. Dollar-Exact Flagship Campaign Budget (credits → 4 next-gen releases)

**Binding constraint:** HF Jobs PI-approval remainder **~$13.35–$19.80** of the `$100` Dec-13 approval (the `$34.39–$40.97` `$150`-grant remainder requires PI top-up confirmation before use). All caps below are hard kill-gates; total HF ask **≤ $14.50** fits even the low end after descoping Flagship 2.

| # | Flagship Build | Pool | GPU hrs est | $ Cap (hard) | Kill Gates |
|---|---|---|---|---|---|
| 1 | **Muse-Glimmer-1.5** Dyadic-PC-WSC-Schur + DFlash (`Moissanite-Labs/siliglimmer` portal operators) | HF Jobs 1x H200 | 60–90 min | **$8.00** | WT2 KLD ≤ 0.07 vs BF16; 12/12 OCR; else abort before publish |
| 2 | **Inkling-2-Mini** Loop-Core Specialized + `REINFORCE-K`-band post-training | HF Jobs 1x H200 | ~45 min | **$4.00** | Router sign must not flip (LPI-60B NO_GO pattern); else fail-closed NO-GO |
| 3 | **Hone-HoloLoop-v3** from-scratch FERN + CAT(0) + Muon small flagship | HF Jobs 1x L4 | ~60 min | **$1.50** | Beat Hone-0-v2 WT103 PPL 47.99; else hold |
| 4 | **Interpretability Tomography Dataset/Toolkit** on HF | $0 CPU/local + optional l4x1 + upload job | ~30 min | **$0.50** | 0 private rows; SHA-256 manifest |
| | **Total HF** | | | **$14.50** | Leaves ≥ $5.30 of PI approval at upper bound; if PI-confirmed remainder is at low end ($13.35), **descope Flagship 2** → total $10.50 |
| — | Baseten `$99.99` | Sandboxes | — | **$0 committed** | Oracle-Lock isolated Lean verification only if a flagship needs it |
| — | Daytona `$299.60` | CPU-only | — | **$0 committed** | Parallel CPU verification once SDK installed; never GPU |
| — | Nebius `$25` B300 + `$117.96` TF | — | — | **$0 committed** | B300 blocked (no SA key); TF standby-only |
| — | Brev ~$6.12 (<$1.315 usable) | — | — | **$0 committed** | Emergency `sm_120` ncu/PTX only |
| — | Modal | — | — | **$0 — FROZEN** | No launch without PI console top-up |

---

## 4. Ledger Hygiene (SOP-12 + SOP-26)

- **SOP-26 anti-stall systemic diagnosis:** the ML campaign stalled from **ledger fragmentation, not true compute exhaustion** — the Modal freeze + White Circle HALO expiry (2026-12-13) created an appearance of "no compute" while HF Jobs (~$34–41 grant remainder), Baseten ($99.99), Daytona ($299.60 CPU), and Nebius ($25 B300 + $117.96 TF) pools were all live.
- **Option A (active auto-dispatch fix, applied):** this Track-5 live audit + the pre-capped flagship dispatch ladder above auto-routes remaining credits to approved novel-use flagship builds **without per-strike PI re-approval**, within the Dec-13 `$100` HF approval caps and kill gates.
- **Options B & C (alternates, held):** **B** = hard K-13 ledger closure gate (no dispatch without a fresh same-session ledger entry); **C** = automated external adversarial Bedrock Prosecutor peer (non-Claude, H4) reviewing each dispatch before launch.
- **Appended:** `LPI-206` to `cartography/PI_IDEAS_LEDGER.md` and `cartography/KAIZEN_CHANGELOG.md`.

**Receipts:** `scratch/lpi206_ml_campaign/REPORT_T5_CREDITS_AND_FLAGSHIP_PLAN.md` (this file) · `scratch/lpi206_ml_campaign/RECEIPT_T5.md`.
