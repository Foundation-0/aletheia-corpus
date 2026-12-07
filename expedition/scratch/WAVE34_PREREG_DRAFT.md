# WAVE-34 Preregistration DRAFT — `EXP-Q121` (Track A Flagship Scale-Up)

- **Status:** DRAFT for PI review — **not dispatched, no shared ledger edited** (queue tail verified: `EXP-Q120` = Track S252 is the last assigned ID; next free = **`EXP-Q121`**).
- **Date drafted:** 2026-12-01 (UTC) · **Author:** Wave-34 Track A single-agent scout (`qwen`, 0 Claude, 0 subagents).
- **Proposed track home:** new `track-s253-flagship-scaleup-qwen-gemma/` (or fold into S234/S233 lineage on PI decision).
- **Evidence base:** `scratch/WAVE34_INKLING_FLAGSHIP_REPORT.md`, `WAVE34_INKLING_DAG.json`, `WAVE34_INKLING_INTERPOSE.json`, `w34_feasibility_results.json` (3× `-I` PASS).
- **Law-4 default:** `N0`. N1 candidates only where §9 of the report names an untried combination; prior-art anchors: LAMQ (MIT, `ShinMegamiBoson/lookatmyquant@20218779`), Kintsugi (Apache-2.0, `professorpalmer/Kintsugi-Inkling-2-Mini@dea82d54`), drost skill (MIT, `drost-ai/finetune-inkling-2-mini@9431d4af`), GMoE (arXiv:2611.36205v1), TRMP (arXiv:2610.18649v2), internal S183/S240/S251/S252.

## 1. Objective (one sentence)

Ship two ambitious, integrity-protected, sub-4-bpw flagships on the RTX 3080 Laptop 8 GiB + 31 GiB host — **`Qwen/Qwen3.5-9B` fully VRAM-resident** and **`google/gemma-4-26B-A4B-it` hot/cold MoE** — and test whether **(P,S) zero-bit folding (S251)** and **flash-aware router distillation (LAMQ Stage-2 transfer)** beat our standard SiliQuant A16/Block-H4 pipeline at matched bytes, with drost-mechanics attention-only LoRA-QAT as the post-quant adaptation arm.

## 2. Exact base models (live-verified 2026-12-01, all apache-2.0, gated=false)

| Role | Repo ID | HF sha | Params (safetensors) |
|---|---|---|---:|
| Qwen flagship base | `Qwen/Qwen3.5-9B` | `c202236235762e1c871ad0ccb60c8ee5ba337b9a` | 9,653,104,368 |
| Gemma MoE flagship base | `google/gemma-4-26B-A4B-it` | `4d7ae4984b7db7de8f8457170b3f1a419ee76d52` | 25,805,936,206 |
| Dense control (fits VRAM @4bpw) | `google/gemma-4-12B-it` | `43c9d014b231474fa7212dbb48a762566c2b255d` | 11,959,730,224 |
| Stretch dense 27B (public anchor exists) | `Qwen/Qwen3.8-27B` | `37561816e66b5b9153b1b64c10968c18c1e6f4a0` | 27,781,427,952 |
| Teacher references (no local BF16 load) | `Qwen/Qwen3.8-27B-FP8` (verified in search), `google/gemma-4-26B-A4B-it-qat-q4_0-unquantized` (verified in search), public API endpoints | — | — |
| Internal anchors | `ahrazzle/Silqing-2.0` (12,067,738,528 B), `ahrazzle/SiliGemma-3.0` (3,042,551,676 B), `ahrazzle/SiliQwen-3.0` (912,714,688 B) | per HF | — |

**Weights hygiene:** downloads to `$HF_HOME/hub` only; `WEIGHTS=0` inside `expedition/` except final quantized artifacts staged under the track dir; streaming layer-by-layer (peak host RAM ≤ 19 GiB, `MemAvailable ≥ 12 GiB` guard re-checked immediately before each pass); 0 multi-GB BF16 full-model RAM residency for 27B+ (55.6 GB > 31 GiB — stream from disk/mmap only).

## 3. Arms (CS-08 byte-matched where stated)

**Stage A — Qwen3.5-9B dense-hybrid (fully VRAM-resident, target 3.0 bpw A16, KV 3.0625 bpw H_8×Had.16.3, 4K/8K ctx):**
- `A0` uniform SiliQuant A16 Block-H4 @3.0 bpw (baseline, zero-cal S68 router).
- `A1` A0 + **S251 `p_coact_sopt_bh` (P,S) folding** at 0.000 extra bpw (scale-homophily + signed Rademacher anti-clustering per S252 obstruction; G∈{32,64,128}).
- `A2` **LAMQ-style per-row Fisher allocation transfer** (S240 mechanics, digit/task-weighted) at exact A0 byte parity (±0.5%).
- `A3` **inverted-allocation matched-byte null** (S240 Arm-3 design) + `A4` random-permutation null (5 seeds).
- `A5` **attention-only LoRA r32 QAT** (drost `--adapter release` mechanics: freeze all quantized MLP/expert weights, adapt BF16-resident attention projections + lm_head; exact `bf16(fp32(W)+(α/r)B@A)` merge; verify merged byte-count parity) on top of the best of A0–A2.

**Stage B — Gemma-4-26B-A4B MoE (4.5 bpw backbone VRAM + experts @2.0/3.0 bpw hot/cold, KV 3.0625 bpw, 4K ctx):**
- `B0` uniform A16 experts + HYST_2 residency (S183/Silqing mechanics; exact hot-count from `w34_feasibility_results.json`: 3,619/3,840 @2bpw, 2,461/3,840 @3bpw).
- `B1` B0 + (P,S) folding on expert SwiGLU (0 bpw).
- `B2` **flash-aware router distillation transfer**: straight-through teacher-KL vs native checkpoint + **differentiable cold-byte penalty** (LAMQ Arm-2a), fp32 routers, measured cold-read MB/token before/after; target ≥2× cold-traffic cut at ≤1 pp macro quality loss.
- `B3` static-bias + unmodified-router null (LAMQ Arm-2d analogue) and `B4` shuffled-router-target null.

**Stage C (stretch, gated on A/B success):** Qwen3.8-27B @2.0 bpw + quantized KV (7.184 GiB predicted — **kill if live arena > 7.2 GiB**) or 1.5 bpw pure; public head-to-head vs `shinmegamiboson/Qwen3.8-27B-LookAtMyQuant-7.2GB` on the **same 540-problem exact-answer math protocol family** (our own generated set, not their private set) + WT2 KL.

## 4. Exact controls & metrics

- **Quality:** WikiText-2-raw test PPL/KL (disjoint cal/eval, duplicate-purge per S251 protocol), GSM8K NLL + exact-match (200), ARC-Easy (64), Passkey 40/40 @4K/8K, 16K multi-needle where ctx fits; **task-break localization** (Kintsugi objective): per-task failure deltas vs teacher, not just averages.
- **Byte parity:** all allocation arms within ±0.5% of baseline bytes (exact `Fraction` accounting incl. fp16 group scales; SECDED parity excluded from bpw but reported).
- **Nulls:** 5-seed random (P,S) null (S251 G1 lesson: random RHT itself helps — report σ honestly), inverted allocation, shuffled router targets.
- **Systems:** static VRAM arena ≤ 7.2 GiB (0 dynamic decode alloc), host ≤ 19 GiB, 0 SECDED syndrome errors, 100 Hz NVML energy (UNCONTROLLED_LAPTOP disclaimer), decode tok/s vs roofline bound (94.6 @3bpw 9B; 35.4 @3bpw 26B-A4B).
- **Teacher access:** native FP8/QAT-unquantized checkpoints streamed for logit references, or public API; **never** dequantize 27B+ to BF16 in RAM.

## 5. Kill gates (falsifiable, pre-committed)

1. `KG-121-1` **Fit:** any arm exceeds 7.2 GiB live VRAM arena or 19 GiB host peak, or `MemAvailable < 12 GiB` during a pass → kill that arm (no swap thrash).
2. `KG-121-2` **(P,S) transfer:** A1/B1 fails to beat A0/B0 on ≥2/3 primary metrics (WT2 KL, GSM8K, ARC) at 0 extra bpw, OR beats only within 2σ of the 5-seed random null → report FALSIFIED (S251 G1 precedent), do not ship folding as a claimed win.
3. `KG-121-3` **Allocation transfer:** A2 trails A0 by > +0.15 WT2 PPL or > +0.02 GSM8K NLL at byte parity (S240 failure mode) → kill LAMQ-allocation arm; inverted null A3 within noise of A2 ⇒ allocation direction irrelevant (log as structural finding).
4. `KG-121-4` **Router distillation:** B2 achieves < 2× cold-MB/token reduction OR > 1.0 pp macro-4 loss vs B0 OR router training destabilizes SECDED-protected hot pool (any syndrome error) → kill.
5. `KG-121-5` **LoRA-QAT:** A5 merged adapter breaks byte-count parity, OR held-out NLL improves < 0.01 vs frozen base, OR base reasoning drift > 0.1% on held-out probes → kill merge path (fall back to ES readout line, no claim).
6. `KG-121-6` **Integrity/hygiene:** any SECDED/IRIS mismatch, any weight file inside `expedition/` outside staged artifacts, any Claude invocation, any private-repo read → hard stop + audit.
7. `KG-121-7` **Stage C:** 27B live arena > 7.2 GiB at 2.0 bpw + quantized KV → drop to 1.5 bpw or abandon stretch (no silent budget creep).

## 6. Non-Claude audit plan (SOP/CS-26 style)

- Execution: `qwen4-max` (or `gem-meridian`) on RTX 3080, `HF_HUB_OFFLINE=1` after staged downloads, `3x -I -B` selftests for every exact oracle, 0 bare asserts.
- R1: `aletheia audit-check --safety-scan --lean-audit` (where Lean oracles used) + `aletheia mutate` on verifiers (target 100% killed, null_mutant passed).
- R2 blinded confirmation by **two non-Claude CLIs** (`vibe mistral-large-4-0` + `muse --disable-shell`) per S244/S246/S249 precedent; union findings must close before any public promotion.
- Publication: private-first HF repos under `ahrazzle`, Apache-2.0 attribution chains (Qwen LICENSE, Gemma-4 LICENSE — **note Gemma-4 is Apache-2.0, verified live, not the old Gemma terms**), SHA256SUMS + verification_receipt.json; Foundation-0 PR workflow (author/merge `ahrazzle`, approve `43therean`, switch back) if a ledger repo is touched.
- **SOP-23 upstream obligations:** LAMQ MIT attribution if any code/recipe derived; Kintsugi Apache-2.0 attribution; **EXL3 upstream (`turboderp/exllamav3`) 404 — do NOT vendor or assume license**; TRMP repo license unclarified — ideas-only transfer, zero code copying; drost MIT attribution for LoRA mechanics documentation.

## 7. Budget & sequencing

- Disk ≤ 200 GiB staged (sources 9B 19.3 GB + 26B-A4B 51.6 GB + controls; outputs ≤ 15 GB); GPU ≤ 48 h total; wall ≤ 7 days; Stage A first (cheapest, fully-resident, LoRA feasible), Stage B second, Stage C gated.
- Pre-committed honest reporting: every falsified gate logged with numbers (S240/S251 precedent); novelty stays N0 unless a gate-passing combination survives blinded R2 + prior-art check.

## 8. Queue entry (format-matched to EXPERIMENTATION_QUEUE.md tail, for PI to insert — NOT inserted by this scout)

> | **`EXP-Q121` (`Track S253`)** | `2026-12-01` | **Wave-34 Track A Flagship Scale-Up (`PI Insight steelman CONFIRMED`, `Law-4: N0 default`, `STRICTLY NON-CLAUDE`):** Qwen3.5-9B fully-VRAM-resident 3.0 bpw A16 flagship + Gemma-4-26B-A4B 2.0/3.0 bpw hot/cold MoE flagship on RTX 3080 8 GiB; test S251 `(P,S)` 0-bpw folding × LAMQ-style Fisher allocation (S240 mechanics) × flash-aware router distillation (LAMQ Arm-2a transfer) × drost-mechanics attention-only LoRA r32 QAT, against uniform A16 + inverted/random/shuffled nulls at exact byte parity. **Kill gates:** arena >7.2 GiB / host >19 GiB; folding ≤2σ vs 5-seed null; allocation >+0.15 WT2 PPL; router <2× cold-cut or >1 pp loss; LoRA merge parity/NLL drift; any SECDED/Claude/private violation. | `scratch/WAVE34_INKLING_FLAGSHIP_REPORT.md` + `WAVE34_PREREG_DRAFT.md` -> `Qwen/Qwen3.5-9B`, `google/gemma-4-26B-A4B-it`, `Moissanite-Labs/{siliquant,siliqwen,siligemma,silikernels}` | CPU-preflight -> RTX 3080 (`K-06` guarded, `0` Claude) | **`DRAFT — PENDING PI APPROVAL (WAVE-34 TRACK A)`** |
