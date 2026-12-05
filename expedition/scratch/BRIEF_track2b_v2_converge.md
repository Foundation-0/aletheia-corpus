# Assignment: Track 2B — Optimal Converged Multi-Family `sili-vertical` v2 Rollout & HF Jobs Staging

## Context
- Track 1 (`ahrazzle/SiliQwen-4-35B-A3B-8GB-B2-Pro`, NO "v1" in title) is `100%` `[BLINDED PASS]` LIVE.
- Track 2A (`Moissanite-Labs/sili-vertical@d092a47b`) just cleared **`[BLINDED PASS]` (`0 P0 | 0 P1`)** with `11.952 tok/s` (`79.68x` vs Py) in `6.989 GiB` VRAM / `2.23 GiB` RAM on RTX 3080 8 GiB, `18/18` zero-spill `sm_86` kernels, `17/17 []` Lean `4.36.0`, and Reddit 3-pass Cold/Warm/Soaked telemetry + Center-2 proprioception.
- PI has GREENLIT paid HF Jobs runs (`$150` HF credits, `ahrazzle` / `M-Labs`, `rtx-pro-6000 $2.75/hr`, `h200 $5/hr`; NOVEL USE ONLY, 0 routine inference).
- PI directive: nail the **optimal converged architecture stack FIRST** so we do NOT redo each model family repeatedly across:
  1. `SiliQwen-4` v2 (flagship v2 built directly on `sili-vertical` + `packed_q5` KV + `TR-harmony` TokenPage PLE + `5.5 MiB` async `DeltaW_ctx` LoRA + Center-2 proprioception)
  2. `Gemma` (`Gemma-4-31B-it` / dual-purpose synergy with HALO)
  3. `gpt-oss` (verify exact public HF repo ID & Apache-2.0 license)
  4. `Meta` (open-weights Llama/Muse family — check exact best candidate + license)
  5. `Mistral` (check exact best recent Apache-2.0 MoE/dense candidate)
  6. `Nemotron` (NVIDIA Nemotron hybrid Mamba/Transformer — verify exact HF repo & SSM/GDN bridge to `sili-vertical`!)
  7. `Inkling` (`thinkingmachines/inkling-*` — verify if public open weights exist on HF; report honestly if API-only/unreleased!)
  8. Bonus high-leverage target: `SiliGoedel-V3` (`7.40 GiB` local 8GB Lean prover)

## Required Execution Steps (`$0` Staging + Local Verification First — DO NOT launch paid HF Jobs yet!)
1. **Model Family & License Feasibility Matrix (`SOP-4`, `SOP-13`):**
   - Check actual public HF repos, licenses, parameter counts, architectures (MoE vs dense, GQA/MLA/Mamba/GDN hybrid, vocab size, gated status), and exact `8 GiB` RTX 3080 VRAM + RAM feasibility using `hf` CLI / HF API (read `aletheia-hf-publish` & `hf-cli` skills if needed).
   - Be 100% honest (Law 4): if a family (e.g. `Inkling` or a gated model) has no public downloadable weights or incompatible license, flag it explicitly as `BLOCKED / NO_PUBLIC_WEIGHTS` instead of guessing!
2. **Converged Optimal Operator Matrix (Zero Redo Design):**
   - Inspect `$HOME/Projects/expedition/repos/sili-vertical/` (`<=120L` slices) and determine the exact **unified v2 operator stack** (`.slqw v4/v5` universal multi-architecture container, which kernels generalize immediately vs which require 1 small architecture adapter such as Mamba-2/SSM for Nemotron or dense FFN for Gemma/Mistral, exact `packed_q5` KV sizing, TokenPage PLE sizing, and Center-2 thermal/page-fault governor).
   - Identify **exact structural blockers / destructive interference** (`SOP-22b` — e.g., remember `5-Design+Q5 -> Cataglyphis` died from pretrained basis misalignment, and QSI inside MoE routing died on Zipf simplex — DO NOT re-introduce killed ideas!).
3. **Minimal-Cost HF Jobs Execution Blueprint + `SiliQwen-4 v2` Recipe:**
   - Verify `hf jobs` CLI flags/flavors/pricing cleanly (read-only check; `$0` spend in this step!).
   - Build & locally verify (`3x -I`, `audit-check`, `--cpu-selftest`, `R5` negative controls — ZERO multi-GB local model loading without `host_resource_guard.py --min-mem-gib 12`!) a clean **converged multi-family packing/eval script** (`sili-vertical` compatible) in `$HOME/Projects/expedition/repos/sili-vertical/` (on a new branch `feat/track2b-multi-family-v2` so `main @ d092a47b` stays pristine `[BLINDED PASS]`!) OR staging script in `$HOME/Projects/expedition/scratch/track2b_v2/`.
   - Calculate exact itemized cost & wall-time per family on `hf jobs` (`rtx-pro-6000` vs `h200`), keeping total Phase-1 rollout strictly `<= $60` of `$150` HF credits, starting with **`SiliQwen-4 v2` -> `Gemma-4-31B-it` -> `Nemotron`/`gpt-oss`/`Mistral`/`Meta` -> `SiliGoedel-V3`**.
4. **File Contention Guard:**
   - Do NOT edit `cartography/frontier_portals.md`, `cartography/EXPERIMENTATION_QUEUE.md`, or `cartography/operator_cards.json` (other workers are updating those concurrently). Put your full blueprint, cost table, and preregistered kill gates into `$HOME/Projects/expedition/scratch/TRACK2B_CONVERGED_V2_PLAN.md` (with `sha256sum`).
5. **Clean Handoff:**
   - Stay `<350K` context (`PYTHONDONTWRITEBYTECODE=1`, 0 secrets/host-path leaks, `WEIGHTS=0`, `ELF=0`).
   - Final turn: `post_message` (`<=8L`, `<=1500 B`, `[done]`, plan path + SHA-256 + family matrix summary + verified dry-smoke + itemized HF Jobs cost) AND call `swarm_wait` in the same turn.
