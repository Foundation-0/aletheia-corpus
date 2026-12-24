# Brief: LPI-327 — Exact-Operator Convergence Between Dec 24 Waves & Moissanite-Labs/diffusion

Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/PREREG_LPI327_DIFFUSION_CONVERGENCE.md` first. Enforce Laws 1–5 strictly (0 vocabulary smuggling; explicitly kill any mere metaphor).

## 1. Full Repo & Local Diffusion Excavation (SOP-9 + SOP-18 + SOP-19)
- Clone `Moissanite-Labs/diffusion` into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/diffusion_convergence/repo_diffusion` (read-only excavation — do NOT push to remote yet).
- Enumerate ALL branches (including non-`main`), ALL open PRs and their diffs vs `main`, and ALL open/recent issues on `Moissanite-Labs/diffusion` (and check sibling `Moissanite-Labs` diffusion repos/artifacts if referenced).
- Also inspect local diffusion folders:
  - `[REDACTED_SECRET:unix_home_path]/hf-releases/diffusion`
  - `[REDACTED_SECRET:unix_home_path]/Projects/diffusion-paper-v1`
  - `[REDACTED_SECRET:unix_home_path]/Projects/diffusion-ddpm-ddim-noise-schedule-certs`
  - `[REDACTED_SECRET:unix_home_path]/Projects/diffusion-ddim-noise-schedule-certs`
  - `[REDACTED_SECRET:unix_home_path]/Projects/astra-w7s-heat-diffusion-cranknicolson-certs`
- Run `python3 -I -B "$HOME/Projects/expedition/tools/portal_ingest_interpose.py" --title "Moissanite-Labs/diffusion Dec24 Convergence" --text "<domain-stripped bare operators from diffusion repo>" --json` (do NOT pass `--rag-db`) to capture RAG interposition hits across our 7 pillars.

## 2. Bare-Operator Cross-Pollination Audit Against All Dec 24 Waves (Stage A -> Stage B)
Inspect the exact artifacts from our Dec 24 waves:
- **Wave A (Hardware-MCP / Woodbury-Schur / `SEIG-5` / Repaired V3 Triton Kernel):**
  - `scratch/sprint_dec24/gpu_async_hardware_mcp/GPU_ASYNC_HARDWARE_MCP_V3_REAL_LLM_REPORT.md`
  - `scratch/sprint_dec24/gpu_async_hardware_mcp/SOP27_WHY_PEEL_GPU_ASYNC_MCP_V2.md`
  - `scratch/sprint_dec24/ANKHDJET_PORTAL_AND_MCP_REPORT.md`
- **Wave B (Paired-RoPE Hermitian Lift — `Moissanite-Labs/weft#529`):**
  - `scratch/sprint_dec24/SUMMARY_WEFT_PAIRED_ROPE_PR.md` + `scratch/sprint_dec24/weft_paired_rope_pr/memory/paired_rope_hermitian/`
- **Wave C (Exact Obstructions `exact-obstructions#1/#2` & `quotient-lp-bounds#29` & `LPI-326` QLP Why-Peel):**
  - `scratch/sprint_dec24/SUMMARY_MATH_PR_WAVE_2.md` + `scratch/sprint_dec24/wave2/`
- **Wave D (Counterfactual Harness `counterfactual-harness#1`):**
  - Check local `counterfactual-harness` repo or summary in `scratch/sprint_dec24/`.

For EACH candidate bridge (plus any unexpected bridge you discover directly inside `Moissanite-Labs/diffusion`!):
- Strip labels (`Stage A`) -> bare mathematical object (`Stage B`).
- Specifically test concrete hypotheses AND try to falsify them:
  1. **Diffusion Parallel Token/Patch Batching + Cross-Step Temporal Coherence vs AR `B=1` / Per-Token GEMV Wall:** Why did `LPI-325c` fail real Qwen speed (`0.431x` at `B=32` with per-token dynamic masks) while `4096^2` shared-mask hit `3.72x–9.63x`? Does diffusion (or discrete masked diffusion `mdlm`/`bd3lm` / DiT patch-batching / noise-step reuse) naturally supply **shared step-level / trajectory-level masks** and **large effective batch sizes** (`B >= B*(3x)`) + **Woodbury-Schur low-rank cross-step updates** `t -> t-1`, OR does `B > B*(1x) ~ 119.5` on `sm_86` actually push DiT INTO the dense cuBLAS regime where sparse Triton loses?! (Compute the exact `sm_86` crossover for `Moissanite-Labs/diffusion`'s actual architectures!)
  2. **Coarse-to-Fine Denoising SNR Schedule <-> `SEIG-5` Hysteretic Budget Switching (`(10,4) -> (14,8)`):** Can early high-noise / late low-noise denoising steps map onto an exact SNR-conditioned Woodbury/Schur information gain controller (not just thermal throttling)?
  3. **Paired-RoPE `U(1)` Hermitian Lift <-> 2D/Axial/Bidirectional RoPE in Diffusion (`DiT` / `dLLM`):** Does `U(1)` Hermitian pairwise invariance transfer cleanly to 2D spatial RoPE or cross-step KV/feature caching in `Moissanite-Labs/diffusion` (or is standard dot-product attention already `SO(2)`-invariant for single-pair relative position, making it a killed metaphor unless 3-way/higher-order binding or phase-cancelling memory is present)? Be BRUTALLY honest!
  4. **Quotient-LP / Exact Obstructions (`L_inf` exact rational brackets, `C_5` SDP gap `12/25 < 1/2`, Schur-determinant product rule) <-> DDPM/DDIM/Discrete-Diffusion Noise Schedules & Step-Allocation Certs:** Look directly inside `Moissanite-Labs/diffusion` and `diffusion-ddpm-ddim-noise-schedule-certs`! Is there an exact minimax-LP / Schur-complement / quotient-bound operator ALREADY sitting in `Moissanite-Labs/diffusion` that connects verbatim?
  5. **Counterfactual Harness <-> Diffusion Trajectory / Cache / Step-Skip Interventions:** Exact causal counterfactual verification with matched nulls.

## 3. Build & Verify ONE Concrete Falsifiable Stage-1 Probe (CPU-only, Exact-Q / Deterministic)
- Pick the **#1 highest-EV surviving exact-operator bridge** discovered above (or test the top 2 if compact!).
- Build `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/diffusion_convergence/verify_diffusion_convergence_lpi327.py` using `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`, zero bare `assert`s, zero warnings).
- Include:
  - Exact rational (`fractions.Fraction`) or zero-shared-code independent oracle verification directly on objects/schedules/equations from `Moissanite-Labs/diffusion`,
  - Matched null controls (e.g., uniform/shuffled schedule or random mask/cache null),
  - `>= 6` planted faults (`100%` caught),
  - 3-mode R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`, bit-identical stdout + SHA-256).

## 4. Deliverables
1. Detailed report `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/diffusion_convergence/DIFFUSION_CONVERGENCE_LPI327_REPORT.md` containing:
   - Full `Moissanite-Labs/diffusion` repo/branch/PR/issue inventory (with exact commits & file:line),
   - Scored **Surviving Exact-Operator Bridges** table (`bridge`, `bare operator`, `source file:line`, `diffusion file:line`, `unchanged check`, `kill-gate`, `next concrete strike`),
   - Explicit **Killed Metaphors** table (every rejected analogy and WHY it failed Law 5),
   - Stage-1 probe results, planted faults, matched null comparison, and 3-mode R4 SHA-256.
2. Compact receipt (`<= 35` lines) `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/SUMMARY_LPI327_DIFFUSION_CONVERGENCE.md`.
