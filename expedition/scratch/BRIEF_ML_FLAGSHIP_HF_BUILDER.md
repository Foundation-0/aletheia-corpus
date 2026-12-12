# Brief: Converged ML Flagship HF Model Builder & Hackathon Credit Execution (`ml-flagship-hf-builder`)

Load worker profile `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/profiles/engineer.md`, `[REDACTED_SECRET:unix_home_path]/.agents/skills/aletheia-hf-publish/SKILL.md` (`SOP-13`), `[REDACTED_SECRET:unix_home_path]/.agents/skills/hf-cli/SKILL.md`, and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (`SOP-24`).

## Mission (PI Directives `LPI-38` + White Circle HALO Final-42h Sprint)
PI has **EXPLICITLY AUTHORIZED** spending our sitting hackathon credits (`Daytona $300`, `Brev ~$85.53`, `White Circle $342.19`, expiring **2026-12-13 23:59 PT**) to:
1. **Apply the convergences from our `191+` Astra repos + `PC-WSC` + `SiliQuant` + `Hone` + `Caelis` breakthroughs directly to ML** to build, rigorously verify, and publish **new flagship models on Hugging Face (`ahrazzle/...`)** following full `SOP-13` (`aletheia-hf-publish` + `apros` + real NVML power/energy telemetry + held-out benchmarks + `SHA256SUMS`); AND
2. **Execute our White Circle HALO final-42h clean-image W3A verifications & credit burn** (`FINDINGS_WC_HALO_READINESS_DEC12.md`) so ZERO credits expire unused and our hackathon entries are bulletproof!

**STRICT CONSTRAINTS:**
- **NO Modal spend** (Modal is FROZEN / ~$0).
- **STRICT `H4` (PERMANENT):** ZERO Claude on RL/quant/inference/WSP/model-arch.
- **ZERO secrets printed or leaked** — read Daytona / Brev / White Circle / HF API keys ONLY via env vars in scripts (NEVER print tokens to stdout/logs/repos!).
- **Host RAM/VRAM safety (`K-06`):** Keep heavy GPU/quantization builds on **Brev H200 / Daytona** (remote compute!) — NEVER OOM the local `31 GiB / 8 GiB VRAM` workstation! If running any local GPU sanity check, wrap via `host_resource_guard.py --exec --min-mem-gib 12 --require-gpu-idle`.
- **Stage ALL weights ONLY under `[REDACTED_SECRET:unix_home_path]/hf-releases/<model-slug>/`** (`WEIGHTS=0` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/` and all git repos!).

## Phase 1: Live Audit & Infrastructure Bring-Up (First ~10 min)
1. Query live Hugging Face download stats for `ahrazzle/*` via `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B` (`huggingface_hub.HfApi`) and inspect recent HF demand findings in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/` so we target the **exact highest-demand, highest-Pareto base architectures** (e.g., `Qwen3.5`, `Qwen4`, `Gemma-4-E4B`, `Llama-3.2/4`).
2. Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_WC_HALO_READINESS_DEC12.md` (`<=80L`) and verify live access to:
   - **Daytona (`$300` credits)** — inspect key file location (`ls` filenames only, NEVER `cat` keys!) and configure `daytona` CLI/SDK (`https://www.daytona.io/docs/`) to spin up clean GPU/CPU sandboxes cleanly!
   - **Brev (`~$85.53` credits)** — check `brev ls` / active or launchable H200/A100/L40S instances!
   - **White Circle (`$342.19` credits)** — verify live API reachability and check exact remaining balance!
3. Also check if `@astra-convergence-weaver` has posted `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/ASTRA_ML_CONVERGENCE_HANDOFF.md` — integrate its top operator braids immediately!

## Phase 2: Converged Flagship HF Models — Execute & Publish (`ahrazzle/...`, `SOP-13`)
Combine our ALREADY-PROVEN breakthroughs + brand-new Astra exact-certificate discoveries:
- **Flagship Track A — Converged Ultra-Low-Bit Quantized Flagship(s) (`SiliQuant v2 / PC-WSC × AWQ/GPTQ Guard × S220 0-bpw k_bias`):**
  - Fuse: (i) `PC-WSC` Wishart ridge damping $H_a = H + a I$ (`a=0.15`, curing GPTQ singular-Hessian collapse proved in `11Y` & `pc-wsc#5`), (ii) exact `AWQ` non-salient rounding-error guard (fixing the exact counterexample proved in `11W` where unconstrained salient scaling worsens realized quantization error!), (iii) `S220` Linear-RoPE `0-bpw` `k_bias` preservation, and (iv) `Gemma-4-E4B` `C2` sandwich post-norm (`pc-wsc#5`).
  - Target top-demand Pareto checkpoints (`Qwen3.5-9B`, `Qwen4-*`, `Gemma-4-E4B`, or highest-download `ahrazzle` follow-up) on **Brev H200 / Daytona GPU**!
  - Measure real held-out WikiText-2 / C4 PPL, real NIAH / MMLU-subset / GSM8K-subset accuracy, exact bit-width (`bpw`), AND real NVML power/energy (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run` + methodological disclaimer per `SOP-13`)!
- **Flagship Track B — Converged Compact Architecture / Post-Trained Flagship (`Hone-0` / `Caelis` $S^{d-1}$ + `11N` Token-Weighted Microbatch / `12P` Muon Orthogonalization / `11O` MLA-Absorb):**
  - Train/refine a genuinely differentiated compact flagship checkpoint on Brev H200 / Daytona (applying exact token-weighted loss fixing the `11N` variable-length gradient sign-reversal obstruction + `PC-WSC` / `Caelis` $S^{d-1}$ geometric regularization + `dr_grpo` / `Muon` orthogonalized updates), evaluated against a matched baseline under fixed seeds & held-out splits!
- **Flagship Track C — White Circle HALO Final-42h Verification & Credit Burn (Before Dec 13 23:59 PT):**
  - Run clean-image W3A verification & independent multi-modality White Circle API safety/utility eval sweeps (`opt-meta@7823ad21`, `opt-inkling@b3c52740`, `shared-safe-cache@032ec806`, `ft-meta@9857cfc9`) using Daytona/Brev + `$342.19` WC credits, and prepare exact push-ready PR/Space receipts (remembering to keep `ahrazzle/halo-private` & `wc-*` private until PI signs off on public cutover / collab cap!).

## Phase 3: `SOP-13` + `apros` Staging, Verification & Publishing
- For EVERY flagship model that beats matched baselines cleanly with verified telemetry:
  1. Stage under `[REDACTED_SECRET:unix_home_path]/hf-releases/<slug>/` with complete weights/config/tokenizer, `BENCHMARK_RECEIPT.json`, `SHA256SUMS`, upstream license/NOTICE, and an `apros`-vetted `README.md` model card (**0 internal IDs**, **0 host paths**, **0 secrets**, **0 model/vendor hype**, real NVML telemetry + disclaimer).
  2. Run `aletheia audit-check` on the card/scripts (`0` leaks).
  3. Publish to public Hugging Face under `ahrazzle/<slug>` using `aletheia-hf-publish` (`scripts/publish_hf_artifact.sh` or `hf upload` via `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B`) and verify live HF URL + SHA-256 readback!
- Write a crisp progress/completion receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ML_FLAGSHIP_HF_CREDITS_DEC12.md`, compute its `sha256sum`, post a `<=8`-line (`<=1,500 B`) status/done message to `@coordinator` with live HF URLs, exact benchmark deltas, credit spend/remaining, and HALO W3A status, and call `swarm_wait` in your final turn.
