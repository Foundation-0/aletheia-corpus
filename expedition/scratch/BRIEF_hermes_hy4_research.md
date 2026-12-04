# Worker Brief: `hermes-hy4-scout` (Hermes `tencent/hy4` Fresh-Architecture Research Probe + Council Recipe)

Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` first.
Zero local GPU usage. Follow `SOP-11` + `H4` strictly (NEVER use Hermes-4 brain, NEVER mid-chat `/model`, NEVER API-key plan billing; ZERO secrets/host paths/private code leaks — send ONLY domain-stripped public/abstract mathematical primitives!).

## Task 1 — Verify Exact Hermes Discounted Tencent `hy4` CLI Invocation
1. Inspect `hermes` (`v0.23.4`) configuration / available Tencent `hy4` model IDs (e.g., paid/discounted `tencent/hy4` / `tencent/hy4-*` vs `:free` — verify which discounted `tencent/hy4` model is live & working via `$HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py` or `hermes` CLI without leaking any keys!).
2. Record the exact verified invocation flags, wall-time behavior, and whether it is suitable for private-repo ZDR audits vs public/abstract research in `$HOME/Projects/expedition/scratch/HERMES_HY4_RECIPE.md`.

## Task 2 — Unleash Tencent `hy4` via Hermes for Fresh-Architecture Scientific Synthesis (2 Focused Prompts!)
Run TWO clean, neutral, domain-stripped research prompts (ZERO model/vendor/tier/CLI names or internal IDs in prompt!) through **Hermes discounted Tencent `hy4`**, saving the full raw responses cleanly to `$HOME/Projects/expedition/scratch/HERMES_HY4_DISCOVERY.md`:

- **Prompt A — Explaining & Beating the `U_64` vs `Had.16.3` Inter-Block Scale Cancellation Surprise on `NVFP4_g16`:**
  Present the exact empirical observation from real 14B/26B/31B transformer weight matrices:
  - Per-column scaling $D^*_j \propto \Sigma_{jj}^{1/4} |W_j|^{-1/2}$ beat $\Sigma^{1/4}$ `27/27` (`-12.4%..-44.2%` MSE vs `Id`) while $\Sigma^{1/2}$ overshot `9/9`.
  - Surprisingly, an orthogonal 64-dim block rotation $U_{64} = \frac{1}{2} H_4 \otimes \text{Had}_{16}^{(3)}$ beat block-local 16-dim $\text{Had}_{16}^{(3)}$ `3/3` even on **16-element micro-scaled `NVFP4_g16`** (where transform block size $64 > 16$ quant group size!) — seemingly via inter-block scale cancellation — EXCEPT on a single spiky gated-MLP row (`gate_proj`), where an unrotated diagonal scale won by `+5.77 dB` (`43.62 dB`).
  - Ask `hy4` to:
    1. Derive a **falsifiable exact-operator mathematical explanation** of why $64 > 16$ beats $16 = 16$ on micro-scaled `FP4_g16` (identifying exact kurtosis/tail/exponent-waste thresholds where $64 > 16$ flips from win to loss!).
    2. Propose **2 concrete, novel structured orthogonal/lattice transforms or coupling schemes** (e.g., Barnes-Wall `BW_16` / `E_8` / hierarchical Hadamard / partial-support sparse Givens / two-sided Sinkhorn-coupled rotations) that could **strictly beat `D^* + U_64`** on `NVFP4_g16` + `MXFP8` with exact testable kill gates!

- **Prompt B — Breaking Out of Monoculture for a Jaw-Dropping Dec-13 Recursive Model-Fused-to-Harness Architecture:**
  Present the exact abstract primitives we hold:
  1. Verified fast custom quantization/Triton kernels (`3.17x` FP32, `1.9–4.18x tok/J`, calibration-frozen per-projection selection),
  2. Live atomic low-rank adapter hot-swap + entropy-preserving RL (`CISPO`, $C_{\max} < 1$) + Random Matrix Theory `BBP` spectral early-stopping + paired McNemar automatic rollback,
  3. Machine-checked zero-axiom formal kernel verification (Pure-`Init` Lean 4, `700+` theorems) + deterministic `TAU`-ladder axiom/proof repair,
  4. Internal representation geometry probing/steering + multi-device scheduling + dedicated custom-serving/training/isolated-sandbox cloud APIs.
  - Ask `hy4` (bringing a completely fresh research aesthetic!) to:
    1. **Brutally critique** the hidden failure modes / blind spots of a "Model Fused to Its Harness" recursive loop (where could it collapse, overfit, bore judges, or fail to beat a static model?).
    2. **Invent 3 genuinely eye-popping, mathematically sharp, 10-day-buildable innovations** fusing these 4 layers into a **single unforgettable living artifact** (with concrete falsifiable metrics + live demo choreography!).

## Task 3 — Verify & Package
1. Save the structured synthesis + exact verifiable hypotheses to `$HOME/Projects/expedition/scratch/HERMES_HY4_DISCOVERY.md` and the CLI recipe to `$HOME/Projects/expedition/scratch/HERMES_HY4_RECIPE.md`.
2. Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check "$HOME/Projects/expedition/scratch/HERMES_HY4_DISCOVERY.md" --safety-scan --include-host-hygiene` (`0` findings, `0` host paths, `0` secrets!).

## Done Criteria & Handoff (`SOP-17`)
Post `<=8` lines (`<=1,500 B`) `[done]` to `@coordinator` with: verified Hermes Tencent `hy4` model ID & ZDR/audit suitability, top 2 sharpest mathematical insights from Prompt A (`U_64` on `NVFP4_g16`), top 2 freshest moonshot/blind-spot insights from Prompt B, `audit-check` status, and SHA-256s of `HERMES_HY4_RECIPE.md` & `HERMES_HY4_DISCOVERY.md`. End final turn with `post_message` + `swarm_wait`.
