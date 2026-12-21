# Task: Deep Source-Level Operator Extraction of `lxe/{dsx,q4x}` & `hustvl/{LightningDiT,MobileI2V,Moebius,DiffusionVL}` (+ `fermionresearch/qwenlinux` & `1337isnot1337/{riemann-hypothesis-solved,catalan-constant}` Quick Audit)

## Objective
Using `subq-savant-1.4-free`'s 4M context (zero heavy PyTorch runs — pure source-code/math/PR excavation!), perform deep `K-11` source-level operator extraction across our highest-value newly discovered author-graph gems so we can immediately act on them in Wave 2C (quantization/kernels), Paper 3 v2 (unifying image/video + multimodal + text/code diffusion per `LPI-238`), M1 Max handoff, and `1337isnot1337` collaboration.

## Targets to Excavate at Full Source Depth
### Pillar 1 — Quantization & Bare-Metal Kernels (`lxe/dsx`, `lxe/q4x`, `fermionresearch/qwenlinux`)
1. **`lxe/dsx`** (MIT, inspect main + open PRs `#36-#49` & key branches):
   - Extract the exact `T16` fractional-rate trellis encoding/decoding algebra (`KA + 0.5 bpw`), the 3-instruction codebook decode kernel, and the infinity-norm bound.
   - Compare directly against our verified **`PCWSC-VB` (unrotated W4 G32 + INT8 Value-Brake) + `M`-tiled AVX-512 GEMM** AND our **`H128` reversal discovery** (where Hadamard-128 smeared outliers across four 32-element groups). Specifically answer: does `T16` trellis require Hadamard pre-rotation, or can `T16` combine with `PCWSC-VB` Value-Brake protection + `M`-tiled AVX-512 / CUDA decode without triggering the `H128` group-smearing penalty?
   - Identify any concrete bug, missing CPU/AVX-512 path, or exact operator transfer we could either adopt in `Moissanite-Labs/{quant,diffusion}` OR contribute back to `lxe`!
2. **`lxe/q4x`** (MIT, especially branch `exp/gsq-rco-quant`):
   - Extract the exact `gsq-rco-quant` algorithm (what is GSQ/RCO?) and the zero-VRAM 41 GB n-gram table + async prefetch architecture.
3. **`fermionresearch/qwenlinux`** (Apache-2.0):
   - Extract how the compiled `RV32IMA` CPU-in-weights runs inside Gated DeltaNet weights: exact tensor layout, instruction dispatch mechanism, failure modes, and whether the same bare-metal state-transition trick ports to our bare-metal DSSC diffusion architecture!

### Pillar 2 — Image/Video & Multimodal Diffusion Bridge (`hustvl/{LightningDiT,MobileI2V,Moebius,DiffusionVL}`)
4. **`hustvl/LightningDiT`** (MIT, plus open PR `#90`):
   - Extract exact `VA-VAE` alignment loss (marginal distance + marginal cosine against DINOv2) and check how its geometric regularization of latent covariance maps onto our Paper 3 v2 holospheric / spherical-normalization (`MACRO`/`eigen-swa`) & relaminarization equations.
5. **`hustvl/MobileI2V`** (Apache-2.0, including `coreml` & `distillation` branches!):
   - Extract the `0.27B` flow-matching I2V architecture, distillation objective, and **Apple Silicon CoreML attention kernel** details — directly actionable for both our image/video diffusion integration (`LPI-238`) and our M1 Max handoff (`Moissanite-Labs/diffusion#5`).
6. **`hustvl/Moebius`** (0.22B inpainting, GLSA/GLCA + open PRs `#1,#7,#8`) & **`hustvl/DiffusionVL`** (Apache-2.0, AR-VLM to block-diffusion VLM):
   - For `DiffusionVL`: inspect exact attention mask, prefix KV-cache mechanics, vision tower vs language backbone module names (critical for protecting the vision tower + Paper-2 Value-Brake layers in INT8/BF16 while quantizing the language backbone to `PCWSC-VB` W4 G32 in Wave 2C!).
   - For `Moebius`: extract exact post-hoc GLSA/GLCA injection equation and check if it transfers to bidirectional/block dLLMs.

### Pillar 3 — Collaborator Quick Audit (`1337isnot1337/{riemann-hypothesis-solved,catalan-constant}`)
7. Inspect README, Lean version, `sorry`/custom `axiom` counts (strict grep, zero builds!), license status, and exact mathematical statements of `1337isnot1337/riemann-hypothesis-solved` and `1337isnot1337/catalan-constant` so we know whether there are real gaps/improvements/verifications we can help our collaborator with later (using our `verge` / Lean tooling).

## Rules
- **ZERO heavy PyTorch / `lake build` execution** — pure source/API/git/math inspection (clone shallow `--depth 1` into `/tmp/savant_deep_w21/` and clean up `/tmp/savant_deep_w21/` when done!).
- Apply **Law 5 (`Stage A -> Stage B`)**: report exact equations, file paths, commit SHAs, line numbers, AND explicit **obstructions / falsifiers** where an analogy does NOT transfer.
- **ZERO em dashes (`—`)** in your report!

## Deliverable
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W21_SAVANT_DEEP_DSX_HUSTVL.md` containing:
1. Exact `Stage A -> Stage B` operator table across all 7 repos (pinned commit SHAs, licenses, exact equations, file:line refs, exact obstructions).
2. Concrete **Wave 2C Blueprint** for:
   - (a) `T16` / `gsq-rco-quant` x `PCWSC-VB` x `M`-tiled diffusion kernel test (with explicit kill gate vs W4 G32),
   - (b) `hustvl/DiffusionVL-Qwen2.5VL-3B` multimodal dLLM quantization + prefix-cache spec (exact module names to protect vs quantize!),
   - (c) Paper 3 v2 image/video + multimodal unification section (`LightningDiT` + `MobileI2V` + `Moebius` + bare-metal DSSC + `open-dcoder-0.5B` + `H128` reversal).
3. Concrete `1337isnot1337` collaborator triage table (`sorry`/axiom count, license, actionable help opportunities).
