# Task: `LPI-239` Stage 1 — Exhaustive Excavation of ALL Existing Internal Notes, GitHub Repos & Corpus Primitives for Our From-Scratch Bare-Metal Diffusion Architecture

## Objective
Before designing our transformational from-scratch pure-C++20 bare-metal diffusion architecture (`LPI-239`), perform a complete `Law 1` portal excavation across ALL our existing local notes, session reports, crystals, ledgers, and GitHub repos so ZERO prior insights from Raz or our prior waves are dropped or reinvented from scratch.

## Exact Sources to Excavate (Read Directly — Zero Guesswork!)
1. **Local `Moissanite-Labs/diffusion` & PRs `#2`, `#3`, `#4`, `#7` + Issue `#1` & `#5`:**
   - Check git history / PR diffs / files via `gh` or shallow clone in `/tmp/lpi239_excavate/diffusion` (clean up `/tmp/lpi239_excavate` when done!).
   - Extract EVERY formula, C++20 kernel primitive, relaminarization law, DSSC synchronous scan-cycle state machine, PLC gate analogy, turbulent-electricity vs laminar-data formulation, and Paper 3 v1 sections.
2. **Local `expedition` scratch & campaign reports:**
   - Search `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/` (including all `REPORT_W*`, `SOP27_WHY_PEEL_*`, `w19_*`, `w20_*`, `w21_*`, flow/PLC/omnidirectional/relaminarization/naked-chip/bare-metal notes!).
   - Search `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/` (`PI_IDEAS_LEDGER.md`, `PI_INBOX.jsonl`, `crystals/coordinator_crystal.md`, `frontier_portals.md` for flow dynamics, PLC, omnidirectional flow, language outside the model, turbulent/laminar, `hone`, `verge`, `MACRO`, `eigen-swa`, `Suffix-KKT`, `FL/Schur`, `Paper 2` Gate-Switch/Value-Brake, `H128` reversal, `PACT`, `JoDD`, `Denoising Residuals`, `qwenlinux`, `LightningDiT` VA-VAE, `MobileI2V`).
3. **`Moissanite-Labs/hone` & `Foundation-0/verge` (plus `Moissanite-Labs/interp` Paper 2 v3 & `Foundation-0/aletheia-corpus`):**
   - Inspect `Moissanite-Labs/hone` and `Foundation-0/verge` (via `gh api` or shallow clone in `/tmp/lpi239_excavate/`) to extract exact iterative refinement, convergence/halting certificates, loop invariants, and error-damping mechanisms!
   - Inspect `Moissanite-Labs/interp` Paper 2 v3 (`Gate-Switch` vs `Value-Brake`, negative attention-MLP opposition, inverse `||gamma||` radial compensation, catastrophic SwiGLU outlier origin).
   - Inspect our verified exact math operators from `coordinator_crystal.md` / `math0` / `aletheia-corpus`:
     - `FL & Schur` resolvent $O(N^3) \to O(N d^2)$: $\det(I_d + \lambda S) u^\top (I_d + \lambda S)^{-1} u = \sum_{m=0}^{d-1} \lambda^m u^\top B_m(S) u$, $S = \sum w_j u_j u_j^\top$
     - `SEAM-01` Cauchy-Schwarz / `Suffix-KKT` optimal allocation $x_i \propto \sqrt{a_i/c_i}$, $a(t) = \eta(t)^2 / \int_t^T \eta$
     - `PC-WSC` spectral ridge shift $H_a = H + a \bar{h} I$
     - `MACRO` tangent projection & `eigen-swa` row-shell spherical normalization + Kronecker SOAP eigenbasis shrinkage
     - `S220/S222` rotary linearity / gauge transport & `3-Chg` / `C1+C2+C8` Schur complement inertia.

## Rules
- **ZERO heavy PyTorch / `lake build` runs** — pure text/code/git excavation & exact operator extraction!
- **Law 5 (`Stage A -> Stage B`):** Strip metaphors down to exact mathematical operators, tensor shapes, memory layouts, computational complexity, AND list explicit **obstructions / failure modes** for every candidate primitive so the Stage-2 Frontier Architecture Ping-Pong (`gpt-6.3-astra` x `mistral-5-0-flash`) has rock-solid bedrock to build on!
- Clean up `/tmp/lpi239_excavate` before finishing.
- **ZERO em dashes (`—`)** anywhere in your report.

## Deliverable
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W21_LPI239_PRIMITIVES_DOSSIER.md` structured cleanly into:
1. **Exact Inventory of Raz's Prior Insights & Corpus Precedents** (with verbatim file/commit/PR citations: flow dynamics, turbulent electricity vs laminar data, PLC synchronous scan cycle, omnidirectional flow control, language conversion outside the model, naked-on-chip C++20, `hone`, `verge`).
2. **Unified Exact-Operator Catalog (`Stage A -> Stage B`)** across 6 architectural subsystems:
   - Subsystem A: Externalized Codec (`tokens/bytes/image patches <-> latent S^{d-1}`, zero vocab softmax inside diffusion core)
   - Subsystem B: Relaminarizing Flow & Global/Local Mixing (`FL/Schur` $(I+\lambda S)^{-1}$ global pressure projection in $O(Nd_h^2)$ vs windowed/causal attention + local shear viscosity + `Denoising Residuals` progress clock)
   - Subsystem C: Weight-Shared Looped PLC Scan Cycle (`Hone`/`Verge` halting certificate + explicit Paper-2 Gate-Switch / Value-Brake separation)
   - Subsystem D: Outlier-Free Spherical Training (`MACRO` tangent projection + `eigen-swa` row-shell normalization + Kronecker/SOAP curvature + `Suffix-KKT` batch/LR schedule)
   - Subsystem E: Native Hardware-Aligned C++20 Execution (`64 B` cache lines, `M`-tiled AVX-512 ZMM registers, cache-resident looped weights, native INT4/ternary/FP16-in-silicon path informed by `H128` reversal and `lxe/dsx` `T16`)
   - Subsystem F: Multi-Modal Compatibility (text/code bytes + 2D visual/image/video patches through swappable external codecs on the same core!)
3. **Explicit Obstructions & Kill-Gate Checklist** (the hardest mathematical and engineering failure modes that Stage-2 must solve before writing a single line of C++20 code).
