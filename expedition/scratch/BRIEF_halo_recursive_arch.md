# Worker Brief: `halo-recursive-arch` (`EXP-HALO-RECURSIVE-HARNESS` — PI Insight `SOP-12` Capture & Exact-Operator Blueprint)

Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` first.
Zero local GPU usage. Zero pushes to GitHub (read-only excavation + local blueprint/ledger capture only). Strictly enforce `H4` (zero Claude on RL/inference/HALO), `0` `license:null` code reuse, and `0` host-path/secret leaks (`$HOME` only in written docs).

## PI Insight (2026-12-03 13:59 CST — `SOP-12` Mandatory Zero-Drop Capture)
> "can we use the hackathon and halo platform to make a recursively learning and adapting model mused [fused] to its harness like we previously explored in the siliconcordat org with its multiple layers as well as moissanite-labs/exo and weft and possibly other m labs repos"

## Task 1 — Zero-Title-Memory Repo & Platform Excavation (Laws 1, 4, 5, SOP-9/10)
Inspect the ACTUAL files/repos (NEVER rely on memory):
1. **`$HOME/Projects/halo-private` (`whitecircle/halo@competition` `v1.3.0`, cutoff `Dec 10 22:59 UTC`):**
   - Inspect repo structure, README, rules/evaluation contract, submission format, harness/API/worker/training/inference hooks, and constraints (what runs offline vs during eval, what tracks/prizes exist, whether online/recursive test-time or closed-loop harness adaptation is allowed & rewarded!).
2. **`siliconcordat` org (`gh repo list siliconcordat --limit 50 --json name,isPrivate,description,licenseInfo,defaultBranchRef` + local `$HOME/Projects/` clones):**
   - Excavate the exact multi-layer architecture explored in `siliconcordat` (all layers, exact operator interfaces, repo names, branches/PRs, licenses).
3. **`Moissanite-Labs` org (`gh repo list Moissanite-Labs --limit 50 --json name,isPrivate,description,licenseInfo,defaultBranchRef` + local clones):**
   - Specifically inspect **`Moissanite-Labs/exo`**, **`Moissanite-Labs/weft*`** (`weft-loom`, `weft`, `SiliQuant`, `SiliKernels`, `HoloSphere`, `SiliSense`, `transverse-interp`, and any other relevant M-Labs repos!).
   - Extract exact reusable, verified primitives (e.g., atomic `SlicedLoRALinear` hot-swap, `Weft` / `SiliStack` quant+kernels, `exo` distributed/multi-device execution/routing, `transverse-interp` probing/steering hooks).
4. **Live `wc-opti` Round 05 (`$HOME/Projects/wc-opti/round_05/`) & `wc-spec` Round 04 (`$HOME/Projects/wc-spec/round_04/`):**
   - Map our ALREADY PROVEN engines directly into the recursive loop: `D^* = Sigma^{1/4}|W|^{-1/2}` + cal-frozen selector + FP32-exact Triton `U_64` (`3.17x` FP32, `1.9–4.18x tok/J`), `CISPO` (`C_max<1`, anti-entropy-collapse), `G10_BBP` (spectral early-stopping / anti-overfitting), `Pure-Init` Lean 4.36.0 verifier + `TAU`-ladder / `K=2` repair, `@43therean`'s paired McNemar retention gate (`PR #4`).

## Task 2 — Exact-Operator Synthesis: Model Fused to Its Harness (`EXP-HALO-RECURSIVE-HARNESS`)
Design a concrete, falsifiable **4-Layer Coupled Recursive Architecture** $(M_t, H_t, K_t)$ mapped directly onto `whitecircle/halo@competition` (7-day sprint to `Dec 10 22:59 UTC`):
- **Layer 0 (Silicon / Kernel / Execution — `siliconcordat` + `wc-opti` R05 + `Moissanite-Labs/exo` + `SiliStack`):** exact throughput/J multiplier buying `2–4x` more verified rollouts per unit budget + distributed/heterogeneous scheduling if HALO supports multi-worker/multi-GPU.
- **Layer 1 (Plastic Weight / Adapter Loop — `Weft` + `SlicedLoRA` atomic hot-swap + `CISPO` + `G10_BBP`):** closed-loop online/episodic weight/adapter updates with zero entropy collapse (`CISPO`) and spectral overfitting halt (`G10_BBP`).
- **Layer 2 (Active Verification & Obstruction-Feedback Harness — `wc-spec` + `TAU`-ladder + `Pure-Init` rewriter + `transverse-interp`):** deterministic zero-cheat kernel/verifier oracle that converts failures into exact minimal counterexamples + verified repair pairs $(x, y_{\text{fail}}, \text{err}, y_{\text{pass}})$ AND steers/probes internal representations (`transverse-interp`!).
- **Layer 3 (Anti-Collapse Recursive Gate — Monotone Improvement + Zero Reward Hacking):**
  - Strictly immutable external verifier / kernel hash (`Oracle-Lock` — the model can NEVER edit or weaken its own judge!).
  - Paired McNemar non-regression gate (`wc-spec#4`) on held-out retention split.
  - Matched-compute static-harness / non-recursive baseline control (proving the recursive coupling itself yields strictly positive held-out gain!).
  - Honest accounting of **what fits HALO's exact rules/eval harness** vs **what is an obstruction or out-of-scope for Dec 10** (Law 2 + Law 4 — zero handwaving!).

## Task 3 — Mandatory `SOP-12` Disk Capture + Preregistration
1. Write the full blueprint & Stage-1 preregistration spec (including exact `KG-1..KG-6` kill gates, compute budget plan across `Modal H200` + `Nebius $117.98 TF / $25 B300` + `Baseten $100` + `Meta $100 exp Dec 9`, and 7-day execution roadmap to Dec 10) to:
   `$HOME/Projects/expedition/scratch/HALO_RECURSIVE_HARNESS_BLUEPRINT.md`
2. Append `EXP-HALO-RECURSIVE-HARNESS` cleanly to `$HOME/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md`.
3. Append a timestamped **Preregistration Amendment** + `HALO_RECURSIVE_HARNESS_BLUEPRINT.md` SHA-256 to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
4. Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check "$HOME/Projects/expedition/scratch/HALO_RECURSIVE_HARNESS_BLUEPRINT.md" --safety-scan --include-host-hygiene` (`0` findings, `0` host paths, `0` secrets!).

## Done Criteria & Handoff (`SOP-17`)
Post `<=8` lines (`<=1,500 B`) `[done]` to `@coordinator` with: exact HALO (`whitecircle/halo@competition`) rule/hook verdict (YES/PARTIAL/OBSTRUCTED + why), key verified building blocks found across `siliconcordat` + `Moissanite-Labs/{exo,weft*,...}`, preregistered Stage-1 experiment + kill gates `KG-1..KG-6`, `EXPERIMENTATION_QUEUE.md` & `AUDIT_LOG.md` updated confirmation, `audit-check` findings, and blueprint SHA-256. End final turn with `post_message` + `swarm_wait`.
