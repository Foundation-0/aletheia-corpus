# Brief: `astra-weight-space-sprint` — Weight-Space Programming & ML Braid Sprint via Devin `fusion` (`GPT-6.2 Astra` + `SWE-2.1`)

## Role & Profile
Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` and read `$HOME/Projects/expedition/scratch/DEVIN_MISTRAL_WIRING_RECEIPT.md` FIRST to use the exact verified `devin -p` `fusion` (`GPT-6.2 Astra` + `SWE-2.1` sidekick) invocation!

## Scientific Motivation (PI Insight — Burn Weekly `fusion` Quota Hard Before ~02:03 CST Reset!)
**`GPT-6.2 Astra`** is the original model family that made **weight-space programming** possible, and PI's Devin default (`fusion`) pairs **`GPT-6.2 Astra`** as primary architect with **unlimited `SWE-2.1`** as coding sidekick (plus free `swe-2-flash-*` for quick verification tasks). We have a ~8.5-hour window before Devin's weekly quota resets to push **Weight-Space Programming** across our 3 highest-leverage active research pillars!

## Absolute Constraints
- **`$0.00` live Modal/Meta/WC/Mistral/HF spend.** All experiments run strictly offline on CPU (`PYTHONDONTWRITEBYTECODE=1`, `PYCACHE=0`, `CUDA_VISIBLE_DEVICES=""`, `HF_HUB_OFFLINE=1`).
- **`K-06` Host Guard:** NEVER load multi-GB pretrained checkpoints (host `MemAvailable` is tight!). Use exact rational arithmetic (`fractions.Fraction`), NumPy, and lightweight synthetic PyTorch micro-models (`<5M` params, `<500 MiB` RAM) ONLY!
- **Strict `H4` Compliance:** Use `devin` default (`fusion` = `GPT-6.2 Astra` + `SWE-2.1`), `gpt-6-2-astra-*`, `swe-2-1-*`, or `swe-2-flash-*` ONLY — NEVER invoke any `claude*` model!
- **Laws 2, 3, 4, 5 (Zero Smuggling / Exact Oracles):** Every design MUST be steelmanned into exact mathematical operators, tested against **0-shared-code exact oracles** (`fractions.Fraction` / `int` / Lean `4.36.0`), **held-out OOD seeds**, **matched random-weight & naive-quantization nulls**, and **negative R5 falsification controls** (`3x -I -B`, `-I -O -B`, `-I -B -W error`, `0` bare `assert`s). Default novelty `N0` unless proven otherwise.

## Three Concrete Weight-Space Programming Missions (Invoke `devin -p` `fusion` Deeply!)

### Mission W1 — Exact Weight-Space Compilation Compatible with `SiliQuant v5` / `EKA-1` / `HBRI`
- **Portal Context:** Read concise slices (`<=120L` each) of:
  - `$HOME/Projects/hbri-platos-key/README.md` & `PAPER.md` (exact intertwiners, read-observability, constructive bottleneck holonomy, CSR non-interference)
  - `$HOME/Projects/sili-vertical/README.md` (EKA-1 MLA/MoE `.slqw v5` packed invariants)
- **Objective (via `devin` `fusion`):** Design, derive exact theorems for, and implement a **verifiable Weight-Space Compiler** (`studies/astra_weight_space_dec05/w1_ws_compiler.py`) that compiles a non-trivial algorithmic circuit (e.g., exact discrete parity/automaton/routing/threshold-invariant verifier OR exact low-bit linear/bilinear intertwiner) **directly into quantized low-bit transformer / MLA / MoE weights** (zero gradient descent!) such that:
  1. It executes with **exact (or provably bounded rational) fidelity** under `SiliQuant`-style integer/low-bit quantization (`4-bit` / `2-bit` + exact scales) AND preserves `HBRI` read-observability / CSR non-interference invariants!
  2. **Stage-1 Kill Gates (falsifiable):**
     - `KG-W1-1`: `100%` exact match vs independent `fractions.Fraction`/`int` reference oracle across `>= 1,000` held-out OOD inputs (including boundary/adversarial lengths & sign flips).
     - `KG-W1-2`: Provable separation vs matched random-weight null and naive post-hoc PTQ null (which fails quantization drift!).
     - `KG-W1-3`: R5 negative control (deliberate weight perturbation / bit-flip / broken scale MUST fail the verifier!).
     - `KG-W1-4`: Export a clean-room Pure-`Init` Lean `4.36.0` certificate (`studies/astra_weight_space_dec05/WSCompilerCert.lean`) proved with `0` axioms (`#print axioms` `[]`) and verified via `leanchecker --fresh RC=0`!

### Mission W2 — Closed-Form Weight-Space Surgery & Subspace Steering for HALO Safety-Utility (`wc-opti`)
- **Portal Context:** Read concise slices (`<=120L`) of `$HOME/Projects/expedition/scratch/HALO_WAVE2_R15_CLOSURE_RECEIPT.md` and key `wc-opti` training/reward files (`dr_grpo`, `kl_beta=0.05`, `2x ALLOW`/`T2/T3`, `+1.92 nats` separation).
- **Objective (via `devin` `fusion`):** Have `Astra 6.2` design a **Weight-Space / LoRA-Subspace Surgery Operator** (`studies/astra_weight_space_dec05/w2_lora_surgery.py`) specifically for post-RLVR safety-utility optimization (e.g., orthogonal null-space projection / spectral LoRA SVD surgical merging / TIES-DARE-exact-orthogonalization / task-vector conflict cancellation between `ALLOW` utility adapters and `T2/T3` refusal adapters):
  1. Derive exact linear-algebraic conditions where editing a LoRA weight delta `Delta W = B A` eliminates `T2/T3` policy violation projections while guaranteeing **zero first-order degradation** on the `ALLOW` utility subspace (`||Delta W * U_allow||_F = 0` or exact rational bound).
  2. Implement & test on synthetic multi-task rank-`r` LoRA weight matrices (matching `Gemma-4-31B` / `Muse-30B` LoRA structure in miniature) against naive linear averaging, naive TIES, and matched random-projection nulls (`3x -I -B` bit-exact + R5 negative controls).
  3. Produce a concrete, actionable **Wave-2.5 / Wave-3 HALO Integration Proposal** (saved in `studies/astra_weight_space_dec05/HALO_WS_SURGERY_MEMO.md`) specifying exact code hooks for `wc-opti` if Wave-2 evals show any remaining utility-vs-safety tradeoff!

### Mission W3 — Weight-Space-Programmed Micro-Specialist (`NanoCast` × `ProbFormer` `Eq.(33)` × `HBRI` Braid, `SOP-22b`)
- **Portal Context:** Read concise slices (`<=120L`) of `$HOME/Projects/expedition/scratch/NANOCAST_PROBFORMER_REPORT.md`.
- **Objective (via `devin` `fusion`):** Have `Astra 6.2` design & benchmark a **Weight-Space-Programmed Micro-Specialist** (`studies/astra_weight_space_dec05/w3_micro_braid.py`) that encodes:
  1. Exact `ProbFormer` shift-invariant calibrated attention/variance (fixing `Eq.(33)`!),
  2. Exact `NanoCast`-style spectral/spherical symmetry bases directly programmed into initial/frozen weight blocks (not learned blindly from random init!),
  3. Verified against matched random-init & un-shifted `Eq.(33)` baselines (`3x -I -B`, destructive-interference check per `SOP-22b`, R5 negative controls, `<500 MiB` RAM).

## Verification & Deliverables
1. All code, tests, Lean cert, and memos under `$HOME/Projects/expedition/studies/astra_weight_space_dec05/` (`PYCACHE=0`, `3x -I -B`, `-I -O -B`, `-I -B -W error`, `0 B` stderr, `leanchecker --fresh RC=0`, `audit-check PASS`).
2. Write comprehensive summary receipt `$HOME/Projects/expedition/scratch/ASTRA_WEIGHT_SPACE_SPRINT_RECEIPT.md` with exact verdicts (`PROMOTED` / `PARTIAL` / `FALSIFIED` per mission), metrics vs nulls, exact file SHA-256s, and how many `devin` `fusion` / `swe-2-1` calls were executed.
3. Update `cartography/EXPERIMENTATION_QUEUE.md` & `verification/AUDIT_LOG.md` with honest Law-4 results (`N0`/`N1` tags, exact/sampled oracle tags).
4. Final turn (`SOP-17`): send `post_message` (`<=8L`, `<=1,500 B`) starting with `@coordinator [done]` with mission verdicts, Lean/test/audit results, receipt path + SHA-256, and call `swarm_wait`.
