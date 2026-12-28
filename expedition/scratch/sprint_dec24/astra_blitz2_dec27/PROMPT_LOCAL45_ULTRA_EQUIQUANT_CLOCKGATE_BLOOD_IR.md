# Task: Build & Formally Certify `EquiQuant` + `ClockGate` + `Anti-Flip` + `TensorInterp-IR` (`LOCAL45_ULTRA`)

You are a frontier systems/ML/verification architect running at maximum depth on CPU (`CUDA_VISIBLE_DEVICES=""` — local GPU is PAUSED!). Build a standalone, publication-grade, **100% locally runnable, CPU-verified, Lean 4.37.1 (`--fresh`) certified** deliverables package that maximizes our post-blitz Model Forge & Architecture value!

## Workspace & Hard Constraints
- Confine ALL writes strictly inside:
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local45_ultra_equiquant_clockgate_blood_ir/`
- Clean shippable tree at `.../local45_ultra_equiquant_clockgate_blood_ir/deliverable/`
- **ZERO GPU/PyTorch/CUDA calls (`CUDA_VISIBLE_DEVICES=""`), ZERO model downloads, ZERO `mathlib` builds (`import Init` ONLY in Lean 4.37.1, verified via `lake build --wfail` and `lake env "$HOME/.local/bin/leanchecker" --fresh -v <Module>`).**
- **ZERO external prose leaks:** Follow `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` for `deliverable/README.md` and docs (zero internal IDs like `LOCAL45`/`LPI-`/`SOP-`/`sprint_dec24`/`aletheia`/`Track S`/`EXP-Q`/`AUDIT-`/`CS-`, zero `/home/` paths, zero model/vendor/CLI names, zero em dashes). Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <doc> --dupes --strict` (`0` failures, `0` warnings).
- Use `PYTHONDONTWRITEBYTECODE=1`, `OMP_NUM_THREADS=2`, exact `int` / `fractions.Fraction` oracles + zero-warning C++17 (`g++ -O3 -std=c++17 -Wall -Wextra -Werror`) where helpful + NumPy/SciPy (CPU-only via `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B` or stdlib `python3 -I -B`).

## Scientific & Engineering Deliverables (All 4 Pillars Unified in One Clean Package!)

### Pillar 1: `ClockGate` — Certified Dissipative-Equilibrium Adaptive Early-Exit Engine
- Implement exact, parameter-free adaptive depth/iteration halting for iterative/looped attention & `LoopedWSP`-style blocks via quotient-shadow clock rates (both Fisher–Rao and $L_1$ / margin-certified bounds).
- Prove & verify exact certificate condition guaranteeing **ZERO changed top-1 predictions** whenever `ClockGate` halts early, AND test adversarial near-tie / high-kurtosis falsifiers where naive heuristics fail while certified `ClockGate` refuses to halt prematurely.
- Benchmark on CPU (`>= 10` seeds, `>= 10,000` sequences + stress/adversarial margin distributions) in Python + C++17: measure exact iteration reduction (%), wall-clock speedup, and exact `0` flip rate vs uncertified entropy/logit-delta baselines.

### Pillar 2: `EquiQuant` + `Anti-Flip` — Dissipative KL-Flow Quantization & Scale-Reversal Guard
- Implement `EquiQuant` (exact KL / Fisher-metric gradient-flow quantization codebook & scale optimizer) and `Anti-Flip` (generalized-eigenvalue Hessian-perturbation detector & guard preventing non-monotone bit-width accuracy reversals, e.g. `5->4->3->2` bit flip traps).
- Design a clean, modular C++17 + Python API directly drop-in compatible with our post-blitz `SphereMap` / `SiliQuant` Model Forge (quantizing real structured linear/attention/MoE-expert layers on CPU synthetic + real scikit-learn/handwritten-digit or deterministic structured tasks — NO downloads!).
- Include explicit adversarial falsifier suite proving: (a) where ordinary nearest-rounding and calibrated rounding suffer catastrophic scale-flip (`100% -> 0%`), (b) where `Anti-Flip` + `EquiQuant` preserves monotonicity, and (c) an explicit counterexample showing the exact boundary/impossibility of any purely local 3rd-cumulant flip detector!

### Pillar 3: `TensorInterp-IR` (`Blood`-Inspired Exact-Rational Abstract-Interpretation Verifier)
- Build a standalone exact-rational (`fractions.Fraction` / exact integer) abstract-interpretation IR verifier inspired by `anomalyco/blood`'s BIR design, targeting neural & continuum operators poorly suited to monolithic Lean proofs:
  - Exact rational **zonotope + interval** propagation through affine layers, spherical LUT-4 / LUT-3 dequantization tables (`SphereMap`), `Loxo-Rel` signed relative transport, `LoopedWSP` bounded-iteration contractions, and `ClockGate` margin guards.
  - Automatic certified verification of: (1) Lipschitz upper bounds, (2) zero-flip quantization margin certificates, (3) equilibrium contraction certificates, and (4) non-existence of scale-reversal jumps in certified input regions.
  - Include negative/tamper tests verifying that corrupting ANY weight, scale, LUT entry, or margin bound immediately triggers exact counterexample witness rejection!

### Pillar 4: Lean 4.37.1 Zero-Axiom Formalization (`import Init` Only)
- Formalize and compile with `lake build --wfail` and `lake env "$HOME/.local/bin/leanchecker" --fresh -v <Module>` a unified, zero-`sorry`, zero-custom-axiom (`#print axioms` checked!) Lean 4.37.1 library proving:
  1. Exact `ClockGate` zero-flip soundness theorem (margin + contraction bound $\implies$ argmax invariance at all future steps).
  2. Autonomous pure-gradient-flow non-periodicity obstruction (discrete/Lyapunov descent excludes nontrivial cycles).
  3. Exact rational zonotope soundness theorem for `TensorInterp-IR` (every concrete evaluation lies inside the abstract rational zonotope / interval envelope, compositionally across affine + bounded-error quantization ops).
  4. Exact `Anti-Flip` generalized-eigenvalue / margin preservation sufficient condition + finite witness refuting universal local monotonicity.

## Packaging & Verification Checklist
- Self-contained `deliverable/` with: `README.md`, `SPECIFICATION.md`, `src/` (Python + C++17), `lean/` (Lean 4.37.1 project), `tests/` (unit + adversarial falsifiers + tamper rejections), `results/` (JSON + CSV benchmarks), `reproduce.sh`, and `SHA256SUMS` (`sha256sum -c SHA256SUMS` 100% OK, zero junk files, zero `__pycache__`, zero `.o`/temporary build clutter outside reproducible targets or cleanly excluded from `SHA256SUMS`).
- Verify `verify_apros_gate.py --dupes --strict` (`0` failures, `0` warnings) on ALL markdown files inside `deliverable/`.
- Write a crisp `<= 35 line` receipt to:
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local45_ultra_equiquant_clockgate_blood_ir/ASTRA_LOCAL45_ULTRA_RECEIPT.md`
  with exact benchmark numbers, tamper rejection counts, Lean theorem count + `leanchecker --fresh` status, `SHA256SUMS` count + manifest digest, and strict `apros` gate result.
