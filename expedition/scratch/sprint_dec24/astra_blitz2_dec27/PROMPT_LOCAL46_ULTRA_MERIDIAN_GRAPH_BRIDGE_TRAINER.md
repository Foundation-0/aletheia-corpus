# Task: Solve & Formally Certify End-to-End Learnable `Meridian` Graph-Bridge + Kurtosis-Gated `W80`/`VQ` Braided Engine (`LOCAL46_ULTRA`)

You are a frontier ML-architecture, C++17 systems, and Lean 4.37.1 verification architect running on CPU (`CUDA_VISIBLE_DEVICES=""` — local GPU is PAUSED!). Build a standalone, publication-grade, **100% locally runnable, CPU-trained & verified, Lean 4.37.1 (`--fresh`) certified** deliverables package solving the single hardest bottleneck in post-Transformer neural-symbolic computing: **training the probabilistic-to-deterministic Graph-Bridge end-to-end from raw untyped token sequences without hand-supplied typed programs, AND certifying OOD length generalization (`L<=16` train -> `L=2048` test) even under aggressive sub-4-bit quantized backbone weights!**

## Workspace & Hard Constraints
- Confine ALL writes strictly inside:
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local46_ultra_meridian_e2e_bridge/`
- Clean shippable tree at `.../local46_ultra_meridian_e2e_bridge/deliverable/`
- **ZERO GPU/PyTorch/CUDA calls (`CUDA_VISIBLE_DEVICES=""`), ZERO model downloads, ZERO `mathlib` builds (`import Init` ONLY in Lean 4.37.1, verified via `lake build --wfail` and `lake env "$HOME/.local/bin/leanchecker" --fresh -v <Module>`).**
- **ZERO external prose leaks:** Follow `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` for `deliverable/README.md` and all docs (zero internal IDs like `LOCAL46`/`LPI-`/`SOP-`/`sprint_dec24`/`aletheia`/`Track S`/`EXP-Q`/`AUDIT-`/`CS-`, zero `/home/` paths, zero model/vendor/CLI names, zero em dashes). Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <doc> --dupes --strict` (`0` failures, `0` warnings).
- Use `PYTHONDONTWRITEBYTECODE=1`, `OMP_NUM_THREADS=2`, strict C++17 (`g++ -O3 -std=c++17 -Wall -Wextra -Werror` + ASan/UBSan test run!) + NumPy/exact `fractions.Fraction`.

## Scientific & Engineering Deliverables (Must Actually TRAIN & GENERALIZE on CPU!)

### 1. End-to-End Learnable Probabilistic-to-Deterministic Graph-Bridge (`Meridian-Bridge`)
- **Problem to solve (NO hand-wired typed oracle shortcuts at inference!):** Given ONLY raw integer token sequences (with distractors/noise tokens!) trained via real gradient descent (analytical backprop in C++17/NumPy, verified by finite-difference checks `< 1e-8`!) strictly on short sequences (`L <= 16`) across **4 distinct algorithmic domains**:
  1. **Multi-hop pointer chasing** (with distractor edges/tokens)
  2. **Non-abelian $S_5$ group word composition**
  3. **$\mathbb{F}_2$ parity / graph-cycle boundary tracking**
  4. **Arbitrary-length multi-digit carry-propagating addition**
- Design and train an **end-to-end differentiable-to-discrete bridge** (e.g., annealed temperature / straight-through / margin-regularized discrete operator router that maps learned token embeddings into deterministic graph-layer primitives: node/edge write, associative parallel-prefix compose, exact carry/XOR step, and read-out).
- **Mandatory OOD Proof & Falsifiers (`>= 10` seeds):**
  - Train strictly on `L <= 16` (`<= 200` training examples per task, fast on CPU in C++17!).
  - Evaluate OOD at `L = 32, 64, 128, 512, 1024, 2048` (`>= 200` held-out trials per length) against matched-parameter pure attention / MLP / unregularized soft-routing baselines!
  - Measure exact **router margin** $\gamma_{\min}$ after training and verify whether trained weights achieve `100%` OOD accuracy at `L = 2048` (and explicitly diagnose & report any seed/regime where router margin collapses -> exact failure-mode characterization!).

### 2. Braided Quantization Resilience (Kurtosis-Gated `W80` Spherical / VQ + Isolated Router Guard)
- Test what happens when you quantize the trained `Meridian-Bridge` backbone weights to `4-bit` and `3-bit` (comparing naive uniform RTN vs our **Kurtosis-Gated `W80` Symmetry-Reduced Spherical / VQ** quantizer + **Router Margin Isolation Guard**!).
- Prove & experimentally demonstrate the exact **braided synergy**:
  - Naive uniform quantization breaks router margin and crashes OOD accuracy at `L = 2048`!
  - Protecting the tiny `< 3%` router parameter slice (or ensuring quantization perturbation $\varepsilon_Q < \gamma_{\min} / 2$) while compressing the backbone keeps **`100%` OOD exactness at `L = 2048`**!

### 3. High-Performance C++17 Engine (Compiled `-Wall -Wextra -Werror` + ASan/UBSan Clean!)
- Implement both training (backprop + finite-difference gradient verification!) and inference (batch & streaming up to `L = 8,192`) in strict C++17 with exact cross-parity against Python/NumPy (`< 1e-12` mismatch).
- Measure real CPU forward throughput (`tokens/s`) and peak array memory footprint (`MB`) at `L = 1024, 4096, 8192`.

### 4. Zero-Axiom Lean 4.37.1 Formalization (`import Init` Only, `leanchecker --fresh` PASS!)
- Formalize and verify in Lean 4.37.1 (`lake build --wfail` + `lake env "$HOME/.local/bin/leanchecker" --fresh -v <Module>`):
  1. **Router-Margin OOD Soundness Theorem:** If every per-step discrete operator router has score margin $> 2\varepsilon$ over all competing actions under quantized weight perturbation $\le \varepsilon$, then the quantized braided model produces **bit-identical outputs** to the exact deterministic graph machine for ALL sequence lengths $L \in \mathbb{N}$!
  2. **Associative Parallel-Prefix Composition Soundness** for $S_5$ / $\mathbb{F}_2$ / pointer semigroups (`O(log L)` depth equivalence to sequential execution).
  3. **Exact Finite Counterexample Theorem** showing that without router-margin separation (`margin <= 2*eps`), a single-step quantization perturbation causes catastrophic output divergence at arbitrary depth.

## Packaging & Verification Checklist
- Self-contained `deliverable/` with `README.md`, `SPECIFICATION.md`, `src/` (C++17 + Python), `lean/` (Lean 4.37.1), `tests/` (training + OOD + quantization + tamper rejections), `results/` (JSON/CSV), `reproduce.sh`, and `SHA256SUMS` (`sha256sum -c SHA256SUMS` 100% OK, zero junk/pycache/stray `.o`).
- Verify `verify_apros_gate.py --dupes --strict` (`0` failures, `0` warnings) on ALL markdown files inside `deliverable/`.
- Write a crisp `<= 35 line` receipt to:
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local46_ultra_meridian_e2e_bridge/ASTRA_LOCAL46_ULTRA_RECEIPT.md`
  with exact OOD accuracy tables (`L=16..2048`), quantization-braid results, C++17 throughput & ASan/UBSan status, Lean theorem count + `--fresh` status, `SHA256SUMS` count + manifest digest, and strict `apros` gate result.
