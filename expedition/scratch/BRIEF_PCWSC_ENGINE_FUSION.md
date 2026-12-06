# Worker Brief: `pcwsc-engine-fusion` (Proof-Carrying Weight-Space Compiler v1 — Tier 0 Lean Certs + Tier 1 Factorial Lab + Tier 2a Real-Weight SmolLM2-360M)

**Mission:** Execute **`EXP-PC-WSC-V1`** end-to-end across **Tier 0 (Exact-$\mathbb{Q}$ + Pure-`Init` Lean `4.36.0` Compiler Certificate)**, **Tier 1 (Controlled 12-Seed 9-Arm Factorial & Destructive-Interference Lab + C11 Kernel)**, and **Tier 2a (Real Live Transformer Weights: `HuggingFaceTB/SmolLM2-360M`, local offline)** inside `$HOME/Projects/expedition/studies/pc-wsc-v1/`.

**IMPORTANT — Devin Weekly `fusion` Window:** We have a pre-reset window on `devin` CLI (`fusion` = `GPT-6.2 Astra` + `SWE-2.1`) before `~2026-12-06 02:03 CST`! Use `devin` (`fusion` for Lean `4.36.0` proof synthesis + compiler architecture; `swe-2-1-xhigh` / `swe-2-flash-medium` for fast test/refactor work) via `$HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py` if helpful, OR write/verify directly with Lean `$HOME/.local/bin/leanchecker --fresh`! **STRICT H4: ZERO Claude on RL/quant/inference/weight-space!**

**Read Profiles & Reference Anchors First (Bounded `<=120L` slices!):**
- `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md`
- `$HOME/.gemini/config/plugins/aletheia-research/profiles/verifier.md`
- Reference our ALREADY blinded-PASS / verified building blocks (read targeted sections ONLY, `<=120L`!):
  - `$HOME/Projects/expedition/studies/uzu-feistel-had163-braid/` (`D1_no_diag` zero-extra-bit `Had.16.3 + ActGram-EF + Feistel`, C11 kernel, `BF16BitPack.lean`)
  - `$HOME/Projects/expedition/studies/astra-braid-wave3/` (`b1_chantless_feistel/` $\rho^*$ crossover, `b2_orthnull_gate_white/` `P_null(M_g ⊙ ΔW) · W_white`)
  - `$HOME/Projects/expedition/studies/astra-ws-sprint/` (`W1` `WSCompilerCert.lean`, `W2` `OrthNull-SVD`)
  - `$HOME/Projects/expedition/studies/pc-wsc-v1/prereg_pcwsc_v1.json` (once `pcwsc-prereg-reg` writes it — do NOT wait idly if not yet on disk; implement the exact pre-registered 9 arms `A0..A8`, hypotheses `H1..H4`, kill gates `KG-1..KG-6` below and cross-check SHA-256 at the end!).

## Hard Safety, Memory (`K-06`), & Verification Gates
- **NEVER run unbounded `grep -R`** over `$HOME/Projects`, `expedition`, or `/tmp`. Use `rg` inside `studies/pc-wsc-v1/` only.
- **K-06 Host Memory Guard:** Check `MemAvailable` before any PyTorch/real-weight run!
  - Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` with `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1` for Tier 2a (`SmolLM2-360M` is `~720 MiB` — stream layers or run CPU FP32 `<2.5 GiB` RSS!).
  - Wrap the Tier-2a PyTorch run with `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 4 --timeout-seconds 300 -- ...` (do NOT load >2 GiB models unless `MemAvailable >= 12 GiB`!).
- **Strict Code Hygiene & Oracle Rules:**
  - Exact-$\mathbb{Q}$ oracle: `int`, `fractions.Fraction`, `math.{gcd,isqrt,lcm,comb,factorial}` ONLY — zero `float` in exact oracle!
  - `0` bare `assert`s in production/verification code (`require_ok` / explicit raises).
  - `3x -I` bit-exact determinism (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`), `0 B` stderr.
  - Strict JSON (`object_pairs_hook`, `allow_nan=False`, finite floats, no `-0.0`, `canonical_json_bytes`, `payload_sha256`, `--check` mode re-deriving verdict independently).
  - C11 kernel (if extended from `D1_no_diag`): compile with `-std=c11 -O2 -Wall -Wextra -Werror -pedantic-errors` AND ASan+UBSan `-fsanitize=address,undefined -fno-sanitize-recover=all` (`stderr == ""`, delete ELF binaries before finish — `ELF=0`, `PYCACHE=0`, `DOT_LAKE=0`, `WEIGHTS=0` in repo!).
  - Zero `/home/<user>` literals anywhere in code or artifacts!

## Deliverables in `$HOME/Projects/expedition/studies/pc-wsc-v1/`

### 1. Tier 0: Pure-`Init` Lean `4.36.0` Compositional Compiler Certificate (`lean/PCWSCCompositionCert.lean`)
Build a **100% Pure-`Init` Lean `4.36.0`** library (`0` Mathlib, `0` `sorry`/`admit`/`axiom`, literal `[]` on `#print axioms` for EVERY public theorem, verified by `$HOME/.local/bin/leanchecker --fresh` with `RC=0`!):
- **Module 1 (Nullspace Edit & Sparse Gate Exactness):** Exact integer/rational theorems proving `(W_base + P_null (M_g ⊙ ΔW)) · X_benign = W_base · X_benign` (zero benign-subspace drift) and exact commutation / non-interference conditions between sparse gate mask `M_g` and orthogonal projector `P_null`.
- **Module 2 (Destructive Interference & Cancellation Laws `DI-1`/`DI-2`):** Exact rational/integer bounds proving:
  - How spectral whitening amplification factor `κ_white` scales worst-case unweighted quantization error (`DI-1` obstruction),
  - Exact Walsh-Hadamard (`Had.16.3`) energy-preserving (`H^T H = 16 I`) peak-to-average bound (`max|Hx|^2 <= 16 ||x||^2` & tight isotropic averaging),
  - Exact `G_benign`-weighted error decomposition separating benign-subspace leakage `||ε_Q X_benign||_F^2` from orthogonal-subspace residual (`DI-2`),
  - Exact prune-vs-Feistel crossover `rho* = (a_lo - a_hi)/(1 - a_lo)` & zero-extra-bit `effective_bpw == B` budget invariant + BF16 bit-pack exactness (`<= 128`).
- **Module 3 (End-to-End Proof-Carrying Certificate Emitter & Checker):**
  - A concrete Lean theorem schema `pcwsc_layer_cert_valid` + Python certificate emitter (`pcwsc_cert_emitter.py`) that takes **real compiled layer rational/fixed-point telemetry** (from Tier 1 AND Tier 2a `SmolLM2-360M`!) and emits an actual standalone `.lean` certificate file (`artifacts/smollm2_360m_layer_cert.lean`) that compiles cleanly under `lean` + `$HOME/.local/bin/leanchecker --fresh` (`RC=0`)!
  - Target: `>= 120` substantive, non-vacuous, literal-`[]` Pure-`Init` theorems + live verification of the emitted real-model certificate!

### 2. Tier 1: Controlled 12-Seed 9-Arm Factorial & Destructive-Interference Lab (`pcwsc_lab.py`)
Implement all **9 pre-registered arms (`A0..A8`)** across **`12` held-out seeds** (disjoint calibration $X_{\text{cal}}$ vs test $X_{\text{test}}$, matched `effective_bpw` counting EVERY metadata bit!):
- `A0` Base FP32 | `A1` Naive Unanchored Edit | `A2` `P_null(M_g ⊙ ΔW)` | `A3` `A2 + W_white` | `A4` Naive Sequential (`A3` + unweighted RTN/Feistel -> tests `DI-1` & `DI-2`) | `A5` Matched-Null Random Rotation | `A6` Matched-Null Random Mask | `A7` `PC-WSC` w/o `G_benign`-weighted `ActGram-EF` | `A8` Full `PC-WSC v1` Braid.
- Compute **exact permutation / Wilcoxon tests** (`A8` vs `A4`, `A5`, `A6`, `A7`), measure `DI-1` (whitening + RTN vs whitening + Had.16.3+EF), measure `DI-2` (post-quant benign leakage reduction ratio), verify **`100%` of compiled matrices obey the Lean certificate upper bound $B_{\text{cert}}$** AND report median slack $B_{\text{cert}} / E_{\text{emp}}$!
- Report HONESTLY if ANY sub-hypothesis (`H1..H4`) is `FALSIFIED` or `PARTIAL/FRAGILE` (e.g., if `W_white` causes uncancelled `DI-1` destructive interference!). Never massage kill gates!

### 3. Tier 2a: Real Transformer Weights (`HuggingFaceTB/SmolLM2-360M`, Local Offline) (`pcwsc_real_model.py`)
Load `HuggingFaceTB/SmolLM2-360M` strictly offline (`HF_HUB_OFFLINE=1`, `local_files_only=True`, CPU `<2.5 GiB` RSS via `host_resource_guard.py`):
- Build **strictly disjoint** real English calibration prompts (`cal`) vs held-out evaluation prompts (`eval`) — zero overlap!
- Extract real hidden-state benign activation Gram matrices $G_{\text{benign}}$ on `cal` across real MLP/attention projections (`>= 8` real layers across early/mid/late depth).
- Construct a real controlled target-task / refusal-steering delta $\Delta W$ (from real gradient / contrast activations on a disjoint target prompt set — NO fake synthetic noise!).
- Run the **exact same `A0..A8` arms** at real `2-bit` and `3-bit` budgets (`effective_bpw` audited to the bit!):
  - Measure real **held-out benign perplexity (PPL) & KL-divergence vs `A0`**, real **target steering gain**, real **representation `PR` & `Margin@10`**, real **post-quantization benign output drift**, and **real certificate tightness $B_{\text{cert}} / E_{\text{emp}}$**.
  - Emit a real serialized certificate file (`artifacts/smollm2_360m_cert.lean` + `artifacts/smollm2_360m_manifest.json`) and verify `artifacts/smollm2_360m_cert.lean` live via `$HOME/.local/bin/leanchecker --fresh` (`RC=0`, literal `[]` axioms)!

### 4. Verification Suite, R5 Controls, `--check`, & Clean Artifacts
- `test_pcwsc.py`: full unit + R1–R5 adversarial suite (including `>= 12` domain-valid R5 planted-fault mutants proving every kill gate `KG-1..KG-6` fires on violations!).
- Emit `STAGE1_VERDICT.json` (with `payload_sha256`, `prereg_sha256`, `--check` independent re-derivation) and `STAGE1_REPORT.md` (strictly synced with verdict, zero overclaims!).
- Run `3x -I` determinism (`-I -B`, `-I -O -B`, `-I -B -W error`), `$HOME/.local/bin/aletheia audit-check "$HOME/Projects/expedition/studies/pc-wsc-v1" --safety-scan --include-host-hygiene`, clean `.lake`/`__pycache__`/ELF binaries, and write concise receipt to `$HOME/Projects/expedition/scratch/PCWSC_V1_ENGINE_RECEIPT.md`.

### Final Turn Rule (`SOP-17`)
Post ONE concise `post_message` (`<= 8` lines, `<= 1,500 B`) with `[done]`, Lean theorem count + `leanchecker --fresh` status (library + real `SmolLM2-360M` emitted cert), Tier-1 & Tier-2a exact numbers (`H1..H4` verdicts & any `DI-1`/`DI-2` findings!), `audit-check` status, SHA-256, and receipt path, then call `swarm_wait(since=...)` in the SAME final turn.
