# Brief: `continuum-silisphere-poc` (`EXP-CONTSPH-V1` — Extranumeric Continuum-SiliSphere Ground-Up POC)

## Mission (PI Insight `SOP-12` — 2026-12-06)
The PI asked to investigate training a **continuum model** to detect **extranumeric patterns** (per the Aletheia framework Stage A -> Stage B and `Foundation-0/continuum`), noting that standard discrete-token architectures (even frontier bases like `Qwen4`) have structures rigidly bound to discrete/tokenized mathematical representations — and hypothesized that a **ground-up POC architecture like `SiliSphere`** is much better suited for this regime.

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` and execute the full **SOP-1 / SOP-12 / SOP-19 / Law 1–5** pipeline with **$0.00 cloud spend** (strictly local CPU/Lean/PyTorch POC; respect `K-06` `host_resource_guard.py --exec --min-mem-gib 12` before ANY multi-GB model load; **ZERO legacy `Qwen2.5` or `SmolLM2`**!).

## Phase 1: Live Portal Excavation & Turn-0 Interposition (`SOP-1`, `SOP-9`, `SOP-16`, `SOP-19`)
1. Inspect `Foundation-0/continuum` (check `gh repo view Foundation-0/continuum`, branches, open PRs, and files via clean read-only commands; also check if cloned locally) PLUS existing local tracks:
   - `$HOME/Projects/expedition/track-s147-continuum-universal-invariants`
   - `$HOME/Projects/expedition/track-s250-continuum-core-option2`
   - `$HOME/Projects/expedition/track-s189-silisphere-v5`
   - `$HOME/Projects/expedition/track-s235-silisphere-v2`
   - `$HOME/Projects/expedition/track-s114-silisphere-fused-kernel-transformer`
   - `$HOME/Projects/expedition/track-s164-fourier-mux-holosphere-v5`
   Keep reads bounded (`rg -n` + `<=120L` slices, worker context `<350K`).
2. Extract the EXACT formal primitives already built in `Foundation-0/continuum` and `SiliSphere` (do NOT reinvent or hallucinate them; cite exact files/theorems/operators!).
3. Run Turn-0 Domain-Stripped Interposition (`SOP-19`):
   `python3 -I -B $HOME/Projects/expedition/tools/portal_ingest_interpose.py --title "PI-Insight Continuum-SiliSphere Extranumeric POC" --text "<domain-stripped primitives>" --json`
   Map exact-operator transfers and obstructions across all 7 pillars — explicitly including braiding with `EXP-SGQ4-V1` (Qwen4 prover), `EXP-MATH2STAT-WSP-V1` (Math-to-Stat WSP), and `EXP-PLATONIC-WSP-INTERP-V1` (Plato's Key gauge equivalence).
4. Record the PI insight & preregistration (`SOP-12`, `SOP-7`):
   - Append `EXP-CONTSPH-V1` to `$HOME/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md`.
   - Update `$HOME/Projects/expedition/cartography/frontier_portals.md` with the excavated `Foundation-0/continuum` + `SiliSphere` bridge.
   - Append a timestamped Preregistration entry + SHA-256 of `PREREGISTRATION.md` to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.

## Phase 2: Exact Pure-`Init` Lean `4.36.0` Theory (Ready for `Foundation-0/ground0`)
In `$HOME/Projects/expedition/studies/continuum-silisphere-v1/lean/`:
- Build a standalone Pure-`Init` Lean `4.36.0` library (`ContinuumExtranumeric.lean`, `lakefile.toml` whitelisted, `0` Mathlib, `0` Meta raw outputs, `0` `sorry`, `0` `axiom`, `0` `funext`/`propext`/`Classical.choice` — literal `[]` axiom set on EVERY theorem!).
- Formalize (`>=100` literal `[]` theorems, aligned cleanly with `Foundation-0/continuum` + `SiliSphere` primitives):
  1. **Gauge-Group Action & Extranumeric Invariant Quotient ($\mathcal{G}_{\mathrm{gauge}}$):** Exact algebraic specification of coordinate/radix/scale/permutation gauge actions on relational structures; prove **Quotient Universality** (a predictor is $\mathcal{G}$-invariant iff it factors uniquely through the invariant quotient).
  2. **Discrete-Tokenization / Fixed-Grid Aliasing Obstruction:** Constructive theorem proving that any fixed discrete radix/grid encoder that fails to commute with $\mathcal{G}$ (e.g., base-10 digit slicing under radix change or fixed-threshold quantization under positive scale/monotone gauge) strictly suffers non-zero orbit-drift OR collapses distinct extranumeric invariants — with explicit concrete counterexample witnesses!
  3. **Spherical / Relational Gauge-Equivariant Operator Preservation (`SiliSphere` Core):** Exact-$\mathbb{Q}$ / integer-scaled algebraic formulation of unit-sphere / norm-preserving orthogonal (`Had` / Cayley-type rational orthogonal) + pairwise-relational / cross-ratio / order-invariant lifts, proving **exact zero orbit-drift** under admissible gauge transformations and **non-collapse separation** on distinct relational classes!
  4. **Exact Compatibility with `PC-WSC` & `PlatonicGaugeBridge`:** Prove compositionality of gauge-invariant continuum layers with benign-nullspace projection / orthogonal alignment (`L`-layer preservation).
- Verify with `lake build` (`0` warnings) AND `$HOME/.local/bin/leanchecker --fresh` (`RC=0`) AND live `#print axioms` check (`[]` literal on every theorem!).

## Phase 3: Ground-Up `Continuum-SiliSphere` POC (`studies/continuum-silisphere-v1/`)
Design & run a **preregistered, strictly falsifiable, zero-numerology** ground-up POC in PyTorch (CPU, fast deterministic seeds, `~64K–300K` params so total training/eval completes in `<120s` on CPU with `<1 GiB` RAM, zero GPU conflict):
1. **Extranumeric Pattern Benchmark (4 Exact-Oracle Tasks, Strict Held-Out Gauge Shifts):**
   - **Task E1 (Radix- & Symbol-Free Algebraic Law Recovery):** Classify exact finite algebraic structure (e.g., commutative-associative vs non-commutative vs non-associative / cyclic vs Klein-4 / exact invariant table) from streams rendered in **train radices `{2, 10}`** and tested on **strictly unseen radices `{3, 7, 13}` + unseen symbol bijections**!
   - **Task E2 (Unit-/Scale-/Rotation-Free Dimensional & Cross-Ratio Law):** Recover exact dimensionless invariant class ($\Pi$-group / projective cross-ratio / quadratic conservation law) trained on scale `[0.5, 2.0]` + canonical frame, tested on **strictly unseen scales `[1e-3, 1e3]` + unseen $O(d)$ rotations + nonlinear strictly-monotone gauge warps**!
   - **Task E3 (Purely Extranumeric Topological / Order-Type / Signed-Cycle Invariant):** Detect exact coordinate-free relational invariants (signed-cycle frustration parity / tree-vs-cycle Betti invariant / pure ordinal monotonicity-convexity class) under arbitrary monotone coordinate distortion & vertex relabeling!
   - **Task E4 (R5 Matched Null & Collapse Controls):** Gauge-destroying random relabelings (MUST drop near chance `~1/K`) + constant-representation collapse detector (representation isotropy / effective rank check)!
2. **Matched-Parameter / Matched-Compute Architecture Comparison (`3` deterministic seeds):**
   - **`B0` (Discrete-Token Transformer):** Standard discrete digit/symbol-tokenized Transformer (same param budget & train budget as `T1/T2`).
   - **`B1` (Euclidean Continuous Transformer/MLP):** Continuous float input (no digit tokenizer), standard Euclidean unconstrained linear/MLP + Softmax attention.
   - **`T1` (`SiliSphere-Core`):** Ground-up unit-hypersphere $\mathbb{S}^{d-1}$ model using continuous-flow / Cayley-orthogonal + `Had` isotropic mixing + norm-preserving spherical residual updates (no BPE tokenizer, zero axis-aligned outlier blowup!).
   - **`T2` (`Continuum-SiliSphere`):** `SiliSphere-Core` + `Foundation-0/continuum`-derived **coordinate-/unit-/radix-free relational/order/ratio/spectral lift** + **gauge-orbit invariance & anti-collapse isotropy regularizer**!
   - **Optional `B2` (2026 Frontier Discrete LLM Contrast — ONLY if safe under `K-06`):** If RAM permits via `host_resource_guard.py --exec --min-mem-gib 12`, run a small held-out zero-shot probe on cached **`google/gemma-4-E2B-it`** (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`) on the exact same held-out radix/scale/gauge test split to empirically contrast a rigid discrete frontier LLM vs our tiny ground-up `Continuum-SiliSphere` POC. (If host lock/RAM makes `B2` too slow, mark `B2` explicitly as `DEFERRED_STAGE2` in prereg/report rather than blocking or risking OOM — NEVER substitute legacy `Qwen2.5`/`SmolLM2`!)
3. **Hardened Verification Gates (`profiles/engineer.md`):**
   - Preregistered quantitative kill gates BEFORE running (e.g., `T2` must beat `B0` and `B1` by `>= +0.15` OOD accuracy AND `>= 50%` lower gauge-orbit drift on held-out unseen gauges, while staying near chance on `E4` matched nulls and passing isotropy/non-collapse!).
   - Report honestly if any hypothesis fails or is partial (`Law 4`: `CONFIRMED` / `PARTIAL` / `FALSIFIED`, zero p-hacking, zero post-hoc target switching!).
   - Include a pure-$\mathbb{Q}$ exact-arithmetic verifier for the discrete-aliasing obstruction + invariant oracle checks (`3x -I` bit-exact deterministic JSON + `payload_sha256` + `canonical_json_bytes`), `unittest` suite with `>=10` `R5` adversarial/negative controls passing `3x` under `-I -B`, `-I -O -B`, `-I -B -W error`, `SHA256SUMS`, `audit-check <path> --safety-scan` PASS, `0` home-path leaks, `0` `.pyc`/binaries/weights in git-tracked files.

## Deliverable & Mandatory Final Turn (`SOP-17`)
- Write concise receipt to `$HOME/Projects/expedition/scratch/CONTINUUM_SILISPHERE_V1_RECEIPT.md`.
- Write complete `studies/continuum-silisphere-v1/` (Lean `4.36.0`, Python POC, exact-$\mathbb{Q}$ oracle, tests, `PREREGISTRATION.md`, `STAGE1_REPORT.md`, `STAGE1_VERDICT.json`, `SHA256SUMS`).
- End your FINAL turn with BOTH:
  1. `post_message` (`<=8` lines, `<=1,500 B`, tagged `[done]`) containing: receipt path + SHA-256, Lean theorem count & `leanchecker` RC, `B0/B1/T1/T2` (and `B2` if run) OOD extranumeric numbers + orbit drift, honest verdict, and `audit-check` status.
  2. `swarm_wait(since=<latest_seq>)` in the same final turn (NEVER end with empty `tool_calls=[]`).
