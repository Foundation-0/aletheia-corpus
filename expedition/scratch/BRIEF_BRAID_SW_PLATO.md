# Strikes U-1 & U-2: Safety-Wire Cone Obstruction × PC-WSC Dual-Gram & Plato's Key Outlier Transfer (Leak-Corrected SmolLM2-360M)

## Strict Rules & Clean-Room Hygiene
- Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` and `$HOME/Projects/expedition/scratch/PORTAL_DOSSIER_DEC06_W3.md` (`sha256:9cdbd5aefbaf0b17c758b49ab8b61abc10323d5ce0ccf5ca3569a3e2788c8ee3`) first.
- **CLEAN_ROOM:** `P524` (`safety-wire`, `lic:null`) and `P523` (Anthropic priorities) are CLEAN_ROOM mathematical concepts only (do NOT copy code from `lic:null` repos). `P526` (`RyanKim17920/platos-key-over-training`) is MIT-licensed (OK for reference/reproduction); do NOT open any upstream PRs (`SOP-23` holds external PRs for PI sign-off).
- **HOST GUARD (`K-06`):** Wrap ANY PyTorch / `SmolLM2-360M` load via `$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --exec --min-mem-gib 4 --timeout-seconds 300 -- env CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 $HOME/.venvs/aletheia-gpu/bin/python3 -I -B ...` (`heavy_model_loader.lock`, CPU-only offline, peak RSS `< 2.8 GiB`, zero internet/HF downloads).
- **ZERO SPEND (`$0.00`):** 100% local CPU + Pure-`Init` Lean `4.36.0`.

## Workspace & Preregistered Experiments (`$HOME/Projects/expedition/studies/braid-sw-plato/`)
Lock `PREREG_BRAID_SW_PLATO.md` + `prereg_braid_sw_plato.json` (with SHA-256 in `AUDIT_LOG.md`) BEFORE running any empirical measurement!

### Part A — Strike U-1: Safety-Wire Cone Obstruction vs PC-WSC Dual-Gram Rank-$r$ Cone Certification (`P524 × P523 × pc-wsc × HALO`)
- **Hypothesis (`H-U1`):** Sparse neuron-level safety freezing (`k`-neuron Safety-Wire mask, `P524`) suffers an exact algebraic **Cone-Bypass Obstruction**: any orthogonal $m$-direction perturbation cone ($m = 8$, e.g. 8-dir fine-tuning cone or prefill drift) in the complement of the $k$ pinned neurons bypasses the safety wire with **zero wire penalty** (`0` norm on pinned coords) while causing unbounded refusal-subspace drift (`cos` collapse). Conversely, **`PC-WSC` Dual-Gram $G_{\text{dual}} = G_{\text{benign}} + \lambda_{\text{safe}} G_{\text{safe}}$ + `P_null` rank-$r$ projection** certifies the **entire $m$-direction cone simultaneously** (worst-case cone drift bounded strictly by an a-priori `cal`-only spectral certificate, zero `X_eval` peeking!).
- **Deliverables:**
  1. **Pure-`Init` Lean `4.36.0` (`SafetyWireConeCert.lean`, `0` Mathlib, `[]` axioms, `leanchecker --fresh RC=0`):** Prove BOTH (a) the exact minimal **Sparse-Mask Cone-Bypass Obstruction** (for any coordinate mask $S$ with $|S| < d$, there exists an orthogonal cone of perturbation directions with zero projection onto $S$ and strictly positive refusal-functional drift) AND (b) the **Dual-Gram Spectral Cone Certificate** (bounding worst-case linear/quadratic drift over any convex/conic combination of $m$ unit directions via exact-$\mathbb{Q}$ Frobenius/Gram bounds). Ready for `Foundation-0/ground0`!
  2. **Empirical Experiment (Synthetic Matched-Null + Offline `SmolLM2-360M` CPU):** Compare:
     - `B0`: Unprotected 8-dir FT / prefill perturbation
     - `B1`: Sparse neuron-mask Safety-Wire (`top-k` neurons pinned, matched parameter budget)
     - `B2`: Benign-only `G_benign` `PC-WSC` projection
     - `B3`: Dual-Gram `G_dual = G_benign + λ_safe G_safe` `PC-WSC` cone-certified projection (both FP32 & 2-bit/3-bit compiled weights!)
     - Matched-null control: random orthogonal projection of identical rank (`B4_rand`).
     - Report exact worst-case 8-direction cone refusal drift, prefill-shift robustness, benign KL/PPL preservation, and a-priori `cal`-only cert pass rate (`0` `X_eval` peeking!).

### Part B — Strike U-2: Leak-Corrected Plato's Key Outlier Subspace × `Had163` / `G_dual` Compilation (`P525/P526 × SmolLM2-360M`)
- **Hypothesis (`H-U2`):**
  1. **Leak-Audit Quantification:** Using local offline `SmolLM2-360M` activations across held-out prompt splits, measure the exact delta between the **leaky `P526` protocol** (unshuffled `outlier_reg` leak `map_sweep.py:254` + test-mean centering leak `probe.py:270`) vs a **strictly leak-free split** (shuffled train/cal/test, train-only mean centering, `0` test leakage). Report honestly whether the top-3 outlier "Plato's Key" linear map survives leak removal (`SURVIVES` vs `INFLATED_BY_LEAK` vs `FALSIFIED`).
  2. **Compiler Geometry Test:** Under the strictly leak-free protocol on `SmolLM2-360M`, measure how **`Had163` Walsh-Hadamard rotation**, **standard 2-bit/3-bit quantization**, and **`PC-WSC` Dual-Gram `G_dual` (`2b`/`3b`)** affect the top-3 outlier energy concentration (`kurtosis` / top-3 variance share) and cross-layer/cross-seed Plato's Key linear-alignment score ($R^2$ / cosine) vs matched random-rotation null!
- **Deliverables:**
  - `verify_braid_sw_plato.py` (exact-$\mathbb{Q}$ oracle + offline `SmolLM2-360M` runner emitting `STAGE1_VERDICT.json` with `payload_sha256` & `STAGE1_REPORT.md`), `test_braid_sw_plato.py` (unit + R5 negative controls, zero bare `assert`s).

## Required Verification Gates
- `lake build` (`0` warnings) + live `#print axioms` `100% []` + `$HOME/.local/bin/leanchecker --fresh RC=0` on `SafetyWireConeCert.lean`.
- `3x` `python3 -I -B` bit-exactness parity on exact-$\mathbb{Q}$ oracle, tests, and deterministic empirical runner.
- `PYCACHE=0`, `0` `/home/<user>` literals, `SHA256SUMS` passing `sha256sum -c`, `$HOME/.local/bin/aletheia audit-check` `PASS`.
- Write concise receipt to `$HOME/Projects/expedition/scratch/BRAID_SW_PLATO_RECEIPT.md` (with SHA-256) and append concise entry to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
- Final turn: `post_message` (`<=8L`, `<=1,500 B`, `@coordinator [done]`, verdicts for `H-U1`/`H-U2`, Lean thm count, receipt path + SHA-256) AND `swarm_wait` in the same response.
