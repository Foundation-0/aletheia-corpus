# `aletheia_numeric_nexus` — Extra-Numeric Pattern Convergence, Universal Scaling Laws & Recursive Unlock Horizon (`SOP-16` / `SOP-19` / `SOP-22`)

Self-contained CPU-only (`0` GPU) Aletheia study unifying exact Pure-`Init` Lean `4.36.0` proofs (`116` public theorems, `0` `Classical.choice`, `0` `sorryAx`, `packages = []`), a zero-shared-code exact-$\mathbb{Q}$ oracle (`oracle.py`), live cross-repo data mining (`nexus_miner.py`), and domain-valid R5 adversarial controls (`test_nexus.py`).

## Contents
- `lean/NumericNexus.lean` & `lean/VerifyAxioms.lean` — Pure-`Init` Lean `4.36.0` formalization of:
  - **H1 (`Convergence C6`):** Universal `(p, q)` variational minimax (`a d^p + b d^{-q}`), multi-channel discrete Hölder optimality via moment log-convexity, Stage-B gauge-invariance conservation `2*alpha_Sigma - beta_w = 1`, Bayt al-Hikma `HM * AM = GM^2`, and square-class / fourth-power-class obstructions.
  - **H2 (Real 31B BBP vs Collapse):** Exact signal-fraction false-stop paradox, Stage-B ratio scale invariance, coherent emergence certificate separation, cross-shard opposite-sign Schatten-2 obstruction, and Riccati geometric decay with golden-conjugate bracket.
  - **H3 (`Convergence C4`):** Universal order-$k$ Thue-Morse cancellation for all degrees $d < k$, popcount bit-parity equivalence, sharp leading residual `(-1)^k * k! * 2^(k*(k-1)/2)`, even-order palindromic symmetry, and BF16 carry non-associativity obstruction.
- `oracle.py` — Zero-float, zero-`ast.Div`, zero-bare-assert exact-$\mathbb{Q}$ oracle covering H1–H4 (including exact-$\mathbb{Q}$ continued fractions, exact-$\mathbb{Q}$ LLL reduction, and explicit `FALSIFIED_NUMEROLOGY` anti-numerology controls).
- `nexus_miner.py` — Live-data cross-repo convergence miner reading real on-disk `wc-opti` R05 (`63` projections / `189` cells), `wc-spec` R05 `Gemma-4-31B` (`data/wc_spec_r05_telemetry.json`, `L15..L55` 9-checkpoint BBP + Riccati + CISPO), `transverse-interp` grokking trajectories, `EXP-SINKHORN-JVP-EXACT`, `EXP-SILVER-POLYTOPE-RESCUE`, and `EXP-HY4-SIHLQ-STEALTH-BBP`.
- `test_nexus.py` — Domain-valid R5 negative controls & boundary tests (`100.0%` `aletheia mutate` kill rate on `oracle.py`).
- `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`, `SHA256SUMS` — Deterministic Stage-1 receipts and SHA-256 manifest.

## Reproducibility Commands
```bash
CUDA_VISIBLE_DEVICES="" python3 -I -B oracle.py > /dev/null
CUDA_VISIBLE_DEVICES="" python3 -I -B nexus_miner.py --test
CUDA_VISIBLE_DEVICES="" python3 -I -B nexus_miner.py --check
CUDA_VISIBLE_DEVICES="" python3 -I -B test_nexus.py
cd lean && lake build -R && lake env leanchecker --fresh VerifyAxioms
```
