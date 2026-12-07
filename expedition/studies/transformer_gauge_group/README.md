# `EXP-TRANSFORMER-GAUGE-GROUP`: Component-Wise Maximal Zero-Op Gauge Group $\mathcal{G}_{\mathrm{free}}$ of Modern Transformer Blocks

Self-contained Pure-`Init` Lean `4.36.0` formalization, zero-shared-code exact-$\mathbb{Q}$ oracle, and calibrated CPU `synthetic_proxy` quantization study classifying the component-wise maximal zero-runtime-op intra-block gauge group $\mathcal{G}_{\mathrm{free}}$ of modern GQA + RoPE (+ optional QK-Norm) + SwiGLU Transformer blocks for `Moissanite-Labs/SiliQuant` & `SiliStack`.

## Component-Wise Maximal Zero-Op Intra-Block Gauge Group $\mathcal{G}_{\mathrm{free}}$

- **Unobstructed (`no_qk_norm`, e.g., Llama-3 style):**
  $$\mathcal{G}_{\mathrm{free}} = \mathrm{Diag}^*(d) \times \prod_{h=1}^{H_{\mathrm{kv}}} GL(d_h) \times \prod_{h=1}^{H_{\mathrm{kv}}} (\mathbb{C}^*)^{d_h/2} \times \mathrm{Diag}^*(d) \times \mathrm{Diag}^*(d_{\mathrm{ff}})$$
  acting on (1) Pre-Attn RMSNorm + shared `(Q, K, V)`, (2) GQA-broadcast `V -> O` (strictly extending QuaRot/SpinQuant orthogonal $R_2 \in O(d_h)$ to full $GL(d_h) = U_{d_h} \cdot (D^*)^{-1}$), (3) RoPE-commuting `Q <-> K` planes $(\mathbb{C}^*)^{d_h/2}$, (4) Pre-MLP RMSNorm + shared `(gate, up)`, and (5) SwiGLU `up -> down`.
- **With Non-Uniform QK-Norm (`gamma_{2i} != gamma_{2i+1}`, e.g., Qwen3 / Gemma-4 style):**
  Non-orthogonal $(\mathbb{C}^*)^{d_h/2}$ breaks RMSNorm denominator invariance, non-uniform $\gamma$ breaks all nontrivial $SO(2)$ rotations, and $\varepsilon > 0$ breaks uniform per-head scalar rescaling — leaving only discrete plane sign flips $\{\pm I\}^{d_h/2}$ on `Q <-> K` (while GQA `V -> O` $GL(d_h)$, SwiGLU `up -> down` `Diag`, and pre-LN `Diag` remain exact zero-op).
- **With Pair-Uniform QK-Norm (`gamma_{2i} = gamma_{2i+1}`, architectural recommendation for `SiliStack`):**
  Plane-wise $SO(2)^{d_h/2}$ commutes cleanly with RMSNorm (for ALL $\varepsilon \ge 0$), $\mathrm{diag}(\gamma)$, and RoPE, recovering exact zero-op within-pair outlier balancing on `Q <-> K`.

## Files

- `PREREGISTRATION.md` — Locked Stage-1 preregistration (`SOP-12`), honest prior-art comparison (`Law 4`), R1 metric transparency amendment, and kill gates `KG-1..KG-5`.
- `lean/GaugeGroup.lean` — `143` exported Pure-`Init` Lean `4.36.0` theorems (`packages = []`, `<= {propext, Quot.sound}`, `0` `Classical.choice`/`sorry`/`grind`), including full `9/9`-field `BlockEq` group-action laws (`id`, `inv`, `comp`), coupled `full_block_softmax_congruence_corollary`, component-wise maximality/obstructions, and $D^*$ strict dominance (under orthogonal $U$-neutrality, $n \ge 2$).
- `lean/VerifyAxioms.lean` — Complete `#print axioms` audit covering `143/143` exported theorems.
- `oracle.py` — Zero-shared-code exact-$\mathbb{Q}$ oracle (`int`, `Fraction`, `math.{gcd, isqrt}` ONLY; `0` `float`, `0` `/`, `0` `numpy`; Sylvester $H_{16}$ and congruent proxy `v/(1+||v||^2)`).
- `bench_gauge.py` — Calibrated CPU FP64 `synthetic_proxy` benchmark (`5` seeds, `3` QK-Norm regimes, `NVFP4_g16` / `INT4_g64` / `BW16_int_g64`, `W4_only` & `W4_KV4`, `0` GPU, runtime-verified `extra_runtime_ops`, transparent within-regime + direct + DiD `KG-4b` reporting).
- `verify_gauge.py` — Fail-closed trust-path verifier, atomic artifact generator (`--generate`), and live isolated Lean `4.36.0` + strict `--static-lean` full-parity + strict-JSON + exact 13-file `SHA256SUMS` checker (`--check`).
- `test_gauge.py` — Unit and `20` dynamically counted domain-valid R5 falsification controls covering Lean, oracle, verifier, and `bench_gauge.py` CVP/`_safe_dstar`/pre-folding (`0` bare asserts, `0` disk-verdict coupling).
- `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`, `SHA256SUMS` — Deterministic verified outputs and integrity manifest.

## Reproduction (CPU + Lean `4.36.0` Only, `0` GPU)

```bash
# 1. Exact-Q oracle (zero external deps, pure stdlib Python)
python3 -I -B oracle.py

# 2. Unit + 20 domain-valid R5 falsification controls
$HOME/.venvs/aletheia-gpu/bin/python3 -I -B test_gauge.py

# 3. Full live verification (isolated Lean 4.36.0 lake build + leanchecker --fresh + oracle + CPU bench + SHA-256)
CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 $HOME/.venvs/aletheia-gpu/bin/python3 -I -B verify_gauge.py --check
```
