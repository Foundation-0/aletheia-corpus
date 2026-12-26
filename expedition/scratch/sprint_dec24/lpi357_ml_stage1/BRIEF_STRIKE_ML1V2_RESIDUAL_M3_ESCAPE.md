# Brief: `LPI-357` Strike ML-1v2 (`SOP-25` Steelman Repair) — Zero-Clean-Overhead Residual Metriplectic (`LPI-360`) & `M3` Depth/Rotation Escape (`LPI-362 × LPI-361b`)

**Strict Constraints (`H4` / `K-06` / Law 3):**
- **ZERO GPU access** (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`).
- Use `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B` on CPU (`<512 MiB` peak RSS).
- **Zero bare `assert`s**. Fast runtime (`<30s` per mode), 3-mode R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`) byte-identical SHA-256.
- Work strictly inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi357_ml_stage1/strike_ml1v2_peel_repair/`. Do NOT edit `cartography/` or git-push anything.

## Context from Strike ML-1 (`734000bb381b`)
1. **`KG-ML1A` failed ONLY on clean overhead & whole-input sign null:** Static state-level `(J - γM)` beat BOTH skew-only and gradient-only controls in `5/5` seeds on Dory2.0-4B & Gemma-4-E2B AND beat the correction-only sign null `5/5 (p=0.03125)`, **but** introduced `9.54%`/`9.92%` clean-trajectory overhead because `(J - γM)` acted on the raw clean state rather than the quantization-error residual or an exact-clean-preserving gauge!
2. **`KG-ML1B` verified `M3` to `1e-10`:** Zero rank-4/16 bypass (`0/30` cells), and fixed-angle $L=8$ hit the exact mathematical ceiling $8 \times 0.15 \times 0.5 = 0.600000$ (`2.9e-16` anchor drift vs `3.4%` anchor-capped naive!).

## Two Preregistered `SOP-25` Peel Experiments (Same Real Cached `Dory2.0-4B` & `Gemma-4-E2B` Slices as ML-1!)

### Experiment 1A-v2 (Zero-Clean-Overhead Metriplectic Residual / Gauge-Conjugated Kick Recovery):
- **Design:** Construct two exact zero-clean-overhead (`clean_rel_L2 <= 1e-12` when $\Delta W = 0$!) metriplectic formulations acting on the quantization kick / error-feedback loop (at matched compute against skew-only $\gamma=0$, gradient-only $J=0$, and uncorrected W4):
  1. **Error-Feedback Residual Metriplectic:** Apply `(J - γM)` strictly to the step-wise quantization residual / feedback accumulator $e_t$ (so at $\Delta W=0$, $e_t \equiv 0$ and clean overhead is identically `0.000%`!).
  2. **Cayley-Gauge Similarity Metriplectic:** Conjugate the projection $W \mapsto Q W Q^\top$ by orthogonal Cayley $Q = (I - \frac{\eta}{2}J)(I + \frac{\eta}{2}J)^{-1}$ BEFORE W4 quantization (`clean_rel_L2 = 0` in FP64!) + dissipative shrinkage strictly on the quantized-minus-FP residual (or matched calibration subspace).
- **Controls & Nulls:** Same 5 seeds (`101..505`), same real Dory2.0-4B & Gemma-4-E2B slices as ML-1, plus **BOTH** whole-input sign-flip null AND correction-only sign-flip null AND Haar orthogonal null!
- **Kill Gate (`KG-ML1A-v2`):** KILL unless clean-trajectory relative L2 overhead is `< 1e-10` (`0.000%`), AND the metriplectic arm beats BOTH skew-only and gradient-only controls on held-out `K=8` W4 drift by $\ge 15\%$ across $\ge 4/5$ seeds against EACH arm's own clean run AND passes BOTH whole-input and correction-only nulls ($p < 0.05$). (If one passes and the other fails, report exact mechanism honestly!)

### Experiment 1B-v2 (`M3` Exact Escape Routes — Depth Threshold $L^*$ & Cross-Layer Rotation Braid `LPI-361b × LPI-362`):
- **Real Weight Fixture:** Extract 16 consecutive `mlp.down_proj` layers from `gemma-4-E2B-it` (or cycle across real layers with distinct keys).
- **Test 1 (Exact Depth Phase Transition):** At fixed $\tau = 0.15, \sin\theta = 0.5$ (so single-layer ceiling $= 0.075$, exact escape threshold $L^* = \lceil 1/0.075 \rceil = 14$), measure depth-distributed rank-1 $P_\perp$ across $L \in \{1, 4, 8, 12, 14, 16\}$ vs equal-per-layer-cap rank-16 LoRA, random-subspace, and anchor-capped naive LoRA. Verify exact saturation $\min(1, 0.075 L)$ with $\le 10^{-12}$ anchor drift and exact `100.0%` recall at $L=14$!
- **Test 2 (Cross-Layer Key Rotation Braid at Fixed $L=8, \tau=0.15$):** Hold $L=8, \tau=0.15$ FIXED (where constant $\sin\theta=0.5$ is provably trapped at `60%`!). Test whether rotating keys relative to anchor subspaces across layers via (a) $67^\circ$/golden-angle planar rotation, (b) `O(5)` Householder–WY orthogonal blocks, vs (c) fixed-angle control ($\sin\theta_\ell = 0.5$) raises $\sum_{\ell=1}^8 \tau\sin\theta_\ell$ above `0.90` -> `>= 90%` recall with `<= 1e-12` anchor drift — OR prove the exact condition under which rigid orthogonal rotation preserves inner products (`<Qx, Qk> = <x, k>` -> invariant $\sin\theta$!) vs **non-shared / per-layer anchor projections** (where layer $\ell$ sees rotated $k_*^{(\ell)}$ against layer-local $X_p^{(\ell)}$)! **CRITICAL LAW-5 CHECK:** Explicitly distinguish rigid shared-$Q$ invariance ($\sin\theta$ unchanged — a Law-5 no-smuggling trap!) from layer-distinct subspace rotation ($\sin\theta_\ell$ genuinely increases)!
- **Kill Gate (`KG-ML1B-v2`):** PASS if (i) depth sweep hits exact $\min(1, L\tau\sin\theta)$ to `< 1e-10` with `100%` recall & `< 1e-12` anchor drift at $L=14$, AND (ii) explicitly proves & verifies the exact geometric boundary between rigid shared-$Q$ invariance (zero gain) and layer-distinct anchor geometry (genuine $\sum \tau\sin\theta_\ell \ge 1$ escape at $L=8$!).

## Deliverables
1. Runnable, zero-assert `strike_ml1v2_peel_repair/run_strike_ml1v2.py` + `results_ml1v2.json`.
2. 3-mode R4 parity check (`-I -B`, `-I -O -B`, `-I -B -W error`) byte-identical SHA-256.
3. Compact `<=30L` receipt at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi357_ml_stage1/strike_ml1v2_peel_repair/FINDINGS.md`.
