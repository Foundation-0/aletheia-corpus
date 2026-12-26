# Brief: `LPI-357` Strike ML-1 — Metriplectic Kick Recovery (`LPI-360`) x `M3` Depth-Distributed $P_\perp$ Memory Wall (`LPI-362`) x Zero-RMSNorm Spinor (`poincare_h3`/`Weft#557`)

**Strict Constraints (`H4` / `K-06` / Law 3):**
- **ZERO GPU access** (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`; local RTX 3080 is halted pending reset).
- Use `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B` on CPU (`MemAvailable` guard: load only single-layer safetensors slices, `<512 MiB` peak RSS).
- **Zero bare `assert`s** (use explicit `if not ...: raise RuntimeError(...)`). Verify 3-mode R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`) produces byte-identical JSON/stdout SHA-256.
- Work strictly inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi357_ml_stage1/strike_ml1_metriplectic_m3/`. Do NOT edit `cartography/` or git-push anything.

## Scientific Targets & Exact Kill Gates (Preregistered Stage 1)

### Experiment 1A (`EXP-Q-LPI360-METRIPLECTIC-ML`): Skew-Plus-Dissipative Kick Recovery on Real Looped/Dense Layer Weights
- **Portal / Formal Basis:** `Foundation-0/math0#344` (`Math0.TimeQuotientMetriplectic`, metriplectic bracket $\dot{z} = J\nabla H - \gamma M\nabla S$, reversible $J^\top=-J$ + contractive dissipative $M\succeq 0$).
- **Real Weight Fixture:** Inspect safetensors under `[REDACTED_SECRET:unix_home_path]/.cache/huggingface/hub/models--nvidia--NVIDIA-Nemotron-Labs-Dory2.0-4B-BF16/snapshots/` (and fallback/comparison slice from `models--google--gemma-4-E2B-it/snapshots/`). Extract 4 real projection weight blocks ($W \in \mathbb{R}^{d\times d}$ or cropped $256\times 256$ principal subblocks from real attention/MLP layers).
- **Protocol:** Apply realistic W4 symmetric per-channel quantization kicks ($\Delta W = Q_4(W) - W$) to a multi-step recurrent/looped residual stack ($K=4, 6, 8$ steps, matching looped-transformer dynamics). Compare 3 matched-compute update rules on OOD calibration inputs (5 seeds + scrambled-sign & random-orthogonal matched nulls):
  1. **Metriplectic (`J - gamma M`)**: skew-symmetric rotation + SPD dissipative damping toward clean manifold;
  2. **Skew-only (`gamma = 0`)**: conservative orthogonal / Cayley rotation control;
  3. **Gradient-only (`J = 0`)**: pure dissipative contraction control.
- **Metrics:** Kick recovery ratio ($\|h_K^{\text{pert}} - h_K^{\text{clean}}\| / \|h_0^{\text{pert}} - h_0^{\text{clean}}\|$), held-out trajectory cosine/KL drift at $K=4 \to 8$, and Jacobian spectral radius.
- **Kill Gate (`KG-ML1A`):** KILL unless Metriplectic beats BOTH skew-only and gradient-only controls on held-out $K=8$ drift by $\ge 15\%$ across $\ge 4/5$ seeds AND beats scrambled-input null ($p < 0.05$) without blowing up clean-trajectory error ($> 5\%$ overhead kills).

### Experiment 1B (`LPI-362` `M3` Exact Conservation Law & Depth-Only Escape Test):
- **Portal / Formal Basis:** `Foundation-0/math0#345` (`Math0.TripodSchurReflectionWall` + `QWEN4_WHY_PEEL_AUDIT.md` `M3`).
  - Single-layer bound: $\tau \sin\theta + \varepsilon_\parallel/\|k_*\| \ge \|r\|/\|k_*\|$, saturated uniquely by rank-1 $\Delta W = r k_\perp^\top / \|k_\perp\|^2$ (`P_\perp` Woodbury–Schur resolvent). Rank $r > 1$ CANNOT bypass it; ONLY multi-layer depth $\sum_{\ell=1}^L \tau_\ell \sin\theta_\ell$ (or Jacobian gain $>1$) can escape!
- **Real Weight Fixture:** Extract 8 consecutive layers' MLP down-projection / linear slices from `Dory2.0-4B` or `gemma-4-E2B-it` (`safetensors`, mmap, `<300 MiB` RAM).
- **Protocol:** Inject a target key-value edit $(k_*, r)$ orthogonalized against $p \in \{16, 64, 128\}$ retained anchor keys $X_p$ under strict per-layer Frobenius cap $\tau \in \{0.15, 0.50\}$ (matching `hybrid-cls-v2` & Portal 6 `3.jpeg`!):
  1. **Single-layer rank-1 $P_\perp$ vs rank-$r$ ($r \in \{4, 16\}$) clamped LoRA** (verify exact `M3` conservation wall numerically: zero bypass from higher rank!);
  2. **Multi-layer depth-distributed $P_\perp$** across $L \in \{2, 4, 8\}$ layers with total budget $\sum_\ell \tau_\ell$ vs equal-total-Frobenius single-layer and random-subspace controls (measure exact recall error $\| \hat{y}(k_*) - y_* \| / \|r\|$ AND anchor preservation drift $\max_j \|\Delta y(x_j)\|$!).
- **Kill Gate (`KG-ML1B`):** Verify (i) single-layer rank-16 NEVER beats rank-1 $P_\perp$ by $> 10^{-10}$ under $\|\Delta W\|_F \le \tau$ (exact `M3` law!), AND (ii) $L=8$ depth-distributed $P_\perp$ turns a single-layer impossible regime ($\tau=0.15, \sin\theta=0.5 \implies \text{deficit} > 0.9$) into $\ge 90\%$ exact recall recovery with $\le 1\%$ anchor drift (beating equal-budget random-subspace & naive additive LoRA controls across 5 seeds).

### Experiment 1C (`poincare_h3`/`mobius_s2` Zero-RMSNorm Spinor + `BoundedLLG` Twin Check):
- Compare Cayley/Möbius ball projection $T_a(x)$ (`Zero-RMSNorm`, Portal 6 `1-3.jpeg`) vs standard `RMSNorm` + `BoundedLLG` (`Weft#557`) under W8A8/W4A8 quantization kicks across $K=1 \to 8$ loops (matched params/compute, checking prefix leakage `A3 = 0`, outlier crest factor, and `K`-extrapolation drift).
- **Kill Gate (`KG-ML1C`):** Honest PASS/PARTIAL/FALSIFIED against `RMSNorm` baseline on outlier ratio, `A3` prefix leakage (`0` required), and `K=8` drift.

## Deliverables
1. Clean runnable, zero-assert Python verification & benchmark suite in `strike_ml1_metriplectic_m3/run_strike_ml1.py` + `results_ml1.json`.
2. 3-mode R4 parity check (`-I -B`, `-I -O -B`, `-I -B -W error`) logged with SHA-256.
3. Compact `<=30L` receipt at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi357_ml_stage1/strike_ml1_metriplectic_m3/FINDINGS.md` containing exact numbers, real cached tensor layer names, kill-gate verdicts (`PROMOTE_TO_STAGE2` / `PARTIAL` / `FALSIFIED`), and concrete Stage-2 PR target (`Moissanite-Labs/weft` or `Moissanite-Labs/quant`).
