# Brief: `LPI-357` Strike ML-2 — Industrial & Manufacturing Quantization Operators (`LPI-361` / `LPI-361b` / `LPI-361c`) on Real Open-Weight Slices

**Strict Constraints (`H4` / `K-06` / Law 3):**
- **ZERO GPU access** (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`; local RTX 3080 is halted pending reset).
- Use `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B` on CPU (`MemAvailable` guard: mmap/slice only target layers from cached safetensors, `<512 MiB` peak RSS).
- **Zero bare `assert`s** (`if not ...: raise RuntimeError(...)`). Verify 3-mode R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`) produces byte-identical output SHA-256.
- Work strictly inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi357_ml_stage1/strike_ml2_industrial_mfg/`. Do NOT edit `cartography/` or git-push anything.

## Scientific Targets & Exact Kill Gates (Preregistered Stage 1)
All four operators were formally proved in `Foundation-0/continuum#98` (70 pure-`Init` Lean 4 theorems). Now test whether they genuinely beat matched standard quantization/pruning baselines on **REAL cached open-weight tensors**!

- **Real Weight Fixtures (mmap from local HF cache, zero downloads):**
  - Inspect `[REDACTED_SECRET:unix_home_path]/.cache/huggingface/hub/models--thinkingmachines--Inkling-2-Mini/snapshots/`, `models--nvidia--NVIDIA-Nemotron-Labs-Dory2.0-4B-BF16/snapshots/`, and `models--google--gemma-4-E4B-it/snapshots/` (or `E2B-it`).
  - Extract real router gate weights (`mlp.gate` / MoE routers), attention `q_proj`/`o_proj`, and non-power-of-two MLP projections (`gate_proj`/`up_proj`/`down_proj`).

### Experiment 2A (`EXP-Q-LPI361-INDUSTRIAL-ML` Part 1 — Controlled Implosion Ordered Block Rounding & Router-Hinge Protection):
- **Operator:** Sequential top-down/sensitivity-ordered block quantization with orthogonal error feedback projecting quantization error away from protected directions ($P_\perp \Delta W P_\parallel = 0$, e.g. top-k router decision boundaries / principal Hessian singular vectors), vs:
  - Standard simultaneous RTN (matched W4 / W3 bits);
  - Random-order block rounding (matched compute null);
  - Unprotected GPTQ-style sequential rounding without $P_\perp$ hinge guard.
- **Metrics:** Protected-direction drift ($\|\Delta W P_\parallel\|_F / \|W P_\parallel\|_F$), router top-k flip rate on calibration activations (5 seeds + scrambled-activation null), output KL divergence, and wall latency.
- **Kill Gate (`KG-ML2A`):** KILL unless Controlled Implosion cuts protected-direction / router flip rate by $\ge 30\%$ vs simultaneous RTN AND $\ge 15\%$ vs random-order null at matched W3/W4 bit budget with $\le +5\%$ held-out Frobenius/KL regression on unprotected directions.

### Experiment 2B (`EXP-Q-LPI361-INDUSTRIAL-ML` Part 2 — Schröder Prime-Width QRD Orthogonal Transforms):
- **Operator:** Prime-width unitary/real-orthogonal Schröder Quadratic-Residue Diffuser (QRD) transform $Q_p$ for prime widths $p \in \{31, 61, 127, 257\}$ (and block-prime factorizations matching real non-power-of-two weight dimensions without zero-padding waste!) vs:
  - Zero-padded FWHT/Hadamard (next power of 2, e.g. $127 \to 128$, $257 \to 512$, or non-power-of-two real hidden dims);
  - Identity (no rotation);
  - Random orthogonal Haar matrix (matched-width upper reference).
- **Metrics:** Orthogonality error $\|Q^\top Q - I\|_F$, peak-to-RMS crest factor reduction on real heavy-tailed weight rows, W4 & W3 RTN quantization MSE / cosine error, memory padding overhead, and CPU matvec latency.
- **Kill Gate (`KG-ML2B`):** KILL unless prime-width QRD eliminates padding overhead on non-$2^k$ widths AND reduces W3/W4 MSE vs Identity by $\ge 20\%$ while matching or beating zero-padded Hadamard at equal or lower bit/padding cost.

### Experiment 2C (`EXP-Q-LPI361BC-MANUFACTURING-ML` Part 1 — $67^\circ$ & Golden-Angle Layer Rotation + SIMP/Helmholtz Mask Continuation):
- **Operator:** Layer-to-layer $67^\circ$ ($67\pi/180$) and golden-angle ($2\pi/\varphi^2 \approx 137.508^\circ$) rotational interleaving across stacked layers (avoiding low-order rational resonances across depth) + SIMP ($p=1 \to 3$) with Helmholtz spatial smoothing for structured 2:4 / 50% pruning vs fixed $0^\circ$/$90^\circ$, random angles, and one-shot magnitude pruning at matched sparsity/bits.
- **Kill Gate (`KG-ML2C`):** KILL unless $67^\circ$/golden-angle reduces multi-layer worst-case resonant quantization error amplification vs rational-angle control ($0^\circ, 90^\circ, 60^\circ$) across $\ge 4/5$ seeds, AND SIMP+Helmholtz beats one-shot pruning at 50% sparsity on held-out multi-layer output MSE by $\ge 10\%$.

### Experiment 2D (`EXP-Q-LPI361BC-MANUFACTURING-ML` Part 2 — Multi-Pass Roughing/Finishing + Stoney Bilateral Moment-Balanced Updates):
- **Operator:** Two-pass roughing (coarse quantization/pruning) + finishing (residual compensation) paired with Stoney-inspired bilateral moment balancing ($M_{\text{net}} = 0$, counter-balancing row/column mean-and-skew shifts across paired up/down projections so cumulative layer bias cancels) vs single-pass and unpaired controls at strictly matched total bits & sparsity.
- **Kill Gate (`KG-ML2D`):** KILL unless multi-pass + bilateral balancing cuts multi-layer cumulative mean-shift / output drift by $\ge 25\%$ vs single-pass AND beats unpaired two-pass control across $\ge 4/5$ seeds.

## Deliverables
1. Runnable, zero-assert Python benchmark suite in `strike_ml2_industrial_mfg/run_strike_ml2.py` + `results_ml2.json`.
2. 3-mode R4 parity check (`-I -B`, `-I -O -B`, `-I -B -W error`) with exact SHA-256.
3. Compact `<=30L` receipt at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi357_ml_stage1/strike_ml2_industrial_mfg/FINDINGS.md` with exact numbers, real cached tensor specs, per-gate verdicts (`PROMOTE_TO_STAGE2` / `PARTIAL` / `FALSIFIED`), and concrete `Moissanite-Labs/quant` PR recommendations.
