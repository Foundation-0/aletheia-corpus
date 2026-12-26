# Eigen-SWA & Symmetry Teleportation

**GPT-2 (124M) to 3.28 validation loss in 2,265 steps (1.19B tokens): 8.4× less data than `llm.c`, 2.5× fewer steps than AdamW, and the lowest step count ever submitted to Keller Jordan's `modded-nanogpt` optimization benchmark.**

<p align="center">
  <img src="assets/fig1_curves.png" alt="Validation loss vs training steps on identical GPT-2 (124M): AdamW 5,625 -> Muon 3,250 -> Record #46 2,690 -> Fermion Research 2,265" width="96%" />
</p>

> **Write-up:** [New World Record on modded-nanogpt](https://www.fermionresearch.com/research/gpt-2-in-2265-steps/) &nbsp;·&nbsp; **Official Track 3 submission:** [modded-nanogpt PR #434](https://github.com/KellerJordan/modded-nanogpt/pull/434)

---

## Results

Identical `GPT(50304, 12, 768)` architecture, FineWeb10B dataset, batch size (`524,288` tokens), validation split, and single forward-backward pass per step across **16 consecutive runs (`seeds 0..15`, zero dropped)**:

| Method | Steps to 3.28 | Tokens | Mean Val Loss | Margin `M >= 0.004` | Runs |
|---|---:|---:|---:|---:|---|
| Karpathy `llm.c` (2024 reference) | ~19,073 | 10.00B | 3.28000 | n/a | Reference |
| Tuned AdamW | 5,625 | 2.95B | 3.27903 | n/a | Baseline |
| Tuned Muon (`#36`) | 3,250 | 1.70B | 3.27866 | `+0.00424` | `n = 10` |
| Accepted World Record (`#46`) | 2,690 | 1.41B | 3.27833 | `+0.00473` | `n = 8` |
| Previous Lowest Submission (`#429`) | 2,275 | 1.193B | 3.27892 | `+0.00434` | `n = 16` |
| **Fermion Research (earliest passing step)** | **2,265** | **1.188B** | **3.27888** | **`+0.00449`** | **`n = 16` · PASS** |
| **Fermion Research (`16/16` leave-one-out)** | **2,270** | **1.190B** | **3.27852** | **`+0.00591`** | **`n = 16` · PASS** |
| **Fermion Research (at step 2,275)** | **2,275** | **1.193B** | **3.27818** | **`+0.00730`** | **`n = 16` · PASS** |

---

## Two Geometric Ideas

1. **Exact Cross-Layer Symmetry Teleportation (`eigen_swa/symmetry_teleport.py`)**
   Standard optimizers update one weight matrix at a time and walk blindly past continuous cross-layer symmetries. In a `ReLU²` MLP, scaling neuron `k`'s incoming row by `c_k` and outgoing column by `c_k^-2` leaves every prediction and the loss invariant to machine precision (`Δy = 0`), while shifting gradients with cubic (`c_k^3`) sensitivity. Every 25 steps we solve across all 36,864 MLP neurons simultaneously to equalize relative gradient norms and transport optimizer states covariantly across the jump. For frontier Transformers, the exact same module supports diagonal **SwiGLU / MoE** teleportation `(W_up, W_proj) -> (c W_up, c^-1 W_proj)`.

2. **Curvature-Conditioned Eigen-SWA (`eigen_swa/eigen_swa.py`)**
   Introduced by Fermion Research. Every adaptive optimizer spends the entire training run measuring the eigenbasis `(Q_L, Q_R)` and per-direction variance `v_ij` of every weight matrix, and then discards that entire geometric map during scalar weight averaging. Eigen-SWA rotates `(E - theta_T)` into the optimizer's eigenbasis and filters every mode via a universal 2-parameter sigmoid:

   ```text
   lambda_ij = -0.2 + 1.2 * sigmoid(zscore(log(v_ij)))
   W_eval    = theta_T + Q_L @ (lambda * (Q_L.T @ (E - theta_T) @ Q_R)) @ Q_R.T
   ```

   Steep, noisy canyon walls (`v_ij` large) snap toward `E` (`lambda -> 1.0`), erasing minibatch rattle; flat valley floors (`v_ij` small) glide forward without lag (`lambda -> -0.2`). Pairing this with trajectory `RMS-65` row-norm restoration extracts **`-0.00050` nats of free loss (~7 frontier training steps)** with no extra forward or backward passes.

<p align="center">
  <img src="assets/fig4_wall_and_seeds.png" alt="Breaking the 1:1 conservation wall across all 16 consecutive runs" width="94%" />
</p>

---

## Install

```bash
pip install git+https://github.com/fermionresearch/eigen-swa
```

Requires Python 3.10+ and PyTorch 2.1+.

---

## Drop-In Usage (PyTorch)

### 1. Eigen-SWA on any `AdamW` training run

```python
from eigen_swa import EigenSWATracker, apply_eigen_swa_adamw

tracker = EigenSWATracker(model, ema_tau=120.0, rms_tau=65.0)

for step in range(total_steps):
    loss.backward()
    optimizer.step()
    optimizer.zero_grad(set_to_none=True)
    if step >= int(0.75 * total_steps):
        tracker.update(model, track_rms=(step >= int(0.90 * total_steps)))

# Harvest free loss at checkpoint export using AdamW's existing exp_avg_sq buffer:
eval_weights = apply_eigen_swa_adamw(model, tracker, optimizer, in_place=True)
```

For second-order optimizers (SOAP, Shampoo, Muon-SOAP), call `apply_eigen_swa_kron(theta, ema, q_left, q_right, v_rot, rms_sq)` directly in the rotated eigenbasis.

### 2. Exact Diagonal Symmetry Teleportation for SwiGLU / MoE

```python
from eigen_swa import teleport_swiglu_mlp

# Every 25 to 100 steps (zero forward passes, ΔL = 0 to machine precision):
teleport_swiglu_mlp(
    w_up=block.mlp.up_proj.weight,
    w_proj=block.mlp.down_proj.weight,
    g_up_rms=up_grad_ema.sqrt(),
    g_proj_rms=down_grad_ema.sqrt(),
    optimizer=optimizer,
    alpha=0.25,
)
```

---

## Verify All 16 Benchmark Logs & Run Unit Tests

Verify all 16 consecutive `H100` logs (recomputing every table and checking embedded script SHA-256) with zero dependencies outside the Python standard library:

```bash
python3 benchmark/verify_logs.py
```

Run the FP64 mathematical invariance & Eigen-SWA unit tests:

```bash
python3 tests/test_geometry.py
```

Reproduce a single `modded-nanogpt` Track 3 run on `4×H100` (also supports `1, 2, 4, 8` GPUs):

```bash
torchrun --standalone --nproc_per_node=4 benchmark/train_gpt_v9_solo1.py --seed 0 --val_sparse
```

---

## Repository Layout

```text
eigen_swa/
  eigen_swa.py           # Eigen-SWA (AdamW, right-basis, Kronecker/SOAP) + RMS-65 tracker
  symmetry_teleport.py   # Exact ReLU^2 cubic and SwiGLU/MoE diagonal symmetry teleportation
tests/
  test_geometry.py       # FP64 invariance, exact gradient-balance, and Eigen-SWA unit tests
benchmark/
  train_gpt_v9_solo1.py  # Exact locked Track 3 training script (embedded in all 16 logs)
  verify_logs.py         # Stdlib-only verifier for all 16 raw logs
  summary.tsv            # Per-seed validation loss table and SHA-256 manifest
  logs/                  # All 16 raw consecutive H100 training logs (seeds 0..15)
  LICENSE.modded-nanogpt # Upstream MIT license for the benchmark script
```

---

## Citation

At Fermion Research, we don't publish traditional research papers. We think too much real knowledge gets buried behind academic formatting and months of review lag. Everything we discovered is right here, open and reproducible. If this work helps your research or training runs, please link directly to [our write-up](https://www.fermionresearch.com/research/gpt-2-in-2265-steps/) or this repository.

---

## Acknowledgements

Built for and evaluated on Keller Jordan's [modded-nanogpt](https://github.com/KellerJordan/modded-nanogpt) Track 3 optimization benchmark. The benchmark script builds on modded-nanogpt and on the open Track 3 submissions [#420](https://github.com/KellerJordan/modded-nanogpt/pull/420), [#424](https://github.com/KellerJordan/modded-nanogpt/pull/424) and [#425](https://github.com/KellerJordan/modded-nanogpt/pull/425). Symmetry teleportation builds on Zhao et al., *Symmetry Teleportation for Accelerated Optimization* (NeurIPS 2022).

## License

MIT. The benchmark script keeps modded-nanogpt's MIT notice in `benchmark/LICENSE.modded-nanogpt`.
