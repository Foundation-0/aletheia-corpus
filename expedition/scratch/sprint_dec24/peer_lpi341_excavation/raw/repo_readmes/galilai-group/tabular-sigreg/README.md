# Supervised Pretraining with SIGReg on Tabular Priors for In-Context Learning

Supervised pretraining of a compact TabPFN-style dual-axis transformer on synthetic HDF5 priors,
with SIGReg regularization to encourage Gaussian embeddings.

## Architecture

`NanoTabPFNModel` ([src/encoders/nanotabpfn.py](src/encoders/nanotabpfn.py)):

- Dual-axis transformer: **AlongRowAttention** (columns attend within each row) + **AlongColumnAttention** (rows attend within each column)
- 3 layers, 96-dim embeddings, 4 attention heads, 192-dim MLP hidden size
- Optional projector MLP before SIGReg loss
- SIGReg applied to column-view and/or row-view projections; strength controlled by `λ_col` / `λ_row`
- VCReg regularization available as a baseline alternative to SIGReg
- Classification head: 2 outputs (cross-entropy); regression head: 100 buckets (FullSupportBarDistribution)

## Installation

Requires a CUDA-compatible GPU (CUDA 12.4+). `stable-pretraining` and `stable-datasets`
are vendored as editable git submodules; `stable-pretraining` is marked `update = none`,
so it must be checked out explicitly.

```bash
git clone --recurse-submodules git@github.com:galilai-group/tabular-sigreg.git
cd tabular-sigreg
git submodule update --init --checkout stable-pretraining
uv sync
```

## Prior files

The classification λ-grid reads `300k_150x5_2.h5` from the repository root. The other
experiments expect pre-generated HDF5 priors and cached checkpoints under
`/cs/data/people/$USER/latable_cache/` (`$CACHE` below):

| File | Location | Used by |
|------|----------|---------|
| `300k_150x5_2.h5` | repo root | classification λ-grid |
| `300k_150x5_2.h5` | `$CACHE/supervised_lambda_grid/classification/` | normality analysis |
| `300k_150x5_2.h5` | `$CACHE/supervised_lambda_grid/classification/with_projector/` | VICReg baseline |
| `50x3_1280k_regression.h5` | `$CACHE/supervised_lambda_grid/regression/` | regression λ-grid, normality analysis (`--task regression`) |

## Experiments

### λ-grid sweep — classification

Sweeps the full `(λ_col, λ_row)` grid over `λ ∈ {0, 0.01, 0.1}`, 10 seeds per cell,
2500 steps each. Diagonal cells (`λ_col = λ_row`) also save projector-stripped backbone
checkpoints every 25 steps for the downstream checkpoint analyses. Outputs heatmaps
(mean steps to within 1% of max, mean ROC AUC at step 2500, final-step ROC AUC variance)
and Baseline-vs-SIGReg training curves under `experiments/supervised_lambda_grid/classification/`.

```bash
uv run python -m experiments.supervised_lambda_grid.run
```

Flags: `--plot` (plot from cache without training), `--num-runs N`, `--seed-start S`,
`--diagonal-only`, `--disable-projector`.

### λ-grid sweep — regression

Same sweep structure using the regression prior and R² evaluation.
Outputs under `experiments/supervised_lambda_grid/regression/`.

```bash
uv run python -m experiments.supervised_lambda_grid.run_regression
```

Flags: as above, plus `--base-only` (train only the `(0, 0)` cell).

### Linear probe per layer

Fits a logistic-regression probe on embeddings at each transformer layer, for every
diagonal λ pair, seed, and backbone checkpoint step; plots probe ROC AUC learning
curves per layer.

```bash
uv run python -m experiments.supervised_lambda_grid.run_linear_probe
```

### Normality analysis

Loads frozen backbone checkpoints from the λ-grid caches and measures whether
embeddings become more Gaussian over training (projector-less SIGReg, effective rank,
mean per-dim std) at each transformer layer.

```bash
uv run python -m experiments.supervised_measure_normality.run --task classification
```

Flags: `--task {classification,regression}`, `--plot`.

Outputs: `experiments/supervised_measure_normality/supervised_measure_normality_all_layers_all_metrics.png`
and `supervised_measure_normality_final_vs_ckpt.png`.

### VICReg baseline

Same 2-D sweep structure as the λ-grid, but with VCReg regularization over
`κ ∈ {0, 0.001, 0.01, 0.1}`.

```bash
uv run python -m experiments.vicreg.run_vicreg
```

Flags: `--plot`, `--num-runs N`, `--seed-start S`.

### Decision boundaries

Per-layer 2D projections (t-SNE and PCA) of target-column embeddings at step 2500
on toy classification datasets, colored by class, one figure per (dataset, projection)
pair. Loads diagonal-cell backbone checkpoints from the λ-grid cache.

```bash
uv run python -m experiments.decision_boundaries.run
```

## Source layout

```
src/
  encoders/nanotabpfn.py          # NanoTabPFNModel, SIGReg, VCReg
  supervised/
    nanotabpfn_classifier.py      # classification wrapper
    nanotabpfn_regressor.py       # regression wrapper
  pretrain.py                     # train() — shared training loop
  eval/                           # evaluation datasets + metrics, baselines
experiments/
  style.py                        # shared plotting helpers
  supervised_lambda_grid/         # λ-grid sweeps + per-layer linear probe
  supervised_measure_normality/   # embedding normality analysis
  vicreg/                         # VICReg baseline sweep
  decision_boundaries/            # per-layer embedding projections
```
