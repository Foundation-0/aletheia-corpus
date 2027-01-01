# Scaling Predictive Coding to Large Language Models

Predictive coding (PC) trains a network by letting its activities settle to a minimum of an energy, with only local computations. Three changes make this settling converge in deep transformers, in single precision, so that PC pretrains a Qwen3-0.6B language model on 1B tokens to the perplexity of backpropagation and trains a ViT on ImageNet-1k to the same accuracy.

[![Python 3.11+](https://img.shields.io/badge/python-3.11%2B-3776AB?logo=python&logoColor=white)](https://www.python.org/downloads/)
[![JAX](https://img.shields.io/badge/built%20with-JAX-A142F4)](https://github.com/jax-ml/jax)
[![Live demo](https://img.shields.io/badge/live%20demo-GitHub%20Pages-2EA44F)](https://rel-int.github.io/ScalingPCtoLLMs/)

Code for the paper *Scaling Predictive Coding to Large Language Models* by Matteo Forasassi, Chang Qi and Tommaso Salvatori (Relational Intelligence, Inc. and TU Wien).

![Animation of PC-EP on the 6-block reference transformer, in six stages, with the cosine between the update and the backpropagation gradient against 50 relaxation steps. In double precision: PC-EP with uniform precisions, where the nudge barely reaches the early layers; with equilibrated precisions, where 50 steps of gradient descent are too few; and with heavy ball, which reaches the equilibrium. In single precision: the same PC-EP storing x* + Δx, which rounds away the early displacements; TanPC, which stores Δx on its own with derivatives at the frozen free state; and ΔPC, which takes the derivatives at the current state.](assets/pc_method.gif)

*PC-EP on the 6-block reference transformer, in double and single precision. The curves are simulated by [`assets/pc_transformer_sim.py`](assets/README.md).*

PC-EP relaxes the activities of the network to the minimum of the energy (free phase), weakly nudges the output towards the target with strength $\beta$ (nudged phase), and updates every weight from the prediction error of the vertex it projects to and the activity of the vertex it reads from. In a deep network this relaxation does not converge in practical time. The paper fixes it in three steps:

1. **Equilibrated precisions.** The prediction error of every vertex can be weighted by any positive factor without changing the update at convergence. Setting these factors from how much the network amplifies the signal up to each vertex, with local information, bounds the condition number of the relaxation by the squared depth.
2. **Heavy ball.** Momentum on the resulting spectral band makes the number of relaxation steps grow at most linearly with depth.
3. **Displacements.** In fp32, the small changes that reach the early vertices are lost to rounding. Storing each vertex's displacement apart from its activity avoids this:
   - **TanPC** relaxes the linearised energy, and keeps a frozen copy of the forward pass to evaluate its derivatives;
   - **ΔPC** evaluates them at the current state, and needs no such copy. In the code it is `dpc` (folders and files), `lv` (run names of the reference model) or `live` (flags and functions).

## Results

Validation perplexity of Qwen3-0.6B on FineWeb-Edu and top-1 accuracy (%) of ViT-Ti/16 on ImageNet-1k, at the end of training (Table 1 of the paper), against the backpropagation twin (BP): the same model, data and recipe, trained with backpropagation.

| Model | ΔPC | TanPC | BP | Command |
|---|---|---|---|---|
| Qwen3-0.6B, 1B tokens (perplexity) | 26.69 | 26.49 | 26.38 | `bash qwen3/{dpc,tanpc,bp}/run.sh` |
| ViT-Ti/16, ImageNet-1k, 100 epochs (top-1 %) | 62.64 | 62.71 | 62.48 | `bash vit/{dpc,tanpc,bp}/run.sh` |

The paper also covers the 6-block reference transformer on TinyStories (Section 3), relaxation steps against depth (Appendix B), and physical hardware: asynchronous updates, local stopping, and analog non-idealities (Section 5, Appendix H).

## Interactive demo

The [live demo](https://rel-int.github.io/ScalingPCtoLLMs/) walks through the method on a small network that sees a digit and draws the next one, in the browser, in three chapters: PC-EP with equilibrated precisions and heavy ball, TanPC, and ΔPC. It relaxes the energy live, lets you change the depth (4, 12 or 24 vertices), race the methods, drag the nudge $\beta$, and click a value node to see its state, displacement and what single precision does to it. The demo is a static page with no build step; to run it locally:

```bash
cd demo
python -m http.server 8000   # then open http://localhost:8000
```

Opening `demo/index.html` directly from disk does not work, because browsers block ES modules on `file://`. See [demo/README.md](demo/README.md) for details.

## Installation

Python 3.11 (tested on H100 GPUs with CUDA 12). The models are written in JAX; `torch` and `torchvision` are only used to load ImageNet.

```bash
git clone https://github.com/rel-int/ScalingPCtoLLMs.git
cd ScalingPCtoLLMs
python3.11 -m venv .venv
source .venv/bin/activate
pip install -U pip
pip install -r requirements.txt          # includes jax[cuda12]==0.4.38
```

Paths are configured through environment variables:

- `PY`: the Python interpreter; defaults to `python`.
- `IMAGENET_ROOT`: a folder with the ImageNet-1k `train/` and `val/` directories.
- `IMAGENET_BLOB`: the packed copy of ImageNet-1k written by `vit/dpc/pack_imagenet.py`; read instead of `IMAGENET_ROOT` by `vit/dpc` and `vit/tanpc` when set, and required by `vit/bp`.
- `TMPDIR`: the XLA compilation cache.

## Data

- **TinyStories** (reference transformer, `proxy/`), 8192-token BPE; the tokeniser `pcep/data/tinystories/bpe.json` is included: `python pcep/prepare_data.py --train_mb 200`.
- **FineWeb-Edu** (Qwen3-0.6B, `qwen3/`), 10B-token sample with the Qwen3 tokeniser; the first 100M tokens are validation, the next 2.5B training (10.4 GB): `bash qwen3/prepare_data.sh`.
- **ImageNet-1k** (ViT, `vit/`), ILSVRC-2012: `export IMAGENET_ROOT=...`; `python vit/dpc/pack_imagenet.py --src $IMAGENET_ROOT --out $IMAGENET_BLOB` packs a copy that is faster to read (required by the backpropagation twin).

## Quick start

```bash
# Redraw the figures and print the tables from the paper's own runs, with no training
python proxy/figures/make_fig_50steps.py      # likewise make_fig_hardware.py, make_fig_depth.py
python proxy/analog/summarize.py              # Table 6 (analog non-idealities)
python figures/make_experiment_figs.py        # Table 1, Figures 9 and 10

# Reference transformer (TinyStories): the runs of Figure 3, then every figure of the reference model
cd proxy && ./run_all.sh fig3 && ./run_all.sh figures && cd ..

# Qwen3-0.6B with TanPC on 8 GPUs (likewise qwen3/dpc, qwen3/bp)
echo 8 > qwen3/tanpc/NGPU && bash qwen3/tanpc/run.sh
python qwen3/eval_ckpt.py <checkpoint>

# ViT-Ti/16 on ImageNet-1k with TanPC (likewise vit/dpc, vit/bp)
bash vit/tanpc/run.sh
```

## Repository layout

- `pcep/`: the reference transformer as a predictive coding network, with its vertices, predictions and cost (`transformer.py`), and TinyStories data (`data.py`, `prepare_data.py`).
- `proxy/`: every experiment on the 6-block reference transformer: PC-EP with equilibrated precisions, heavy ball, TanPC and ΔPC (`common.py`), the runs of Figures 3, 6 and 7 (`runs.py`), the condition number by Lanczos (`kappa_lanczos.py`), depth (`depth_scaling.py`), asynchronous updates and local stopping (`hardware_schedules*.py`), and analog non-idealities (`analog_paper.py`, `analog/`); `run_all.sh` runs them, `figures/` draws them.
- `qwen3/`: Qwen3-0.6B with ΔPC (`dpc/`, engine in `dpc_opt/`), TanPC (`tanpc/`, engine in `tanpc_opt/`) and the backpropagation twin (`bp/`); the spectral-cap ablation (`cap_ablation/`) and the computational cost (`cost/`).
- `vit/`: ViT-Ti/16 on ImageNet-1k with ΔPC, TanPC and the backpropagation twin; each folder's `config.sh` holds the paper's recipe.
- `figures/`: the figures and Table 1 of the large-scale runs, from the logs in `results/`.
- `results/`: the training logs and exported data of the paper's runs ([results/README.md](results/README.md)).
- `paper/`: the reproduction guide ([paper/README.md](paper/README.md)).
- `assets/`: the animation of this file and the script that makes it.
- `demo/`: the interactive in-browser demo, deployed to GitHub Pages.

## Reproducing the paper

[paper/README.md](paper/README.md) gives the exact commands for every figure and table: Section 3 and Appendix B (reference transformer and depth: Figures 3, 5, 6, 7), Section 4 and Appendices E, F, G (Qwen3-0.6B and ViT: Tables 1–5, Figures 9, 10), and Section 5 and Appendix H (hardware: Figures 4, 11, 12, Table 6). [results/README.md](results/README.md) maps every figure and table to the data behind it.

## Citation

```bibtex
@article{forasassi2026scaling,
  title  = {Scaling Predictive Coding to Large Language Models},
  author = {Forasassi, Matteo and Qi, Chang and Salvatori, Tommaso},
  year   = {2026}
}
```

The same metadata is in [CITATION.cff](CITATION.cff), which GitHub shows as "Cite this repository".
