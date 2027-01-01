# Reproducing the paper

Exact commands behind every figure and table of *Scaling Predictive Coding to Large Language Models*. Run them from the repository root unless a block starts with `cd`. The logs and data of the paper's own runs are in [`results/`](../results/README.md).

## Section 3 and Appendices B, D: the 6-block reference transformer (Figures 3, 5, 6, 7)

```bash
cd proxy
./run_all.sh fig3        # backprop; PC-EP with uniform / equilibrated precisions / heavy ball (fp64, 50 steps); fp32 runs, TanPC, ΔPC; kappa
./run_all.sh fig6_7      # uniform precisions at 50-1000 steps, equilibrated vs uniform at 100 steps
./run_all.sh depth       # Figure 5: TanPC from 2 to 18 blocks
./run_all.sh figures
```

`runs.py` defines every run: its seed, its data slice, the method and the number of relaxation steps, and the figure
it serves. Each run has its own seed and its own disjoint slice of TinyStories. Runs are cached in
`proxy/results/_runs/<name>.pkl` behind lock files, so `python runs.py worker [names]` can run on several GPUs at once.
The method itself (equilibrated precisions, heavy ball, TanPC, ΔPC) is in `common.py`, and the reference transformer in
`pcep/transformer.py`. κ is measured by Lanczos (`kappa_lanczos.py`) on snapshots of the trained networks.

The figure scripts in `proxy/figures/` read the runs of `proxy/results/` when they have been recomputed, and otherwise
the exported runs of the paper in `results/`, so `python proxy/figures/make_fig_50steps.py` (and likewise
`make_fig_steps.py`, `make_fig_hardware.py`, `make_fig_depth.py`) redraws the figures without any training.
`make_fig_hardware.py` also prints the numbers of Appendix H.1, for TanPC and ΔPC.

## Section 5 and Appendix H: physical hardware (Figures 4, 11, 12; Table 6)

```bash
cd proxy
./run_all.sh hardware                       # asynchronous updates and local stopping, TanPC and ΔPC
CUDA_VISIBLE_DEVICES=0 analog/run_grid.sh & # analog non-idealities: 273 runs of ~5 min, lock-shared, start several
python analog/summarize.py                  # Table 6 (and Figure 4c)
```

`analog_paper.py` simulates the chip. ΔPC uses the error `e = d - J(z) d` of Section 3; under weight noise, `J` is
computed with the noisy weights of each step.

## Section 4.1 and Appendices E, F: Qwen3-0.6B (Table 1, Figure 9, Tables 2, 3, 4)

| Run | Folder | GPUs (paper) |
|---|---|---|
| ΔPC | `qwen3/dpc/` (engine in `qwen3/dpc_opt/`) | 6 × H100 |
| TanPC | `qwen3/tanpc/` (engine in `qwen3/tanpc_opt/`) | 8 × H100 |
| Backpropagation twin | `qwen3/bp/` | 3 × H100 |

```bash
echo 6 > qwen3/dpc/NGPU && bash qwen3/dpc/run.sh     # likewise tanpc/run.sh, bp/run.sh
python qwen3/eval_ckpt.py <checkpoint>                 # validation perplexity on the held-out sequences (--attn_fp32: see below)
```

Each `config.sh` holds the exact recipe of the paper run (Table 2); `qwen3/batch.sh` holds the batch and schedule they
share.

- **Global batch and resuming.** The global batch is fixed at 192 × 512 tokens whatever the GPU count, through
  gradient accumulation. The ΔPC and TanPC runs resume automatically (`--resume auto`); to pause cleanly, `touch <ckpt>.STOP`. The
  backpropagation twin runs in one go and saves its checkpoint at the end.
- **Learning-rate schedule.** All three runs use the cosine schedule of 2.5B tokens (25,431 steps) and stop at 1B
  tokens (step 10,173, `--stop_at_step`).
- **Running on Slurm.** If the variable or the file `JOBID` holds a job id, `run.sh` runs inside that allocation with
  `srun --jobid`; `NGPU` too can be a variable or a file.
- **Validation.** The ΔPC run and the twin validate with fp32 attention, the TanPC run with bf16 attention;
  `eval_ckpt.py` uses bf16 by default and fp32 with `--attn_fp32`.

**Spectral cap (Table 3).** `qwen3/cap_ablation/run_one.sh <tag> <gpu>` trains one row of `configs.txt` (`none`, `cap8`,
`cap4`, `cap8_nores`) with the backpropagation trainer `qwen3/bp/train_bp.py` to 250M tokens; the perplexity of the table is the evaluation at step 2543.

**Computational cost (Table 4).** `qwen3/cost/run_bench.sh` times a step of each method on the checkpoints of the ΔPC
run (6 × H100, `summarize_bench.py` aggregates the timings), and `qwen3/cost/compute_flops.py` counts the FLOPs per
sequence of every phase (`--verify_xla 1` cross-checks the matrix products against the compiled program). Their outputs
go to `qwen3/cost/out/`; both read the measurements of the paper in `results/qwen3_0p6b/cost/` when they have not been
rerun.

## Section 4.2 and Appendix G: ViT-Ti/16 on ImageNet-1k (Table 1, Figure 10, Table 5)

| Run | Command | GPUs (paper) |
|---|---|---|
| ΔPC | `bash vit/dpc/run.sh` | 6 × H100, batch 516 |
| TanPC | `bash vit/tanpc/run.sh` | 6 × H100, batch 516 |
| Backpropagation twin | `bash vit/bp/run.sh` | 6 × H100, batch 516 |

The recipe of each run (Table 5) is in its `config.sh`.

## Large-scale figures and Table 1 from the logs

`python figures/make_experiment_figs.py` redraws Figures 9 and 10 from `results/` and prints Table 1 and the numbers
quoted in Section 4 and Appendices E and G.
