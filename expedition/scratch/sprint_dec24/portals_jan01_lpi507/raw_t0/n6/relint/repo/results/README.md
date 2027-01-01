# Logs and data behind the figures and tables of the paper

These are copies or exports of the logs of the paper's runs. Rerunning the commands of
[paper/README.md](../paper/README.md) regenerates them.

- `*.txt`: training logs, verbatim, with absolute paths shortened to repository paths.
- `proxy_6block/`: the runs of the reference model. The original runs are pickles that also store the model parameters.
  They are exported to JSON with the parameters dropped and arrays as lists. `log` is a list of `{step, val, cos}`:
  - `val` is the validation loss; perplexity is `exp(val)`.
  - `cos` is the cosine with the backpropagation gradient.

  The figure scripts of `proxy/figures/` read these exports directly when `proxy/results/` has not been recomputed.
- Run names of the reference model: `std` uniform precisions, `eq` equilibrated precisions, `hb` + heavy ball, `tg`
  TanPC, `lv` ΔPC; `32` marks fp32 runs.

| Paper | Data in this folder | Produced by | Plotted / tabulated by |
|---|---|---|---|
| Fig. 3, the fixes on the 6-block transformer | `proxy_6block/runs/`: (a) `std_50s`, `eq_50s`, `hb_50`, `bp`; (b) `std32_50`, `hb32_50`, `tg_50` (TanPC), `lv_50s20` (ΔPC); (c) cosine of (a); (d) `lanczos_std50`, `lanczos_eq50` | `proxy/run_all.sh fig3` | `proxy/figures/make_fig_50steps.py` |
| Fig. 4a-b, 11, 12: asynchronous updates and local stopping (Fig. 4b: `activity_map_1e-2` of `hw_probe_local`; Fig. 12c: `activity_map`, tolerance 1e-3) | `proxy_6block/hardware_tanpc/`, and `proxy_6block/runs/{bp,tg_50}` | `proxy/run_all.sh hardware` | `proxy/figures/make_fig_hardware.py` |
| Appendix H.1: the same with ΔPC (numbers in the text) | `proxy_6block/hardware_dpc/` | `proxy/run_all.sh hardware` | `proxy/figures/make_fig_hardware.py` (printed) |
| Fig. 4c, Table 6: analog non-idealities | `analog_nonidealities/results.jsonl` (every run) | `proxy/analog/run_grid.sh` | `proxy/analog/summarize.py` |
| Fig. 5: relaxation across depth | `depth_sweep/n{2..18}.json` | `proxy/run_all.sh depth` | `proxy/figures/make_fig_depth.py` |
| Fig. 6: uniform precisions, 50-1000 steps | `proxy_6block/s2_standard_ep_training/` (`.csv` = plotted points) | `proxy/run_all.sh fig6_7` | `proxy/figures/make_fig_steps.py` |
| Fig. 7: equilibrated vs uniform precisions | `proxy_6block/s4_training_equilibrated/` | `proxy/run_all.sh fig6_7` | `proxy/figures/make_fig_steps.py` |
| Table 1, Fig. 9: Qwen3-0.6B | `qwen3_0p6b/qwen_{dpc,tanpc,bp}.txt` | `qwen3/{dpc,tanpc,bp}/run.sh` | `figures/make_experiment_figs.py` |
| Table 3: spectral cap | `qwen3_0p6b/cap_ablation/train_{none,cap8,cap4,cap8_nores}.txt` (perplexity at step 2543) | `qwen3/cap_ablation/run_one.sh` | — |
| Table 4: computational cost | `qwen3_0p6b/cost/raw/*.json` (timings), `results_6gpu.json`, `flops_qwen06b_0p5B.json` | `qwen3/cost/run_bench.sh` and `summarize_bench.py` (timings), `qwen3/cost/compute_flops.py` (FLOPs) | — |
| Table 1, Fig. 10: ViT on ImageNet-1k | `vit_imagenet1k/in1k_{dpc,tanpc,bp}.txt` | `vit/{dpc,tanpc,bp}/run.sh` | `figures/make_experiment_figs.py` |

Notes:

1. **Seeds and data slices.** Every curve of Figure 3 has its own seed and data slice. The ΔPC hardware runs use the
   same networks as TanPC for the probes, but other held-out batches (4-7 instead of 0-3). Their training runs share
   the seed, initialisation and data of `lv_50s20` (Figure 3b), their synchronous reference.
2. **Analog grid.** `_r<k>` runs are independent (data, chip and initialisation: TanPC and PAT), `_s<k>` runs share the
   initialisation (ΔPC and the twin). The ΔPC weight-noise runs are `lvd_*`. The twin of the weight-bit
   rows is the post-training rounding `ptq` of the `tg_ref_r*` runs.
