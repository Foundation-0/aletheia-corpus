# LFM3-1.7B scale and readout experiment

This experiment measures how much teacher fidelity a four-bit model recovers by changing existing group scales, the final normalisation weights or both. [Results](results/audit.json) include all five arms, paired contrasts, timing and promotion checks. The directory contains code and measurements only.

## Reproduction

Use the pinned LiquidAI/LFM3-1.7B snapshot at `f72dfe953f534820b0cbbbff63b003fd2d43ced5`. The [input probe](results/preflight.json) records the native Transformers version, tokenizer, license and weight hashes. The runner uses local files with remote code disabled.

Run `bash run.sh all` from this directory on the measurement host. The guard checks available memory and GPU occupancy before each process. It waits 30 seconds after exit code 2 and allows six retries. The runner writes weights, token IDs and reference logits to `~/.cache/strike18-lfm3/`. It replaces previous run outputs there and in `results/`.

With `HF_HUB_OFFLINE=1` and `PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True`, use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` to run `interventions.py` and then `audit.py`. The first checks the saved tensors against the original weights. The second reads the parent directory logs, verifies selection and recomputes energy, contrasts and gates.

Use `sha256sum -c SHA256SUMS` to check the saved evidence. Run `bash verify.sh` to repeat CPU tests in three modes and refresh the manifest. Only after all gates pass, `stage.py` prepares a new local directory and `bash seal_stage.sh` verifies it. Neither publishes a model.

## Calibration

The [source inventory](results/sources.json) and [overlap scan](results/overlap.json) cover WikiText-2, the code sample, GSM8K and ARC-Challenge. Corpus construction checks token 8-grams and 64-character spans against the full test texts, slices and prompts. Fitting reads a separate file of 64 calibration windows with 256 targets each.

Each of 153 linear projections uses a signed Hadamard transform over 64 columns and 16 Gaussian levels. Two indices share a byte. Each group stores one FP16 scale. The tied embedding and output head, convolution kernels and normalisation weights use BF16.

The first 48 windows form four folds of 12. Ridge regression fits a common gain and a zero-mean correction per output row. Projections sharing the same input pool their held-out squared errors over 12 penalty settings. The solver refits on the 48 windows and applies rounded scales before the next projection.

A uses the original scales and final norm. S changes scales alone. N_scale mirrors S around A with the original norm. R fits the final norm on A. S+R fits it on S. Rounding the upper endpoint on the coarser FP16 grid keeps both scale offsets exactly opposite, even across powers of two.

Windows 48 to 55 select readouts by forward KL plus 0.05 times observed negative log likelihood. R uses no hinge. S+R compares hinge weights 0, 0.01 and 0.05. Mean forward KL on windows 56 to 63 selects S or S+R, with ties going to S. The [selection record](results/selection.json) fixes the choice before scoring.

## Measurement

Each test window starts with the beginning-of-sequence token. The BF16 teacher and each arm use the same targets and tied head. Top-1 counts matching predictions under the observed prefix. Exact match requires all 16 independently generated tokens to agree. Each domain has eight prompts.

A fresh process loads the selected checkpoint and compares the BF16 logits at every vocabulary entry against saved blocks of 128 targets. Three alternating pairs of fresh loads measure 128 cached greedy steps after warmup and a 64-token prefill. Speed retention uses the median of the three paired ratios.

Provisional Uncontrolled Laptop Telemetry (Not a Controlled Efficiency Claim)

NVML measures GPU board power, including idle and display load. The traces exclude wall power and cover timed decode only. Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).
