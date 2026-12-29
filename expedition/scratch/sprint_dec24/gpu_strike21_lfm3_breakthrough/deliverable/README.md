# Fitting a four-bit LFM3 model

This experiment measures how closely a compressed language model follows the original BF16 model. It gives developers a way to compare four changes while keeping the same four-bit weight indices.

## What changes

Each group of 64 weights has a scale. Each four-bit index selects one of 16 values from a lookup table. A uses the original Gaussian table. S1 fits scales once. v1 also adjusts the final normalisation. M2 fits the scales a second time using inputs from the compressed model.

- **M2+R** adjusts only the final normalisation of M2. This changes how much each channel contributes to the next-token probabilities.

- **GS_S1** starts from the same S1 scales as M2. Gauss-Seidel reruns each layer with its new scales before fitting the next layer. Jacobi keeps all layers fixed until the end of the pass. Both choose from the same 12 ridge settings, which limit changes to the average scale and to individual scales.

- **M2_damp and M3_damp** apply a fraction of a proposed change in the second or third pass. The third pass starts at full M2.

- **LUT_global and LUT_per_proj** change the table values before fitting scales once more. They use the original weight matrix on the input seen by the compressed model. One table serves all projections in the first fit. Each of the 153 projections has its own table in the second. [LUT_fixed](ABLATION.md) measures the extra scale step alone.

The [protocol](PROTOCOL.md) reserves 48 windows for fitting, eight for tuning and eight for selection. Each has 256 targets. The [freeze](results/freeze.sha256) binds the code, settings, input hashes, fitted state hashes and decision before any test data enter the run.

## Reading the measurements

Forward KL measures the change in the teacher's next-token distribution, in nats per target. Reference perplexity (PPL) measures how well the model predicts the actual text. Lower values are better for both. The second selection score adds 0.05 times the negative log likelihood of the reference tokens to KL. Retention divides the improvement in KL over A by the improvement from A to M2.

Wiki 2K, GSM8K and ARC-Challenge each use eight windows of 256 targets. Wiki 16K uses 32 separate windows of 512 targets. It does not measure one continuous context. Greedy agreement requires all 16 generated tokens to match the teacher. It does not measure answer accuracy.

The [audit](results/audit.json) records each window comparison with A, v1 and M2. Each reflected control moves the scales and any changed table values equally far in the opposite direction from A. It keeps the original final normalisation. R divides the reflected increase in KL by the absolute fitted change from A. The [layer measurements](results/drift.json) give the size and direction of the changes.

## Findings

Keep M2. GS_S1 at γ = 0.90 won selection and lowered KL on all four tests. It improved perplexity on three, but ARC-C rose by 0.000255760. That small change fails the strict per-split gate. M2+R reduced perplexity on every split and lost both selection comparisons to M2.

Among eligible arms, GS_S1 had the lowest selection KL and combined score. The table uses the same split order for PPL as for KL. Wins count windows with lower KL out of 56. The last column counts exact teacher matches out of eight prompts per task.

| Arm | Wiki 2K KL | Wiki 16K KL | GSM8K KL | ARC-C KL | Reference PPL in split order | Wins A/v1/M2 | GSM/ARC |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| A | 0.1293762389 | 0.1128894667 | 0.0769087441 | 0.0806851157 | 39.839988 / 22.362165 / 6.061445 / 12.681437 | 0/1/0 | 0/1 |
| v1 | 0.1011880971 | 0.0868906742 | 0.0648313784 | 0.0679980908 | 37.934580 / 21.349332 / 5.899178 / 12.288572 | 55/0/5 | 0/1 |
| S1 | 0.1032282404 | 0.0881700182 | 0.0648050779 | 0.0681838895 | 38.494259 / 21.560889 / 5.945422 / 12.420725 | 55/9/3 | 0/1 |
| M2 | 0.0939350288 | 0.0821839656 | 0.0613889358 | 0.0631319155 | 38.172944 / 21.361164 / 5.946562 / 12.332413 | 56/51/0 | 0/1 |
| M2+R | 0.0941838324 | 0.0821958445 | 0.0614612627 | 0.0631968071 | 37.872539 / 21.274316 / 5.920159 / 12.269227 | 56/53/26 | 1/1 |
| GS γ1 | 0.0935689869 | 0.0821484858 | 0.0616402684 | 0.0630524584 | 38.098850 / 21.360111 / 5.939128 / 12.313542 | 56/52/31 | 1/1 |
| GS_S1 γ.9 | 0.0935016754 | 0.0816964322 | 0.0610998641 | 0.0627098799 | 38.095981 / 21.348726 / 5.946283 / 12.332669 | 56/55/35 | 1/1 |
| M2_damp | 0.0932450759 | 0.0818158707 | 0.0611406114 | 0.0626930997 | 38.100902 / 21.355300 / 5.942250 / 12.307100 | 56/53/38 | 1/1 |
| M3 γ1 | 0.0939152698 | 0.0820936141 | 0.0608630079 | 0.0628505982 | 38.125256 / 21.349886 / 5.932307 / 12.309335 | 56/53/37 | 1/1 |
| M3_damp | 0.0939233539 | 0.0821381987 | 0.0611046394 | 0.0627279370 | 38.146370 / 21.343854 / 5.933715 / 12.315350 | 56/53/33 | 1/1 |
| LUT_fixed | 0.0937115767 | 0.0818219721 | 0.0614476304 | 0.0628018659 | 38.138345 / 21.353951 / 5.937709 / 12.308692 | 56/54/34 | 1/1 |
| LUT_global | 0.0933873126 | 0.0816078797 | 0.0613815516 | 0.0628830033 | 38.123256 / 21.350595 / 5.949415 / 12.311606 | 56/54/40 | 1/1 |
| LUT_per_proj | 0.0931294261 | 0.0816970640 | 0.0611182425 | 0.0625378002 | 38.033090 / 21.347445 / 5.939995 / 12.311305 | 56/54/43 | 1/1 |

At the full step, Jacobi won hyper-validation and selection. Gauss-Seidel then won three test splits and lost GSM8K. At 0.90, Gauss-Seidel won selection and two test splits against equally damped Jacobi. Neither order consistently won.

Individual tables beat the unchanged table on all four splits and 37/56 windows. They beat M2 on KL and perplexity across all four splits. The gains over M2 were 0.623, 0.431, 0.352 and 0.736 percentage points of A's KL. Both Wiki gains fell below the two-point target. The shared table lost to the unchanged table on ARC-C.

Both damped Jacobi fits improved KL and perplexity on every test split. Neither beat M2 on selection. The [decision record](results/decision.json) gives the unrounded differences. The shared table beat M2 on selection KL but raised GSM8K perplexity by 0.002852. The release gates stopped the run before cold reload and decode timing.

The shared table replaces the 16 constants in the loader and adds no checkpoint bytes. The individual tables use 4,896 bytes in a separate file. Neither change adds inference operations. The [full measurements](results/audit.json) include every reflection and the [selection record](results/selection.json) includes both scores.

## Reproduce the checks

The run used Python 3.12, PyTorch 2.15.0+cu132, Transformers 5.24.0, Triton 3.9.0, tokenizers 0.23.3 and safetensors 0.8.0. It used the native model and reference convolution. Results can change with the device or kernel.

From this directory, verify the saved run and execute the CPU tests in three modes. These checks require no checkpoint.

```bash
export PYTHON_BIN="$(command -v python3)"
sha256sum -c SHA256SUMS
sha256sum -c results/freeze.sha256
bash run.sh verify
```

## Repeat the experiment

Use a fresh copy and retain only registration.sha256 and overlap.json under results. Keep reference.json for the control check after evaluation. Set LFM3_BASE_MODEL to the offline LiquidAI/LFM3-1.7B snapshot named for revision `f72dfe953f534820b0cbbbff63b003fd2d43ced5`. Set CORPUS_CACHE_DIR to the frozen input directory and WORK_CACHE_DIR to a separate empty directory outside the code tree.

The [input pins](pins.json) cover the teacher, A.safetensors and the A, S, N_scale and S+R files ending in .slots.safetensors. The [corpus record](results/overlap.json) fixes cal.json and data.json. M2_REFERENCE can point to the pinned second pass. Without it the runner rebuilds M2.

Set PROCESS_RUNNER to an executable that accepts a script path and its arguments. It should reserve an idle GPU with at least 10 GiB of available host memory, wait up to 900 seconds and limit each process to 600 seconds. Run the configured Python interpreter with `-I -B -u`. Check that each GPU process ends with zero live tensor bytes and less than 50 MiB of device memory in use after exit.

```bash
bash run.sh calibrate
bash run.sh evaluate
bash run.sh verify
```

To rebuild missing inputs from matching local Parquet files, install pyarrow. WIKI_TRAIN and CODE_DIR supply the training file and code shards. WIKI_TEST, MATH_TEST and ARC_TEST supply the test files. The following sequence checks the original hashes and offsets. It builds the test inputs only after the calibration command freezes the selection.

```bash
export HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True
"$PYTHON_BIN" -I -B inputs.py calibration
"$PROCESS_RUNNER" "$PWD/controls.py"
bash run.sh calibrate
"$PYTHON_BIN" -I -B inputs.py evaluation
bash run.sh evaluate
```

Weights and temporary logits stay in the external directories. After a passing runtime decision, stage.py can write the checkpoint, loader and measurements to a new external RELEASE_DIR. It makes no network calls.
