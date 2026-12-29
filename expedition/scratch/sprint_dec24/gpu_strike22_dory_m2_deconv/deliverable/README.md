# A second scale fit for Dory 2.0 4B

This offline experiment tests whether a second calibration brings packed Dory predictions closer to the BF16 model. It includes code, window scores and GPU measurements for researchers comparing local scale fits. The weights stay separate.

## Result

**Keep v1.** The selected second pass (J85) lowered perplexity on all three tests. It beat v1 on forward KL in 7 of 24 windows. It lost 2.10, 6.28 and 2.20 percentage points of the original KL reduction on WikiText-2, GSM8K and ARC-Challenge.

J85 reduced local projection error in all 52 layers. The largest gains came from the MLPs. Average output drift from BF16 rose in every layer family, including the recurrent layers. Forward KL measures the gap between the teacher's next-token probabilities and the student's. Smaller values indicate a closer match.

| Arm | Forward KL | Reference PPL | Top 1 % | Wins A | Wins v1 | R |
| --- | --- | --- | --- | --- | --- | --- |
| BF16 | 0.0000000000 / 0.0000000000 / 0.0000000000 | 20.5191313427 / 5.2101636606 / 9.3638159946 | 100.000 / 100.000 / 100.000 | 8 / 8 / 8 | 8 / 8 / 8 | n/a |
| A | 0.0519495123 / 0.0394308493 / 0.0318220758 | 21.0163328962 / 5.1308737242 / 9.3441362773 | 87.988 / 93.359 / 91.650 | 0 / 0 / 0 | 0 / 0 / 0 | n/a |
| v1 | 0.0357933911 / 0.0282559062 / 0.0255128979 | 20.9537134713 / 5.1321362799 / 9.2530403938 | 89.795 / 94.043 / 92.773 | 8 / 8 / 8 | 0 / 0 / 0 | 4.0452 / 3.4793 / 5.2766 |
| M2 | 0.0387318210 / 0.0329960382 / 0.0280298444 | 20.5479675431 / 5.0843641677 / 9.2258543865 | 88.428 / 93.896 / 92.285 | 8 / 8 / 8 | 0 / 0 / 1 | 3.3807 / 3.9689 / 5.5219 |
| J85 | 0.0368864618 / 0.0307330298 / 0.0262121812 | 20.5785190384 / 5.0979616984 / 9.2380272227 | 89.307 / 94.189 / 92.871 | 8 / 8 / 8 | 3 / 1 / 3 | 3.0381 / 3.0561 / 3.9165 |
| J90 | 0.0375332431 / 0.0325022423 / 0.0270087008 | 20.5684125472 / 5.0884363195 / 9.2371672175 | 88.818 / 94.287 / 92.871 | 8 / 8 / 8 | 0 / 0 / 1 | 3.1539 / 3.7901 / 4.4767 |
| G90 | 0.0385534770 / 0.0325788172 / 0.0274831669 | 20.5634835677 / 5.0951063105 / 9.2489872641 | 89.111 / 94.189 / 92.480 | 8 / 8 / 8 | 0 / 0 / 1 | 3.3831 / 3.8379 / 4.9389 |
| G100 | 0.0400889294 / 0.0339482833 / 0.0286457160 | 20.5354461308 / 5.0957502224 / 9.2421496432 | 88.770 / 93.604 / 92.432 | 8 / 8 / 8 | 0 / 0 / 0 | 3.7123 / 4.6662 / 6.4863 |
| Refit | 0.0360099953 / 0.0308226277 / 0.0258303258 | 20.8229246488 / 5.1211106934 / 9.2881079810 | 89.160 / 94.238 / 92.529 | 8 / 8 / 8 | 4 / 1 / 3 | 2.8271 / 3.0269 / 3.6630 |

All triples follow WikiText-2, GSM8K and ARC-Challenge. Each split has eight windows of 256 targets. Perplexity measures how much probability the model assigns to the recorded text. Top 1 measures agreement with BF16. Neither measures question answering accuracy. R divides the reflected KL increase by the absolute fitted change from A.

The [decision](results/decision.json) records the verdict **KEEP_V1**. J85 missed the hyper-validation KL, test KL and window win thresholds. The [protocol](PROTOCOL.md) describes each check. The [selection record](results/select.json) and [freeze](results/freeze.sha256) identify the candidate used throughout testing.

## What changed

A is the original packed model. The v1 checkpoint includes the first mixed scale fit and final norm adjustment. For each projection, the second fit applies the original weight to the input the student actually sees. This isolates the error of that projection from errors in previous layers.

M2 applies all changes together. J85 and J90 use 85% and 90% of the update. G90 and G100 replay each layer after changing its scales at 90% and 100%. Refit adjusts the final norm of J85. The decoder keeps its existing kernels and 2,949,579,424 weight bytes.

The recurrent mixer is Gated DeltaProduct (GDP). The model has 202 four-bit mixer matrices with individual tables and 29 eight-bit matrices. The shared lookup table experiment therefore does not apply. The [layer measurements](results/drift.json) distinguish accumulated output error from projection errors at identical inputs.

The [seven reflected controls](results/arms.json) reverse the fitted changes about A, including the final norm. None beat A across 168 window comparisons. The [cold reload](results/cold.json) reproduced all three J85 logit hashes. The [selection split](pins.json) has the original 32 windows. The earlier fit had no dedicated hyper-validation split, so this experiment used eight other corpus windows.

## CPU replay

From this directory, verify the archived files and run the tests with Python 3.12. The replay tests need only the standard library. The optional test_ridge.py uses PyTorch to compare the 24 ridge solutions with direct dense solves.

```bash
sha256sum -c SHA256SUMS
sha256sum -c results/freeze.sha256
python3 -I -B test_cpu.py
python3 -I -O -B test_cpu.py
python3 -I -B -W error test_cpu.py
```

## Repeating the fit

Use a fresh directory with copies of the Python files, shell scripts, pins.json and PROTOCOL.md. Keep the archived results separate. Set the following environment variables to absolute locations. Use an empty work directory outside the code directory for temporary activations and the candidate shard.

| Variable | Local input |
|---|---|
| PYTHON | Python 3.12 with the v1 dependencies, PyArrow and nvidia-ml-py |
| GUARD | Resource guard script supporting the options in guard.sh |
| BASE | [Original snapshot](https://huggingface.co/ahrazzle/Dory-2.0-4B-SphereMap-v4-LUT4) |
| V1 | [Deconv snapshot](https://huggingface.co/ahrazzle/Dory-2.0-4B-SphereMap-v4-LUT4-Deconv) with verification_receipt.json |
| HF_HUB_CACHE | Offline Hub cache with [BF16](https://huggingface.co/nvidia/NVIDIA-Nemotron-Labs-Dory2.0-4B-BF16), WikiText-2 raw, GSM8K main and ARC-Challenge |
| CODE_DATA | Directory containing the original training Parquet shards identified in pins.json |
| WORK | Scratch space with at least 14 GiB available |

Run `bash run.sh` with CUDA PyTorch 2.15, Triton 3.9 and nvcc for compute capability 8.6. The pinned code corpus must be supplied locally. Its text and model weights are absent from this package. The script checks the teacher revision, both checkpoint hashes and the token hashes. It stops if the original selection lock already exists.

The upstream weights use OpenMDW 1.1. The upstream modelling and configuration files retain their Apache 2.0 notices. See the licences in the linked snapshots.

## Decode and board power

| Pair | Arm | tok/s | W | J/tok | tok/J | Wh/run | Peak allocated MiB | Board peak MiB |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 1 | A | 36.9205721 | 62.3751316 | 1.6978720 | 0.5889726 | 0.0301844 | 2992.4907227 | 3529.1875000 |
| 1 | BEST | 36.8177241 | 71.6636377 | 1.9465119 | 0.5137395 | 0.0346047 | 2992.4907227 | 3529.1875000 |
| 2 | BEST | 36.7834233 | 72.3104372 | 1.9659096 | 0.5086704 | 0.0349495 | 2992.4907227 | 3529.1875000 |
| 2 | A | 36.7273739 | 72.5593235 | 1.9756879 | 0.5061528 | 0.0351233 | 2992.4907227 | 3529.1875000 |
| 3 | A | 36.7485579 | 71.5363656 | 1.9467087 | 0.5136875 | 0.0346082 | 2992.4907227 | 3529.1875000 |
| 3 | BEST | 36.7632328 | 72.0651896 | 1.9603196 | 0.5101209 | 0.0348501 | 2992.4907227 | 3529.1875000 |

Median paired retention was 100.0399%. NVML sampled the laptop GPU board during 64 cached steps per trial after eight warmups. The numbers exclude CPU, RAM and display power. Timing and energy can change with thermal state, ambient temperature, fan curves and dynamic power limits. These uncontrolled measurements do not establish an efficiency gain.
