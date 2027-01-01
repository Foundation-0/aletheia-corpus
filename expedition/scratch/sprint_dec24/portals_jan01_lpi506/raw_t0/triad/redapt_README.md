# ReDAPT: Recurrent Depth Adaptation for Large Reasoning Models

<div align="center">
  <a href="https://arxiv.org/abs/2612.44397"><img src="https://img.shields.io/static/v1?label=arXiv&message=ReDAPT&color=red&logo=arxiv" alt="ReDAPT paper on arXiv"></a> &ensp;
  <a href="https://huggingface.co/papers/2612.44397"><img src="https://img.shields.io/static/v1?label=Hugging%20Face&message=Paper&color=yellow&logo=huggingface" alt="Hugging Face Paper"></a> &ensp;
  <a href="https://jet-ai-projects.github.io/ReDAPT/"><img src="https://img.shields.io/static/v1?label=Project&message=Page&color=green" alt="Project Page"></a>
</div>

<p align="center">
  <a href="assets/teaser.pdf"><img src="assets/teaser.png" width="95%" alt="Starting model, matched non-recurrent training and ReDAPT on math, code and multi-turn tool use"></a>
</p>

## 💡 Introduction

**ReDAPT** converts an existing reasoning model into a stronger looped model.
It reuses the middle layers three times per token, sharing their weights across passes.
On Qwen3-8B, ReDAPT raises accuracy from **43.85% to 69.69%** on HMMT25
and from **48.85% to 67.18%** on LiveCodeBench v6.

Two stages teach the model to use this extra computation.

- **Supervised fine-tuning (SFT)** adapts the model to its new depth by training all three passes together on worked solutions.
- **On-policy distillation (OPD)** improves reasoning on the adapted model's own responses. A pair of teacher checkpoints supplies token-level feedback, with the largest gains from the recurrent passes.

<p align="center">
  <a href="assets/overview.pdf"><img src="assets/overview.png" width="95%" alt="Reusing the middle layers, adapting with SFT and distilling on student rollouts"></a>
</p>

Across six models from the Qwen3, OLMo 3 and Ministral 3 families, ReDAPT improves
competition math by **13.4 percentage points** and code generation by **19.3 points**
on average. The four Qwen3 models also gain **17.1 points** on multi-turn tool use.

### Contents

- [Results](#results)
- [Method](#method)
- [Installation](#installation)
- [Quick start](#quick-start)
- [Qwen3-4B workflow](#qwen3-4b-workflow)
- [Evaluation](#evaluation)
- [Acknowledgments](#acknowledgments)
- [Citation](#citation)

## Results

ReDAPT outperforms both the starting model and the non-recurrent model trained
with the same SFT and OPD recipe on **all 34 model–benchmark pairs**.

<p align="center">
  <a href="assets/results.png"><img src="assets/results.png" width="92%" alt="Full benchmark results for six models and six training settings. Blue rows show ReDAPT."></a>
</p>

Math uses Avg@32 and code uses Avg@4. BFCL reports the success rate over 800
multi-turn conversations. The Avg. column weights the five math and code benchmarks
equally. The code gain in the introduction pools the 279 v5 and 131 v6 problems.
See [the results and evaluation protocol](docs/evaluation.md) for a text version.

## Method

1. **Introduce recurrence.** Preserve the first and last quarters of the transformer. Divide the remaining layers into two blocks and reuse both blocks on each pass. [Loop residuals](docs/architecture.md) let each pass read from the prelude and the previous pass.
2. **Adapt with SFT.** Train the original weights and new residual parameters together. Compute next-token cross-entropy on assistant tokens at the final output.
3. **Distill on student responses.** Sample from the adapted model. Score the student's top 16 tokens with a reference and a post-trained teacher. Fit a [tilted target](docs/distillation.md) over those tokens and the remaining probability mass.

This repository provides a **single-device PyTorch reference implementation** of
the conversion, SFT, rollout collection, cached OPD and generation. The short
examples use small batches and recompute prefixes during generation. The
[paper recipe](docs/training.md) documents the full-scale training schedule and
the differences from these examples.

## Installation

```bash
git clone https://github.com/jet-ai-projects/ReDAPT.git
cd ReDAPT
python -m venv .venv
source .venv/bin/activate
python -m pip install -r requirements.txt
```

The CPU tests use Python 3.12, PyTorch 2.14.0 and Transformers 5.22.2.
For GPU training, install the PyTorch build for your hardware before the other dependencies.

## Quick start

```bash
python -m scripts.smoke
python -m unittest discover -s tests
```

The smoke test builds a tiny Qwen3 model locally, runs one SFT update, samples
a response, scores it with two tiny anchors, runs one OPD update and reloads the
checkpoint. It requires no model downloads.

## Qwen3-4B workflow

These commands exercise both stages with short examples. Training uses FP32
weights and AdamW states with BF16 autocast. Scoring keeps the student and
both anchors on one device. Use the [CPU example](#quick-start) to check
the pipeline on a laptop.

### 1. Prepare demonstrations and prompts

Start with the included toy records or substitute your own [JSONL data](docs/data.md).

```bash
python -m data_curation.prepare --stage sft --model Qwen/Qwen3-4B \
  --input examples/demos.jsonl --output runs/sft.jsonl
python -m data_curation.prepare --stage opd --model Qwen/Qwen3-4B \
  --input examples/prompts.jsonl --output runs/prompts.jsonl
```

### 2. Convert and adapt

```bash
python train.py --stage sft --model Qwen/Qwen3-4B --passes 3 \
  --data runs/sft.jsonl --output runs/sft --steps 1 --batch-size 1 --bf16
```

### 3. Generate responses and cache teacher feedback

```bash
python -m data_curation.cache --student runs/sft --prompts runs/prompts.jsonl \
  --reference Qwen/Qwen3-8B-Base --teacher Kwai-Klear/Klear-Reasoner-8B \
  --output runs/cache --max-new-tokens 64 --samples 1 --bf16
```

### 4. Train on the cached targets

```bash
python train.py --stage opd --model runs/sft --data runs/cache \
  --output runs/opd --steps 1 --batch-size 1 --bf16
```

For another OPD block, generate a new cache with the updated checkpoint as the
student. Each block in the paper uses 200 updates before the next refresh.

## Evaluation

```bash
python -m evaluation.generate --model runs/opd \
  --prompt "How many positive divisors does 360 have?" --max-new-tokens 128 --bf16
```

The example checks generation after training. To aggregate predictions graded
by the benchmark tools, use the [per-problem JSONL format](docs/evaluation.md)
and run the following command.

```bash
python -m evaluation.summarize --input runs/scores.jsonl --require-full
```

## Acknowledgments

ReDAPT builds on [LoopRes](https://github.com/NUS-HPC-AI-Lab/LoopRes)
and the offline direct OPD approach in
[Lightning Weave](https://github.com/jet-ai-projects/Lightning-Weave).
See also [WISD](https://github.com/jet-ai-projects/WISD) for self-distillation
using a weakened model.

## Citation

```bibtex
@misc{wu2026redapt,
  title  = {{ReDAPT}: Recurrent Depth Adaptation for Large Reasoning Models},
  author = {Wu, Yecheng and Han, Song and Cai, Han},
  year   = {2026},
  eprint = {2612.44397},
  archivePrefix = {arXiv},
  primaryClass = {cs.LG},
  url = {https://arxiv.org/abs/2612.44397}
}
```
