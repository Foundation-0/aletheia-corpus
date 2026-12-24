---
license: apache-2.0
license_link: https://www.apache.org/licenses/LICENSE-2.0
pipeline_tag: image-text-to-text
tags:
- image-text-to-text
- moe
library_name: transformers
---

# Inkling 2 Mini Base

<img src="https://cdn-uploads.huggingface.co/production/uploads/630e8f0bf6f6d700f50ebd2e/AvmDwmrWRMnKjOWvmLieg.png" style="display: block;margin-left: auto;margin-right: auto;width: 30%;">

<p align="center">
  <a href="https://github.com/thinking-machines-lab/tinker-cookbook">Tinker Cookbook</a>
</p>

## 1. General Information

Inkling 2 Mini Base is a pretrained multimodal base model (text and image inputs, text outputs) released prior to post-training. It is intended as a research and fine-tuning checkpoint—for example, for character and non-assistant persona training, controlled experiments on midtraining and post-training methods, interpretability research, and direct base-model exploration. It is not intended for direct end-user or production deployment as a chatbot or assistant; for production use, we recommend [Inkling 2 Mini](https://huggingface.co/thinkingmachines/Inkling-2-Mini).

**Languages:** English, general multilingual support

**Model provider:** Thinking Machines Lab, Inc.

**Date of release:** December 11, 2026

**License:** Apache 2.0

[Model Acceptable Use Policy](https://thinkingmachines.ai/model-acceptable-use-policy/)

## 2. Getting Started

The weights are available for download through Hugging Face [here](https://huggingface.co/thinkingmachines/Inkling-2-Mini-Base).

Inkling 2 Mini Base is available on the Tinker platform for LoRA fine-tuning and raw completion sampling (/v1/completions and token-level sampling via the Python SDK). See the [Tinker docs](https://tinker-docs.thinkingmachines.ai/) and [Tinker Cookbook](https://github.com/thinking-machines-lab/tinker-cookbook) for getting-started examples and base-model fine-tuning recipes.

### Required hardware

The model is distributed as a single checkpoint of about 20GB, in mixed NVFP4 and MXFP8 precisions.

Given its small size, it is possible to run this checkpoint on local AI compute for inference. We support:

* 1x NVIDIA DGX Spark
* Other GPUs and platforms are possible, with 32GB or more of VRAM recommended

### Required software

Running the model directly on your own hardware requires an inference deployment framework:

* For NVIDIA: SGLang, vLLM, Hugging Face, along with all of their respective dependency libraries.

## 3. Model Properties

### Model type

Multimodal autoregressive looped transformer (base model)

### Architecture type

A 24-layer decoder-only transformer with sparse Mixture-of-Experts (MoE) feed-forward layers. The middle 12 layers run three times with shared weights, giving 48 layer applications per token from 24 layers of weights. In each layer, each token is routed to 8 of 128 experts. Attention is a hybrid of local and global layers. The model is natively multimodal – images are encoded via a vision transformer – with image and text inputs projected into a shared hidden space and processed jointly by the decoder.

### Parameters

26.4B, 5.4B active

Note: the active-parameter count includes looping. With a single pass through the looped layers, the model has 3.4B active parameters per token; each extra pass adds about 1.0B, so the three passes it runs with give 5.4B.

### Numerics support

NVFP4 and MXFP8

### Input modalities

* Text: UTF-8 encoded text
* Image: Any pixel-based image input. For optimal performance, each image dimension should be between 40px to 4096px.

Inkling 2 Mini Base was trained with a context window of up to 512K tokens.

### Output modalities

Text

## 4. Training

Training data includes a broad variety of content types, including text, images, video. Training data for the model was drawn from publicly available sources, acquired from third-parties, generated internally, or synthetically generated or augmented. Publicly available data includes content from the public internet and publicly accessible repositories.

Data curation includes cleaning, processing, and modifying datasets. These processing steps, which vary by data type, may include deduplication and filtering to remove junk or other low-quality data, or to advance safety or other objectives.

## 5. Evaluations

We do not publish a standalone benchmark suite for Inkling 2 Mini Base, as this release is intended as a raw research and fine-tuning checkpoint rather than an out-of-the-box assistant. For downstream post-trained evaluations of this architecture and lineage, see the [Inkling 2 Mini model card](https://thinkingmachines.ai/model-card/inkling-2-mini/).

## 6. Safety

Because Inkling 2 Mini Base is a checkpoint prior to post-training, it has not undergone safety post-training. It behaves as a next-token predictor and will continue prompts across a wide range of topics—including potentially sensitive, harmful, or adult/roleplay prompts—according to patterns in its pretraining data rather than refusing them.

We assessed whether releasing open weights for this unaligned base checkpoint presents material incremental risk:

* **Dangerous capabilities (CBRN, cyber, loss of control):** Ahead of releasing Inkling 2 Mini, we evaluated CBRN, cyber, and loss-of-control risk on both the post-trained model and refusal-suppressed ("helpful-only") variants designed to estimate latent capability with safeguards removed, noted in the [Inkling 2 Mini Model Card](https://thinkingmachines.ai/model-card/inkling-2-mini/). Even with post-training elicitation and safeguards removed, Inkling 2 Mini sits materially below frontier thresholds and does not present risk of material uplift beyond what is already available in the open-weight ecosystem. Because Inkling 2 Mini Base precedes all post-training SFT, reasoning elicitation, and RL, its dangerous capabilities are bounded by those evaluations.
* **Everyday interaction and roleplay:** Unlike Inkling 2 Mini, this base checkpoint has no built-in conversational guardrails for self-harm, sycophancy, or sensitive interpersonal interactions. Out of the box, it does not behave as a conversational assistant and requires deliberate prompting or fine-tuning to use in chat or roleplay settings. Given the wide availability of comparable and larger open-weight base and roleplay models, we do not expect this checkpoint to materially increase risk in these settings beyond what is already available.

Across all areas, our analysis supports that Inkling 2 Mini Base is not likely to present material incremental risk beyond what is already available in the open-weight ecosystem.

## 7. Bias, risks and limitations

Inkling 2 Mini Base is a raw pretrained model, not a production assistant. It may exhibit general limitations common to foundation models—such as hallucination (generating plausible but factually incorrect or unsupported content) and uneven performance across domains—as well as the specific limitations identified for its post-trained version in the [Inkling 2 Mini Model Card](https://thinkingmachines.ai/model-card/inkling-2-mini/). As with other large-scale models trained on web-derived and synthetic data, it may reflect demographic, cultural, or linguistic biases from its training data and perform unevenly across less-represented languages, dialects, or subject areas.

Inkling 2 Mini Base’s knowledge is limited to information available as of its training cutoff, and it may not reflect events, developments, or changes that occurred afterward.

Several additional limitations are specific to this base checkpoint:

* **No instruction following or chat behavior out of the box:** As a next-token predictor without a chat template or SFT, it will continue prompts like autocomplete rather than following instructions or holding a structured conversation unless few-shot prompted or fine-tuned.
* **No built-in refusals or alignment:** The model has received no post-training refusal, anti-sycophancy, or conversational safety tuning and should not be deployed directly to end users.

Inkling 2 Mini Base is intended to be a research and fine-tuning artifact. We do not recommend deploying this model directly in production or user-facing applications without appropriate downstream alignment, use-case-specific safety evaluation, appropriate security infrastructure, application-layer safeguards, and oversight.

## 8. Legal

[Training Data Documentation](https://thinkingmachines.ai/training-data-documentation/)
