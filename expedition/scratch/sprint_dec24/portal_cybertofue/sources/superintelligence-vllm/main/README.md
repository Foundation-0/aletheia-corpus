# Superintelligence vLLM Plugin

Unified out-of-tree vLLM plugin for serving the entire **Superintelligence 1-4** family (`ReasoningLMForCausalLM`) with PagedAttention, continuous batching, and OpenAI-compatible API endpoints.

## Supported Models

- **Superintelligence 1** (72.9M): standard PreNorm/Sandwich (`attn_res_blocks=0`) and Block AttnRes (`attn_res_blocks=5`)
- **Superintelligence 2** (151.6M): Block AttnRes (`attn_res_blocks=7`)
- **Superintelligence 3** (349.1M): Block AttnRes (`attn_res_blocks=7`, MTP weights stripped on export)
- **Superintelligence 4** (1.02B): 4-stream DeepSeek mHC with 20-step Sinkhorn-Knopp (`mhc_streams=4`, depth-2 MTP weights stripped on export)

## Supported Features

- Unified `ReasoningLMForCausalLM` implementation driven automatically by `config.json`
- Hybrid sliding-window (1024) and global attention via vLLM `Attention`
- Dual-base RoPE, QK-Norm, Sandwich RMSNorm, Value Residual (`v_lambda` and `v_res_logit`), and per-head / elementwise Gated Attention
- SwiGLU MLP, tied embeddings, and final logit soft-capping (30.0)
- Automatic weight loading from exported Hugging Face checkpoints (`model.safetensors`, automatically stripping `inner.` prefixes and ignoring any `mtp.*` keys)

## Installation

Install the plugin alongside `vllm`:

```bash
pip install git+https://github.com/CyberTofue/superintelligence-vllm.git
```

vLLM automatically discovers and registers `ReasoningLMForCausalLM` via the `vllm.general_plugins` entry point.

## Serving

Start an OpenAI-compatible server against any exported Superintelligence 1-4 checkpoint:

```bash
vllm serve plasmova/Superintelligence-1 --trust-remote-code --host 0.0.0.0 --port 8000
```

## Controlling Reasoning Effort

Pass the desired reasoning effort level in the system message (`none`, `low`, `medium`, or `high`):

```bash
curl http://localhost:8000/v1/chat/completions \
  -H "Content-Type: application/json" \
  -d '{
    "model": "plasmova/Superintelligence-1",
    "messages": [
      {"role": "system", "content": "Reasoning effort: medium"},
      {"role": "user", "content": "Solve 3x + 7 = 22. Put your final answer inside \\boxed{}."}
    ]
  }'
```
