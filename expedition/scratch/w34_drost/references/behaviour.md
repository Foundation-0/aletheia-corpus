# Behaviour Drift and the Conversational Slice

## The Failure Mode Loss Curves Miss

When you fine-tune on real coding-agent transcripts, almost every session starts with an actionable ticket (`"Fix the failing parser test"`, `"Add --dry-run to deploy.sh"`), and the assistant's very first move — with your system prompt and 50+ tools in context — is a tool call (`112 / 113` fresh sessions in our dataset).

Validation NLL drops smoothly while the model learns a shortcut:
> *"System prompt + tools + first user turn = call a tool immediately."*

Type `"Hey there!"` or `"Don't touch any files yet — talk me through Flask vs FastAPI"` and an unguarded fine-tune fires `Bash("ls -la")` or `Glob`.

Even on the base `thinkingmachines/Inkling-2-Mini` (with a 54-tool coding harness declared at `effort="high"`), `"Hey there!"` triggered spurious `Bash` calls on **4 of 12** samples (**8/12** plain text).

## Fix 1: On-Policy Conversational Self-Distillation (`conversational_slice.py`)

Before training, generate ~10% of your row count (`130–150` short multi-turn conversations) **sampled from `thinkingmachines/Inkling-2-Mini` itself** at `effort=0.9`, conditioned on the **exact system prompts and full tool lists** from your dataset:

```bash
# Free dry run: inspect sample scenarios and cost bound (<$1 typical on Mini)
python scripts/conversational_slice.py --source-rows data/rows.jsonl --n 150 --out data/conversational --dry-run

# Generate the slice, then include it alongside your main rows
python scripts/conversational_slice.py --source-rows data/rows.jsonl --n 150 --out data/conversational
python scripts/prepare_dataset.py --input data/rows.jsonl --input data/conversational.jsonl --name my-run
```

Why sample from the base model instead of writing synthetic replies by hand or with another LLM:
- Both the `<|thinking|>` blocks and the visible replies stay **on-policy** for `Inkling-2-Mini`, so you don't pull its tone or reasoning style off-manifold on non-coding turns.
- Some scenarios (`planning`, `ambiguous`, `chat_then_task`) end with the user saying `"Okay, go ahead: start by showing me the repo layout"`, where a tool call **is** accepted and ends the row — teaching the boundary between talking and acting rather than a blanket tool aversion.

With the 132-row conversational slice included, `Tess-4.5-26B-A3B` improved plain-text greetings from **8/12 (base) → 11/12**, scored **12/12** on no-tool conceptual questions, **12/12** on actionable coding tasks, and had **0** `<think>` tag leaks.

## Fix 2: Probe Base First, Then Every Checkpoint (`probe.py`)

Always establish a baseline on `thinkingmachines/Inkling-2-Mini` with your exact dataset's system prompt and tools before judging checkpoints:

```bash
# 1. Baseline on base Inkling-2-Mini
python scripts/probe.py --dataset data/datasets/my-run --model thinkingmachines/Inkling-2-Mini -n 8 --allow 3

# 2. Probe saved Tinker checkpoints
python scripts/probe.py --dataset data/datasets/my-run \
  --model tinker://<run-id>:train:0/sampler_weights/final -n 8 --allow 1

# 3. Probe a local llama-server / vLLM / SGLang endpoint
python scripts/probe.py --dataset data/datasets/my-run \
  --model Tess-4.5-26B-A3B-NVFP4 --base-url http://127.0.0.1:8787/v1 --api-key-env NONE -n 8 --allow 1
```

**Important `llama-server` detail:** `probe.py` always sends `"tools": tools` in `/v1/chat/completions`. If you curl `llama-server` manually with an agentic system prompt and omit `tools`, any tool call the model emits is silently dropped by `llama-server`, returning empty `content`.
