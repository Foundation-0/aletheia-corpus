# Data Rules and Hyperparameters (`Inkling-2-Mini`)

## Five Non-Negotiable Data Rules

1. **Declare your full tool set on every row.** In an early experiment without tool definitions on every row, tool-calling benchmarks dropped sharply (`128/150 → 100/150`). `prepare_dataset.py` rejects tool-less rows unless `--allow-no-tools` is passed; use `--tools-file` to attach your agent's tool registry to plain-chat rows.
2. **Real thinking on every assistant turn, carrying loss weight.** Inkling 2 Mini reasons inside `<|thinking|>...<|/thinking|>` before acting or replying. Turns without thinking teach the model to skip reasoning; empty `<|thinking|><|/thinking|>` blocks are worse. `TrainOnWhat.ALL_ASSISTANT_MESSAGES` puts loss weight `1` on both thinking and visible text/tool calls across every assistant turn in the window.
   - If your source transcripts lack reasoning traces, generate grounded first-person reasoning for each step with a strong open-weights model (e.g. Kimi or DeepSeek — frontier proprietary APIs often refuse reasoning-trace synthesis).
   - Avoid leaving literal `<think>` or `</think>` strings inside visible `text` parts (`inkling2.py` flags `literal_think_tag_in_visible_text` in the dataset report warnings so you can distinguish legitimate code discussions of `<think>` from unparsed traces).
3. **Train with the exact system prompt you serve with — and randomize paths per session.** Never replace usernames/paths with a single constant like `[REDACTED_SECRET:unix_home_path]/project` across thousands of turns. Large LoRAs treat constants as facts about the world and confabulate `[REDACTED_SECRET:unix_home_path]` at inference. Randomize usernames, hostnames, and directory names **consistently within each session, freshly across sessions**.
4. **Add a self-distilled conversational slice (~10% of rows).** Real coding transcripts open with a tool call ~99% of the time. Without plain-text greetings, capability questions, and "don't touch files yet" planning turns in the base model's own voice, the fine-tune calls `Bash` or `ls` on `"Hey there!"` (see [behaviour.md](behaviour.md)).
5. **Render and budget with `H200kBaseChatTokenizer` (`65,536` max).** Datasets chunked to 64K with Qwen or `o200k` tokenizers often spill to 66K–75K under `h200k_base`. Always let `prepare_dataset.py` measure every row through `scripts/inkling2.py`.

## Group-Aware Train / Validation Split

`prepare_dataset.py` hashes `f"{seed}:{group}"` to place **all windows of a session** on the same side of the split (`train_val_group_overlap == []`). If you slice long transcripts into multiple ≤64K windows, set `"group"` to the session ID on every window so the held-out NLL isn't cheated by shared prefixes.

## Verified Hyperparameters (`Tess-4.5-26B-A3B` Reference Run)

`tinker_cookbook.hyperparam_utils.get_lr` raises `NotImplementedError` for Inkling 2 models; set `--lr` explicitly:

| Setting | Value | Notes |
| --- | --- | --- |
| Base model | `thinkingmachines/Inkling-2-Mini` | 65,536 train cap; native 1M sample window |
| Adapter preset | `--adapter release` | `lora_rank=32`, `train_attn=True`, `train_mlp=False`, `train_unembed=True` (`lora_alpha=32`, scaling `1.0`) |
| Learning rate | `1e-4` | Linear decay to `0` over `1` epoch |
| Optimizer | Adam (`0.9, 0.95, 1e-8`) | Cookbook supervised default |
| Batch size | `8` rows | ~350K tokens/step on long agent windows (`135` steps for `1,073` train rows / `46.9M` tokens) |
| Effort | `0.9` (`high`) | Rendered into every row's system prefix |
| Checkpoints | `--save-every 20 --eval-every 10` | Saves steps `20, 40, 60, 80, 100, 120, final` |
| Total training cost | **`$35.17`** | `46.90M` tokens × `$0.75 / M` |

### What a Healthy Curve Looks Like

On `Tess-4.5-26B-A3B` (`1,073` train rows / `46.9M` tokens, `57` held-out validation sessions / `896,811` loss tokens):
- Trainer `test/nll` fell smoothly and monotonically at every evaluation point: **`0.8744` (step 0) → `0.8082` (final, step 135)**.
- Exact token-weighted held-out validation NLL improved from **`0.7920` (base) → `0.7378` (final, `-0.0542` NLL)**.
- One epoch is enough when rows are dense multi-turn trajectories (`10–30` assistant turns per row). Probe behaviour at checkpoints `000040`, `000080`, `000120`, and `final` rather than blindly training extra epochs.

## Checkpoint Hygiene on Tinker

Intermediate training checkpoints (`weights/000020` … `weights/000120` + `sampler_weights/*`) add up to several gigabytes per run. Once you have probed your checkpoints,verified `final` (or your chosen step), and downloaded the `99.5 MB` PEFT adapter locally, delete unused intermediate checkpoints with `tinker checkpoint delete <path>` so storage stays tidy.
