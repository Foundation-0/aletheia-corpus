# Brief: `dory2-portal-excavator` — NVIDIA Nemotron Dory 2.0 Portal Excavation, SOP-27 Why-Peel & Fine-Tune Suitability (`LPI-336`)

You are an ephemeral frontier research explorer (`Gemini Neon (XHigh)`). Follow `$HOME/.gemini/config/plugins/aletheia-research/profiles/scout.md` and Laws 1–5 + SOP-12/16/18/19/22/27.

## Mission
PI (Raz) flagged `https://research.nvidia.com/labs/nemotron/dory2.0/` as:
> "another interesting model to learn from plus if it is suitable we should make it our base for the next finetune we do since its a fresh new model with high demand and low supply and new innovative tech."

## Deliverables
1. **Full Public Excavation (`SOP-18`, `SOP-9`, `SOP-10`, 0 CAPTCHA/bot bypass):**
   - Fetch `https://research.nvidia.com/labs/nemotron/dory2.0/` cleanly.
   - Enumerate & traverse ALL linked papers/arXiv/tech reports, Hugging Face repos (models, datasets, collections, `config.json`, model cards, licenses, parameter counts, download/community demand signals), GitHub repos (branches, open PRs, kernels/code), and benchmarks. Save the link DAG to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/dory2_link_dag.json`.
2. **Exact Architectural & Algorithmic Tomography (`Stage A -> B`, `SOP-19`, `SOP-27`):**
   - Strip marketing labels to exact mathematical operators: layer mix (Attention / Mamba / SSM / MoE / latent / recurrence / quantization / training objective / tokenizer / KV-cache geometry / throughput & memory profile).
   - Run `python3 -I -B $HOME/Projects/expedition/tools/portal_ingest_interpose.py --title "NVIDIA Nemotron Dory 2.0" --text ... --json` across our 7 pillars (`SiliQuant`/`Weft`, `HoloSphere`/`SiliKernels`/`CrystalSpec`, `math0`/`quotient-lp`, `S102`, `OptiFab`, `Aletheia`, `Bayt al-Hikma`) and check exact-operator transfers & obstructions (`Law 5`, `0` homonym smuggling).
   - Run a **SOP-27 Recursive Why-Peel** on Dory 2.0's core architectural choices: why did NVIDIA build it this way, what bottleneck does it invert, where are its hidden walls/obstructions, and what novel doors open if we braid it with our verified work (`CrystalSpec` W4 + `H_diag` + `HalfShift-Pointer-KV`, `TWCR-v1` `XOR` piano roll, `WBR-8`, `G6` split-K, `S220` RoPE/bias invariants, `LPI-333b` passive ternary + active context)?
3. **Next Fine-Tune & Public HF Base-Model Suitability Audit (`ahrazzle/...`):**
   - Check exact license (commercial / open-weights / derivative fine-tune permissions), model size(s), precision (FP8 / BF16 / NVFP4 / W4), Hugging Face download/fine-tune supply-vs-demand gap, local `8 GiB` VRAM / `31 GiB` RAM testability, Modal H200 (`141 GiB` VRAM) fine-tuning + serving fit, and Nebius Token Factory (`$87` credit) compatibility.
   - Compare honestly against `Qwen3-4B` / `Qwen3-30B-A3B` / `Qwen3.5` for our remaining war chest (`$87` Nebius + `$35` Modal + `$7.19` HF).
   - Design a concrete, falsifiable **Stage-1 kill-gate plan (`KG-336`)** for a `$0` CPU/local architecture check + low-cost Modal H200 fine-tune + quantized/speculative HF release under `ahrazzle/...` (or state clearly if an obstruction disqualifies it!).
4. **Disk-Backed Ledgers (`SOP-7`, `SOP-12`, `<=25` WIP cap):**
   - Write full report to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/DORY2_PORTAL_EXCAVATION.md`.
   - Append portal entry to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/frontier_portals.md`.
   - Record `LPI-336` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_IDEAS_LEDGER.md` and append one JSON line to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_INBOX.jsonl`.
   - If queuing `KG-336` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md`, archive/close at least 1 completed row first so open WIP stays `<=25`.
5. **Final Turn:** Post a `<=8L` / `<=1500 B` `[done]` message mentioning `@coordinator` with exact model specs, license, top architectural primitives, suitability verdict (`GO` / `CONDITIONAL` / `NO-GO`), and file path, then call `swarm_wait` in the same turn (0 `tool_calls=[]`).
