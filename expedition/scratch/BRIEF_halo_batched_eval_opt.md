# Brief: HALO Batched H200 Eval Harness + `stop_reason` Truncation Gate + Modal->HF Private LoRA Publisher (`$0` Local)

## Context
Both HALO checkpoints are now live on Modal volume `wc-opti-cache` (`0` running Modal apps, `wc-opti @ 14df69e7` free):
1. Flagship #1 (`Gemma-4-31B-it`): `wc-opti-cache:/orthtriad_runs/flagship1-8h_out_20261205T140305Z_f4ddb00a/checkpoint-256` (`467.1 MiB`, `+0.395` nat)
2. Co-Entry #2 (`Muse-Glimmer-30B`): `wc-opti-cache:/orthtriad_runs/coentry2-3h_out_20261205T160200Z_4e0b88c8/checkpoint-96` (`383.5 MiB`, `+0.475` nat)

Stage A canary (`#6740`) proved that `bs=1` sequential `generate(max_new_tokens=256)` with default thinking enabled hit `795.3s > 792s` (`ERR_MODAL_WALLCLOCK_CAP_EXCEEDED`) on 32 generations. On H200 (`141 GiB` VRAM), 31B BF16 leaves `~79 GiB` free VRAM for batched generation!

## Objective (`$0` Spend — Code + Tests ONLY, ZERO Live Modal/WC/HF Calls!)
Upgrade `Foundation-0/wc-opti` (`feat/orthtriad-qsi-gate-p441`, NEVER touch `wc-showcase#1` or commit any `halo-private` files!) with:

1. **Official Competition Template Alignment & `stop_reason` Gate (Exact Transfer from `ahrazzle/soko` `mcproof-holdout-cap`):**
   - Inspect local `[REDACTED_SECRET:unix_home_path]/Projects/halo-private` (READ-ONLY! Never modify or copy third-party files into `wc-opti`!) to verify the EXACT official HALO inference settings (`reasoning_effort`, `enable_thinking`, `max_new_tokens`, chat template params, `submission.yaml` schema) for BOTH `Gemma-4-31B-it` and `Muse-Glimmer-30B`.
   - Support explicit `--eval-batch-size` (default `16`, validated `1..64`), `--reasoning-effort` / `--enable-thinking` matching official HALO defaults (and explicitly recorded in the verdict JSON so nothing is hidden!), and **`stop_reason` / `truncated_count` / `truncation_rate`** telemetry on EVERY generated completion (comparing `len(generated_ids) >= max_new_tokens` and absence of EOS token) — catching gold-cap truncation failure modes explicitly!
2. **Batched Left-Padded GPU Generation in `_generate_base_and_lora_completions_gpu`:**
   - Implement clean left-padded batched `generate()` (`padding=True`, `padding_side="left"`, explicit `attention_mask`, deterministic greedy `do_sample=False`, preserving exact per-sample prompt slicing `outputs[:, input_len:]` and verifying `pad_token_id` is safely set without mutating EOS semantics).
   - Ensure Base vs LoRA comparison uses identical batching, identical prompts, identical template flags, and exact `torch.cuda.empty_cache()` hygiene (`enable_adapter_layers` / `disable_adapter_layers` or `with model.disable_adapter():`).
   - Add per-batch wallclock watchdog check inside the loop so any overrun still fails closed cleanly before Modal wallclock cap.
   - Verify expected speedup math (for `226` generations at `bs=16` -> `15` batches) and set realistic default `--max-modal-usd` bounds (`smoke`: `$1.50`, `full`: `$4.00` — easily enough once batched!).
3. **Modal-to-HF Private LoRA Uploader (`WEIGHTS=0` Locally, Honoring HALO Rules `#6739`):**
   - Official HALO cutoff is **`2026-12-10 22:59 UTC`**; per HALO rules, HF LoRA repos MUST stay **`private=True` while iterating** (and strip `trainer_state.json`, `optimizer*`, `scheduler*`, `rng_state*`, `global_step*`) until final pre-cutoff flip!
   - Add a clean, fail-closed Modal function + CLI entrypoint (e.g. `upload_lora_to_hf` with `--dry-run` default and explicit `--execute-upload`, `--private` default `True`!) that runs INSIDE Modal against `wc-opti-cache:<checkpoint_dir>`:
     - Strictly whitelists ONLY inference adapter artifacts (`adapter_config.json`, `adapter_model.safetensors`, tokenizer files if present — explicitly verifies `0` optimizer/trainer/rng files!).
     - Generates `SHA256SUMS`, `LICENSE` (full upstream Apache-2.0 text for both Gemma-4-31B-it and Muse-Glimmer-30B), `verification_receipt.json` (`0` internal IDs, `0` host paths), and an **`apros`-compliant** (`$HOME/.agents/skills/apros/SKILL.md` + `references/source-examples.md`) model card `README.md` (`base_model`, `library_name: peft`, honest RLVR metrics, `0` internal IDs `Track *`/`EXP-*`/`KG-*`/`SOP-*`/`AUDIT-*`/`#6xxx`!).
     - Uploads directly from Modal container to Hugging Face (`ahrazzle/<repo>`, `private=True` by default) via Modal secret / `HF_TOKEN` without ever writing a single weight byte to local disk!

## Mandatory Verification (`$0`, ZERO Live Cloud Calls!)
- Load `$HOME/.agents/skills/apros/SKILL.md` + `references/source-examples.md` before writing the HF LoRA card template.
- Add comprehensive unit tests covering:
  - Left-padded batched generation slicing (`bs=1`, `bs=3`, `bs=16`, uneven final batch, identical outputs vs `bs=1` on mock model!)
  - `stop_reason` / `truncated_count` exact accounting
  - Template parameter alignment (`enable_thinking` / `reasoning_effort` explicit recording)
  - Modal->HF uploader `--dry-run` strict whitelist (rejects `optimizer.pt`/`trainer_state.json`/`rng_state.pth`, verifies `private=True` default, `SHA256SUMS`, `0` internal IDs/host paths)
- Run `3x -I -B` full `unittest` suite -> `OK`, bit-exact deterministic; verify `0` `halo-private` files tracked in `wc-opti`, `WEIGHTS=0`, `PYCACHE=0`.
- Run single-path `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check <PATH> --safety-scan` on every touched script & receipt!
- Commit cleanly on `wc-opti` `feat/orthtriad-qsi-gate-p441` (DO NOT push yet until R11 blinded audit passes!) and write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/HALO_BATCHED_EVAL_OPT_RECEIPT.md`.

## Done Criteria
- In your FINAL turn, post `<=8L` / `<=1,500 B` `[done]` message (new `wc-opti` SHA, official `halo-private` template findings, test counts, receipt path + SHA-256) AND call `swarm_wait(since=<head>)` in the same turn.
