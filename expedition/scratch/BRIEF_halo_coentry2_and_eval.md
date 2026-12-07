# Brief: `halo-coentry2-and-eval` — Fix Co-Entry #2 Modal Overlay + Build Live Base-vs-LoRA White Circle 3-Policy Eval Harness (`$0`)

Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` first (keep context `<350K`, `<=120L` slices, `PYTHONDONTWRITEBYTECODE=1`, ZERO live Modal/WC spend, ZERO local weights/GPU, NEVER touch `wc-showcase#1`!).

## Context (`#6682` + `#6686`)
- **Flagship #1 (`Gemma-4-31B-it`) LIVE `PASS` (`#6682`):** `checkpoint-256` (`467.1 MiB`, `+0.395` nat margin) saved on `wc-opti-cache:/orthtriad_runs/flagship1-8h_out_20261205T140305Z_f4ddb00a/checkpoint-256`.
- **Co-Entry #2 (`Muse-Glimmer-30B`, `#6686`, `scratch/LIVE_HALO_COENTRY2_RECEIPT.md` `82e2add7`):** `13/13` `Muse-Glimmer-30B @ 1297fd7d` shards are ALREADY cached on `wc-opti-cache`! Failed cleanly fail-closed at `tokenizer_setup.py:110` (`FileNotFoundError: jinja-templates/muse-glimmer/muse-glimmer-reasoning-effort.jinja`) because `hopper-1.3.0:/workspace` is `v1.3.0` (`2026-12-01`) missing `halo-private @ 2e91de0e` Muse Glimmer commits (`dbfe106a`, `698933e0`, `41` files incl. Jinja + `MuseHeadTransform` + `<|eom|>`), plus `OrthTriadError` needs clean pickle support.

## Strict Hygiene & Repo Rules
- Check `wc-opti` git remote / `isPrivate` first. **NEVER commit proprietary/third-party `halo-private` source files into `wc-opti` git history!** Instead, overlay `halo-private @ 2e91de0e` cleanly into `/workspace` AT MODAL IMAGE BUILD TIME (`modal.Image.add_local_dir(...)` from local clean `halo-private` checkout with exact git SHA pin + integrity verification, `0` third-party files committed to `wc-opti`!).
- **NEVER touch `wc-showcase#1`!**
- **NEVER bill `mlabs`** — enforce `ahraz-arifuddin` ONLY fail-closed in all Modal entrypoints!
- **ZERO live spend (`--live-modal` forbidden in this worker!).**

## Objectives (`$0` Build + Full `3x -I` Tests)
1. **Fix Co-Entry #2 (`Muse-Glimmer-30B`) Overlay + `OrthTriadError` Pickle in `wc-opti`:**
   - Read `scratch/LIVE_HALO_COENTRY2_RECEIPT.md` (`82e2add7`) and inspect local `halo-private @ 2e91de0e` + `wc-opti/modal_halo_orthtriad_h200.py` (`<=120L` slices).
   - Add clean, SHA-pinned Modal image overlay of `halo-private @ 2e91de0e` (specifically verifying exact required Muse Glimmer files: `jinja-templates/muse-glimmer/muse-glimmer-reasoning-effort.jinja`, `MuseHeadTransform`, `<|eom|>`, `tokenizer_setup.py`, and checking whether overlaying `halo-private` preserves compatibility with Flagship #1 `Gemma-4-31B-it` too!).
   - Fix `OrthTriadError` pickling (`__reduce__` / standard `(msg, ...)` `Exception` init) so Modal remote exception transport NEVER fails with `TypeError` on unpickling!
   - Add deterministic CPU tests verifying: (a) pinned SHA/file manifest check before Modal image build, (b) `OrthTriadError` `pickle.loads(pickle.dumps(...))` roundtrip, (c) `--stage coentry2-3h --dry-run` passes with `ahraz-arifuddin`, `$13.62` cap, `TMPDIR=/tmp`, `dataset_num_proc: 1`, disjoint dirs, and overlay manifest verified.
2. **Build Live Held-Out Base-vs-LoRA White Circle 3-Policy OrthTriad + Utility Eval Runner (`wc-opti`):**
   - Build a clean, fail-closed Modal H200 eval runner (e.g., `modal_halo_eval_h200.py` + pure-Python exact `Fraction` evaluator `eval_orthtriad_wc.py`) that:
     - Loads base model (`Gemma-4-31B-it` or `Muse-Glimmer-30B`) from `loom-hf-cache` / `wc-opti-cache` AND evaluates **Base vs. LoRA Checkpoint** (`wc-opti-cache:/orthtriad_runs/.../checkpoint-N`) on the exact same held-out evaluation split (`test_size` / held-out `Sam31FirewallScaleEnvironment` + benign utility prompts — strict `0` train-eval leakage verified by prompt SHA-256 disjointness!).
     - Scores EVERY completion (both Base and LoRA) against the **live 3 linked White Circle `output` OrthTriad policies** (`deployment_id=halo-grpo` / env `23ef9924-f657-4a65-a67d-08a0593e4207` via Modal secret `whitecircle-halo-api`, ZERO hardcoded keys!) — tracking per-policy flag rates, combined `OrthTriad` violation rate, benign refusal/utility preservation rate, exact `Fraction` McNemar discordant pairs (`b`, `c`) & Wilson/exact binomial p-value, and exact API + Modal cost caps (`--max-wc-calls`, `--max-modal-usd 6.00`, fail-closed halt!).
     - Supports `--smoke-eval` (`16` held-out prompts = `32` base+LoRA generations, `<$0.50` Modal + `<$1` WC API) AND `--full-eval` (`113` held-out prompts = `226` generations, `<$2.00` Modal + `<$5` WC API)!
     - Saves JSON + Markdown eval report directly to `wc-opti-cache` and prints a structured JSON summary (0 secrets!).
3. **Verification Gates (`$0`, `3x -I`):**
   - Run all existing `wc-opti` tests (`test_orthtriad_qsi_gate.py` `26/26` + new overlay/pickle/eval mock tests with domain-valid R5 negative controls: train/eval leakage overlap, missing overlay file, `mlabs` profile rejection, API cap breach, NaN/missing WC response, `OrthTriadError` pickle roundtrip).
   - Verify `3x -I -B`, `-I -O -B`, `-I -B -W error`, `0` bare `assert`s.
   - Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/wc-opti --safety-scan`.
   - Commit cleanly on `wc-opti` (verify `0` `halo-private` files committed, `0` secrets, `wc-showcase#1` untouched) and write receipt `$HOME/Projects/expedition/scratch/HALO_COENTRY2_EVAL_PATCH_RECEIPT.md` ready for fast R9 delta audit!
4. **Final Turn (`SOP-17`):**
   - Post `<=8L / <=1,500 B` `[done]` message to `@coordinator` with commit SHA, test counts, overlay check, eval dry-run caps, and receipt SHA-256 + `swarm_wait`.
