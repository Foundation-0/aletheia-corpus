# Brief: `run-halo-coentry2` — Live HALO Co-Entry #2 (`Muse-Glimmer-30B`) on Modal H200 `ahraz-arifuddin` (`<=$13.62` Cap)

Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/shipper.md` first (keep context `<350K`, `<=120L` slices, `PYTHONDONTWRITEBYTECODE=1`, ZERO local weights/GPU).

## Authorization & Hard Safety Rules
- PI explicitly approved and greenlit HALO Co-Entry #2 (`Muse-Glimmer-30B`, `$13.62` cap of `$212` Modal `ahraz-arifuddin` balance, deadline `2026-12-13`).
- Flagship #1 (`Gemma-4-31B-it`, `#6682`, `scratch/LIVE_HALO_FLAGSHIP_V5_RECEIPT.md` `248e9b41`) just PASSED `smoke-1h` + `flagship1-8h` (`256/256` GRPO steps, `+0.395` nat margin improvement, `$1.3854` total Modal spend, `0` running apps).
- **STRICT GUARDRAILS:**
  - Use Modal profile **`ahraz-arifuddin` ONLY** — NEVER touch or bill `mlabs`! Verify `0` running apps on BOTH `ahraz-arifuddin` and `mlabs` before start AND after teardown!
  - **NEVER touch, push to, comment on, or merge `wc-showcase#1`!**
  - **NEVER print, echo, or log ANY secrets** (White Circle API key, Modal tokens, HF tokens, `chabi/*`).
  - **DO NOT download weights locally** (all model weights & checkpoints stay strictly on Modal volumes `loom-hf-cache` / `wc-opti-cache` / `wc-spec-scale-cache`).

## Execution Steps
1. **Pre-Flight Check (`$0`):**
   - Confirm clean git HEADs: `wc-opti @ ad9f2dd1`, `wc-spec @ 7eb8eabf`, `wc-showcase#1 @ c027fc8a` untouched (`git status --short` clean).
   - Inspect `wc-opti` / `wc-spec` launcher flags (`<=120L` slices) for Co-Entry #2 (`coentry2-3h`, `Muse-Glimmer-30B`) and run `--dry-run` first to confirm exact command, Modal profile (`ahraz-arifuddin`), exact `$13.62` budget cap, and exact `wc-opti-cache` output path (confirming `TMPDIR=/tmp`, `dataset_num_proc: 1`, and separate `run_meta_dir` / `halo_output_dir` fixes from `ad9f2dd1` apply cleanly to `coentry2-3h` too!).
   - If a dry-run reveals any config bug (e.g., missing `coentry2-3h` fix or wrong model ID/volume mount), **STOP before spending** and report exact root cause to `@coordinator` (do NOT blindly patch & spend without audit!).
2. **Live Modal H200 Execution (`<=$13.62` Modal Cap):**
   - If a lightweight smoke stage exists for Co-Entry #2, run it first; otherwise launch `coentry2-3h` cleanly on Modal H200 (`ahraz-arifuddin`, bounded timeout, watchdog enabled).
   - Capture live training metrics (`steps`, `loss`, `pos_logp`, `neg_uncl`, margin delta, `pos_pg`, `neg_pg`, White Circle P441 status/latency, saved checkpoint path & MiB on Modal volume, exact Modal USD spend & White Circle API spend).
3. **Mandatory Teardown & Eval-Readiness Check:**
   - Verify **`0` running apps** on BOTH `ahraz-arifuddin` AND `mlabs`.
   - Verify all repos remain `dirty=0` and `wc-showcase#1` untouched.
   - Read-only inspect `wc-opti` / `wc-spec` for any existing base-vs-tuned evaluation harness (`checkpoint-256` for `Gemma-4-31B-it` + new Co-Entry #2 checkpoint against live White Circle `OrthTriad` 3 policies) and summarize readiness in 3–5 lines in the receipt (do NOT launch extra eval spend yet!).
4. **Receipt & Final Turn (`SOP-17`):**
   - Save logs under `$HOME/Projects/expedition/scratch/live_halo_coentry2/` (`0` secrets) and write `$HOME/Projects/expedition/scratch/LIVE_HALO_COENTRY2_RECEIPT.md` + append to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
   - Run `audit-check` on the receipt/logs.
   - Post `<=8L / <=1,500 B` `[done]` message to `@coordinator` + `swarm_wait` in the same final turn.
