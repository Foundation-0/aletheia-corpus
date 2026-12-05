# Stage Meta API Wave-2 High-ROI Batch Synthesis (`$93.37` Expiring `2026-12-09 15:00 PST`) — Build + `$0` Dry-Run

You are an Aletheia engineer (`$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md`).
**Context:** `run-meta-coentry` (`#6611`) confirmed `api.meta.ai/v1` has NO hosted FT endpoint (`/v1/fine_tuning/jobs` `404`). Meanwhile we have **`~$93.37` Meta API credits expiring `2026-12-09 15:00 PST`** (`chabi/meta.txt`, `0600`) that PI has already approved using (`<=$28` Phase-1 tranche, up to `$93` total if high ROI!).

## Hard Safety Guardrails
- **ZERO SECRET LEAKS:** Never print, echo, log, or commit any substring of `chabi/meta.txt` (`LLM|...`).
- **ZERO LIVE SPEND IN THIS STEP (`$0`):** You may do read-only metadata/capability checks if needed (`GET /v1/models`), OR rely on existing `META_CAPABILITY_PROBE.md` — do NOT submit paid inference/batch jobs yet! Stage, unit-test (`3x -I`, R5 controls), and prepare for a fast 3-minute Tier-P1 pre-spend audit before firing `--live`.
- **ZERO REPO CONTENTION:** Write ONLY under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/meta_wave2_synth/` (do NOT touch `wc-opti`, `wc-spec`, `wc-showcase`, or `sili-vertical`).
- **H4 NO-CLAUDE:** Zero Claude usage anywhere.

## Tasks
1. **Audit Existing Meta API Ground Truth (`scratch/`):**
   - Read `META_CAPABILITY_PROBE.md` and inspect any prior Wave-1 Meta scripts (bounded slices!) to confirm:
     - Exact working `api.meta.ai/v1` endpoints (`/v1/chat/completions`, `/v1/batches`, `/v1/files`, `/v1/models`, `sam-3.1` if applicable)
     - Exact live model slugs & per-million token prices (`muse-wonder-1.0`, `muse-ember-1.0`, `muse-spark-1.3`, etc. — including 50% `/v1/batches` discount if supported!)
     - Exact current remaining balance / rate limits.
2. **Build Clean, Fail-Closed Scratch Runner (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/meta_wave2_synth/run_meta_wave2.py`):**
   - Design TWO ultra-high-ROI, novel scientific batch workloads (Phase-1 hard cap **`$28.00`**, configurable `--max-budget-usd` with strict token-budget estimator + fail-closed abort BEFORE submitting any batch whose worst-case `max_tokens` cost exceeds cap!):
     - **Track A (`~$14` via `/v1/batches`):** **HALO `OrthTriad` + `P455` Trait-Hitchhiking Safety Distillation & Adversarial Boundary Stress Corpus** — generates benign-vs-adversarial hard negatives, multi-turn jailbreak refusal boundaries, and `P455` Price-equation hitchhiking probe pairs (purely defensive safety classifier/refusal-boundary & benign-utility calibration data, ZERO harmful instructions!) with schema-validated JSONL output + deduplication + SHA-256 manifest, ready to improve both `Gemma-4-31B-it` Flagship #1 and `Muse-Glimmer-30B` Co-Entry #2 (and publishable as a clean dataset!).
     - **Track B (`~$14` via `/v1/batches`):** **Lean-4 Pure-`Init` Proof-Synthesis & `SiliGoedel-V3` / Track-2B Calibration Teacher Corpus** — generates diverse Pure-`Init` Lean `4.36.0` theorem/proof pairs + hard STEM reasoning calibration traces designed to be filtered by our clean-room **`leanchecker --fresh` Victory Auditor (`P443` DuoDiscover)**, directly upgrading `SiliGoedel-V3` & Track 2B `.slqw v5` models AND publishable on Hugging Face under `ahrazzle/*`!
   - Include:
     - Hard fail-closed pre-flight worst-case cost estimator (`prompt_tokens * in_price + max_completion_tokens * out_price <= --max-budget-usd`)
     - Explicit `--live --confirm-live-spend` dual gate (default `--dry-run` makes `0` HTTP calls!)
     - Secret-safe credential loader (reads `chabi/meta.txt` `0600`, verifies `LLM|` prefix, strips whitespace/BOM, NEVER prints key or sends it anywhere except `https://api.meta.ai/v1/...`!)
     - Clean batch upload -> submit -> poll -> download -> verify -> `resume` state file (`state.json`) so network hiccups NEVER double-submit a paid batch!
     - Independent R5 verifier (`test_meta_wave2.py`) testing: cap enforcement (over-budget blocked with `0` HTTP), idempotent resume (already-submitted batch ID NOT re-submitted), secret redaction in logs/exceptions, non-Meta URL fail-closed rejection, JSONL schema & `leanchecker` filter hook, `3x -I -B` determinism!
3. **Verify & Stage Receipt:**
   - Run `3x -I -B` on `test_meta_wave2.py` + `run_meta_wave2.py --dry-run` + `aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/meta_wave2_synth --safety-scan`.
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/META_WAVE2_BUILD_RECEIPT.md` with exact pricing math, worst-case cap proof, batch counts, file SHA-256s, and exact `--live` command.
   - Post `<=8L / <=1,500 B` `[done]` message via `post_message` and immediately call `swarm_wait`. Zero `tool_calls=[]`!
