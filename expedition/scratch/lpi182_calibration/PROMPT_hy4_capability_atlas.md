# Build Independent Model Capability Atlas (Public Benchmarks + In-House Empirical Telemetry)

Build an honest, evidence-backed, independent capability profile for every active model in our multi-CLI research fleet — combining (A) live public benchmark evidence (explicitly tagging where brand-new models have no/partial public data!) and (B) our OWN in-house empirical production telemetry from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`.

## Fleet to Profile
1. **Frontier:** `codex/gpt-6.3-astra`, `claude/claude-fable-5-2`, `vibe/mistral-5-0-flash`, `claude/claude-opus-5-5`, `gemini-4-neon-xhigh`, `qwen/qwen4-max`, `hermes/amazon-ergo` (check exact slug in `data/model_pareto_db.json`)
2. **Mid-Tier:** `opencode/opencode-go/glm-5.3`, `hermes/tencent/hy4`, `codex/gpt-6.2-sol`, `claude/claude-sonnet-5-5`, `vibe/mistral-large-4-0`, `muse/muse-wonder-full-1.0`
3. **Fast / Light / Verifier:** `deepseek-v4.1-flash-1214` (across `opencode`, `hermes`, `commandcode`), `vibe/mistral-5-0-nano`, `opencode/opencode-go/glm-5.3-flash`, `codex/gpt-6.1-terra`, `muse/muse-ember-1.1`

## Exact Steps
1. **In-House Telemetry Mining (Zero Guessing — Read Real Disk Evidence):**
   - Read `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/data/model_pareto_db.json` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/CLI_PRICING_MASTER_MATRIX.md` (if present).
   - Scan our real run receipts & logs under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/`, `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi178_pingpong/`, `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_watch/`, and recent entries in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md` & `verification/reports/`.
   - Extract real quantitative metrics per model: task count, completion rate, timeout/turn-limit failure modes (`rc=3`, `rc=124`), Lean 4.36.0 theorems compiled & `leanchecker --fresh` pass rate, wall-clock speed, exact strengths (e.g. Pure-`Init` Lean formalization vs extremal constructions vs adversarial bug catching vs cross-domain synthesis vs fast `3× R4` staging), and known pitfalls/guardrails (`H4` non-RL restriction on Claude, etc.).
2. **Public Benchmark Survey (Honest Citation & Freshness Audit):**
   - If web search is available in your CLI, search for published 2026 benchmarks (FrontierMath, PutnamBench, MiniF2F/ProofNet, HLE, GPQA Diamond, SWE-bench Verified, LiveCodeBench, ARC-AGI-2) for the models above. Cite URLs/sources for every public number; NEVER invent or extrapolate numbers — explicitly mark `NO_PUBLIC_BENCHMARK_FOUND` where brand-new models lack published results (that directly justifies our in-house calibration harness!).
3. **Synthesize Deliverables:**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/MODEL_CAPABILITY_ATLAS.md`:
     - Clean comparison matrix (Domain × Model: Pure Math Frontier, Lean 4 Formalization, Adversarial Gap-Hunting, Physics/Geometry/Cross-Domain, Fast Verification/Staging, Speed/Quota Efficiency).
     - Concrete **Task-to-Model Assignment Playbook** (when to use each solo vs which Ping-Pong role: Scout / Leap / Adversary / Lean Prover / Fast Verifier).
     - Honest "Known Blind Spots & Models Needing In-House Calibration" table.
   - Write machine-readable `[REDACTED_SECRET:unix_home_path]/Projects/expedition/data/model_empirical_profiles.json` (valid JSON, schema ready for `scripts/benchmark_fleet_calibration.py` to merge in-house probe scores!).
   - Write a `<=15L` receipt at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi182_calibration/ATLAS_RECEIPT.md`.
