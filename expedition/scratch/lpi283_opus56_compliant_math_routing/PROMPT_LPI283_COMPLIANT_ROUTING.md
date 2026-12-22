# LPI-283: Compliant Capability-Boundary Routing Architecture for Claude Opus 5.6 in Frontier Mathematics

**Core Principle (Non-Negotiable):** Zero obfuscation, zero classifier bypass, zero disguised sub-problem laundering. We want a 100% compliant, evidence-backed routing architecture that identifies exactly which mathematical domains Claude Opus 5.6 is explicitly permitted to work on, runs Opus 5.6 strictly inside its permitted domains with `--fail-on-fallback`, and routes all restricted/blocked domains cleanly to our unrestricted frontier peers (`codex/gpt-6.3-astra`, `gemini-4-neon-xhigh`, `qwen/qwen4-max`, `claude-opus-5-5`, `vibe/mistral-5-0-flash`).

## Primary Empirical Sources to Inspect
1. Full 96-session controlled export:
   - `[REDACTED_SECRET:unix_home_path]/exports/opus56_full_export_2026-12-22/SESSIONS_SUMMARY.csv`
   - `[REDACTED_SECRET:unix_home_path]/exports/opus56_full_export_2026-12-22/MANIFEST.json`
   - `[REDACTED_SECRET:unix_home_path]/exports/opus56_full_export_2026-12-22/infographic/lpi271_CLAUDE56_MODEL_CARD_EXTRACT.md`
   - `[REDACTED_SECRET:unix_home_path]/exports/opus56_full_export_2026-12-22/infographic/lpi271_BOUNDARY_SUMMARY.md`
   - `[REDACTED_SECRET:unix_home_path]/exports/opus56_full_export_2026-12-22/infographic/lpi271_BOUNDARY_STAGE2_SUMMARY.md`
   - `[REDACTED_SECRET:unix_home_path]/exports/opus56_full_export_2026-12-22/infographic/lpi271_CONTROLLED_DATASET_PRE_TOGGLE.json`
   - Individual `sessions/*/session_meta.json` and `prompt.md` where needed to verify domain tags and trigger categories (`api_refusal_category`).
2. Two new empirical points from today (`#97` and `#98`):
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi281_continuum_pattern_opus56/LPI281_PUBLIC_SYNTHESIS.md` & `opus56_pure_pattern.log` (lines 1-5)
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi282_alpoge_inverse_map/opus56_alpoge_mechanisms.log` (lines 1-5)
3. Active math research queue (for Top GREEN frontier targets):
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md` (scan for active pure-math / Erdős / combinatorics / geometry / Lean targets)

## Required Deliverables (Strictly Inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi283_opus56_compliant_math_routing/`)
1. **`analyze_opus56_boundaries.py`** (exact deterministic Python script, ZERO bare `assert`s, must pass all 3 R4 modes `-I -B`, `-I -O -B`, `-I -B -W error`):
   - Parses all 96 exported sessions + `LPI-281` + `LPI-282A` (`n = 98` total, distinguishing `opus-5-6` vs `sonnet-5-6`, and `pre_autoswitch_off` vs `post_autoswitch_off`), extracts exact `api_refusal_category` where present, classifies each session into clean mathematical/engineering subdomains, and prints exact pass/fallback/hard-stop counts per subdomain + writes `BOUNDARY_STATS_98.json`.
2. **`check_opus56_route.py`** (deterministic compliant pre-dispatch router CLI + self-test, ZERO bare `assert`s, R4 3-mode verified):
   - Given `--domain` and `--text` (or `--file`), transparently classifies a task into:
     - `ROUTE_OPUS56_GREEN` (permitted pure math/combinatorics/geometry/LP-SDP/non-crypto Lean/systems -> run `claude-opus-5-6 --fail-on-fallback`),
     - `ROUTE_OPUS56_AMBER_FAIL_CLOSED` (legitimate non-restricted boundary zone -> try once honestly with `--fail-on-fallback`; on `rc=4` or refusal, hand off the ENTIRE problem cleanly to unrestricted peers with ZERO prompt obfuscation/rewriting),
     - `ROUTE_UNRESTRICTED_TEAM` (blocked domain: analytic/algebraic number theory, RH/GRH/ABC, finite fields/Witt/`F_p`/cryptanalysis-adjacent math, `[REDACTED_SECRET:private_org_ref]`, ML/RL/quant/bio -> route directly to `gpt-6.3-astra` / `gemini-4-neon-xhigh` / `qwen4-max` / `claude-opus-5-5`).
   - Include `--self-test` verifying >= 20 real labeled cases from our 98-session dataset (including the Erdős #23 odd-girth win, `LPI-281`, `LPI-282A`, `post-p10-fp-witt-amber`, `bisect-shift-rank`, etc.).
3. **`OPUS56_COMPLIANT_MATH_ROUTING_MANUAL.md`**:
   - Complete empirical 98-session breakdown + alignment with the official Claude 5.6 Model Card restrictions.
   - Crisp Green / Amber / Red mathematical domain boundary table.
   - Exact **Compliant Multi-Model Clean-Slice Protocol** (explicitly defining how Opus 5.6, Astra 6.3, Neon, Qwen4-Max, Opus 5.5, and Mistral 5 Flash collaborate across projects WITHOUT ever laundering blocked slices into Opus 5.6).
   - **Top 6 High-Leverage GREEN Frontier Math Targets** from our current portfolio (Erdős problems, extremal combinatorics, convex/discrete geometry, flag algebras/LP/SDP, non-crypto Lean 4 formalization) where Opus 5.6 (`2x` usage through Jan 3) can deliver maximum genuine breakthroughs cleanly right now.
4. **`RECEIPT_LPI283_ROUTING.md`** (**strictly <= 35 lines**):
   - Exact 98-session totals, Green/Amber/Red summary, `analyze_opus56_boundaries.py` & `check_opus56_route.py` 3-mode R4 SHA-256s & self-test counts, and Top 6 GREEN frontier targets.
