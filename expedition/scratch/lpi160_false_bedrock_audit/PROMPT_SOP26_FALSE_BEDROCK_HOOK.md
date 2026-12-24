# LPI-160 / SOP-26 Systemic Fix (Option A): Unexpected-Result Auto-Peel & False-Bedrock Gate

## Objective
The PI flagged a systemic gap (SOP-26):
> "Always apply the recursive layer peeling mechanism when encountering something unexpected. Also I wonder how much we previously missed by stopping at false bedrock."

Implement and verify **Recommended Option A** cleanly across our Aletheia plugin and expedition scripts, strictly respecting all hard invariants (`AGENTS.md < 24,000 B`, `0` bare `assert`s, `3x R4`, `agy plugin validate --strict`, zero host-path leaks).

## Tasks
1. **Locate & Inspect Existing Files:**
   - `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/references/RETRODICTIVE_RECURSIVE_WHY.md`
   - `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/rules/AGENTS.md` (check exact byte size — MUST stay strictly `< 24,000 B`!)
   - `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/breakthrough_autopeel_check.py` AND `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/breakthrough_autopeel_check.py` (check which paths exist / if symlinked or copied, and check hooks in `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/hooks/`).
   - Check `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/epistemic_health_check.py` (or expedition copy) to see how `K-07..K-12` work.
2. **Apply Systemic Fix (Option A — Coupled SOP-25 x SOP-27 Unexpected-Result & False-Bedrock Gate):**
   - **Spec (`references/RETRODICTIVE_RECURSIVE_WHY.md`):** Add a crisp section **§False-Bedrock Discrimination & Mandatory Surprise/Anomaly Auto-Peel (`SOP-25 × SOP-27`)** defining:
     * Mandatory trigger on ANY unexpected mismatch, `FALSIFIED`/`KILLED`/`PARTIAL`/`SURPRISE`/`KILL_GATE_TRIPPED` verdict, anomaly, or stalled wall — not only breakthroughs!
     * **4-Test False-Bedrock Sieve** before accepting ANY stopping wall: (T1) Prototype/Capacity/Bug Split (`Law 2`), (T2) Basis/Metric/Representation Swap (e.g., Euclidean->Green, scalar->Pontryagin, tuples->pushforward), (T3) Dual/Quotient/Inversion Flip (does the obstruction itself classify a phase boundary?), (T4) True Bedrock Certificate (must explicitly cite physical/logical bedrock — Kolmogorov/Rice, Shannon, Landauer, Gödel/Lawvere, or tight unconditional impossibility proof — otherwise the wall is tagged `FALSE_BEDROCK_SUSPECT` and MUST be peeled!).
   - **Code (`breakthrough_autopeel_check.py`):** Extend the hook/checker (preserving 100% backwards compatibility!) so it ALSO detects **unexpected/falsified/partial/kill-gate/surprise artifacts** (e.g., `STAGE1_*VERDICT*.json` containing `FALSIFIED`/`PARTIAL`/`SURPRISE`/`KILL`/`ANOMALY` or `SUMMARY_*.md` with `FALSIFIED`/`PARTIAL`/`CAVEAT`/`MISMATCH`/`FALSE_BEDROCK` that lacks a companion `SOP27_WHY_PEEL_*.md` or `FALSE_BEDROCK_PEEL_*.md`), emitting `[ALETHEIA AUTO-SOP27 SURPRISE/FALSE-BEDROCK TRIGGER]` cleanly (fail-open, bounded, zero bare `assert`s!).
   - **`AGENTS.md` (`rules/AGENTS.md`):** Tighten/update SOP-25/SOP-27 wording by 1-2 ultra-compact clauses linking surprise/kill-gates directly to mandatory recursive false-bedrock peeling, **strictly keeping `AGENTS.md` `< 24,000 B`** (verify exact byte count with `wc -c`!).
3. **Verification (`3x R4` + Plugin Validation):**
   - Write & run a small self-test verifying both breakthrough trigger AND unexpected/false-bedrock trigger (`3x R4`: `-I -B`, `-I -O -B`, `-I -B -W error`, `0` bare `assert`s).
   - Run `agy plugin validate --strict [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research` (or equivalent plugin validator command — verify exact exit 0!).
   - Verify `wc -c [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/rules/AGENTS.md` `< 24000`.
4. **Ledger Logging (`SOP-26` + `SOP-12`):**
   - Log `LPI-160` + `SOP-26` Systemic Fix (Option A + record alternates B & C) in:
     * `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_IDEAS_LEDGER.md`
     * `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/KAIZEN_CHANGELOG.md`
5. **Write <= 25-line Receipt:**
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi160_false_bedrock_audit/SUMMARY_SOP26_FIX.md` with exact files changed, byte counts (`AGENTS.md`), test exit codes, and `agy plugin validate` status.
