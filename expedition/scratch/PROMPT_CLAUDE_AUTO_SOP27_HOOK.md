# Task: Implement Automated SOP-27 Why/Layer-Peeling Trigger in Aletheia (`LPI-108`)

ALETHEIA-SCOPE: systems

**Scope:** Systems/plugin engineering (`0` `lake build`s). Implement a real, deterministic, fail-open, zero-spam automated SOP-27 Why-Peel & 5-Lens Neighbor Excavation trigger inside `$HOME/.gemini/config/plugins/aletheia-research/` so every newly landed `N1`/`N2`/`B2+` breakthrough automatically fires a Why-Peel prompt without the PI having to ask.

## 1. Inspect Existing Hook & Script Patterns First (Read Before Editing)
- `$HOME/.gemini/config/plugins/aletheia-research/hooks.json`
- `$HOME/.gemini/config/plugins/aletheia-research/hooks/frontier_routing_pre.py` (or `scripts/sop12_guard.py`) — match exact JSON stdin/stdout hook schema, fail-open error handling, and `aletheia` hook conventions!
- `$HOME/.gemini/config/plugins/aletheia-research/scripts/epistemic_health_check.py` (to see check naming `K-07..K-14` and how to add `K-15` cleanly).
- `$HOME/.gemini/config/plugins/aletheia-research/references/RETRODICTIVE_RECURSIVE_WHY.md`
- `$HOME/.gemini/config/plugins/aletheia-research/references/BREAKTHROUGH_CASCADE_PROTOCOL.md`
- **CRITICAL CONSTRAINT:** Do NOT exceed `24,000 B` on `AGENTS.md` or `SKILL.md` (`AGENTS.md` is currently `23,838 B` — leave `AGENTS.md` untouched or stay strictly `<24,000 B`!). Put SOP documentation updates inside `references/`.

## 2. Build Three Clean, Deterministic Components (`0` Bare `assert`s, `3x -I` Clean, `0` `/home/` Hardcoded Paths)
1. **`$HOME/.gemini/config/plugins/aletheia-research/scripts/breakthrough_autopeel_check.py`** (stdlib Python 3, executable `chmod +x`):
   - Scans a configurable root (default `Path.home() / "Projects/expedition/scratch"`) for recent breakthrough receipts/certs/reports (`*_receipt.txt`, `*_CERT.json`, `*_REPORT.md`, `FULL_PAPER_DOSSIER.md` modified within `--lookback-hours`, default `72`) whose content contains breakthrough markers:
     - `VERDICT=N1` or `VERDICT=N2` or `N1 exact` or `N1 candidate` or `PROMOTE_TO_STAGE2` or `STATUS=PASS` alongside `CERT_SHA256=` or `TOP_PURE_INIT_LEAN_TARGETS=` (exclude trivial packaging/PR/PDF-layout/audit receipts via clear negative filters like `PR_URL=`, `sop26_`, `palomar_`, `persist_`, `baseten_`, `aletheia_corpus`!).
   - Maps each breakthrough receipt to its cluster directory (e.g. `scratch/portal_2612_22234/` or receipt stem) and checks whether a Why-Peel treatise already exists (`SOP27_WHY_PEEL*.md`, `*WHY_PEEL*.md`, `COMPANION_AND_KMS_ANALYSIS.md`, or `peeled` entry in state file `Path.home() / ".cache/aletheia-state/autopeel_state.json"`).
   - Supports CLI flags:
     - `--scan` (`--json` optional): prints structured summary of `peeled` vs `unpeeled` breakthroughs (exits `0` cleanly, or `--strict` exits `1` if unpeeled exist).
     - `--mark-peeled <cluster_id> [--treatise <path>]`: marks a cluster peeled in `autopeel_state.json`.
     - `--hook posttool` / `--hook preinvocation`: reads hook JSON from stdin (strictly fail-open `try/except`, `timeout < 2s`), checks:
       - On `posttool`: checks if the completed tool output / file path wrote a new unpeeled breakthrough receipt/report (or if `scratch/` gained a new unpeeled breakthrough since last check).
       - On `preinvocation`: checks once per unpeeled breakthrough cluster (deduplicated by `(cluster_id, artifact_sha256[:12])` in `autopeel_state.json` so it fires **at most ONCE** per breakthrough — ZERO spam!).
       - When an unpeeled breakthrough is detected, emits a concise, high-signal system message (matching the exact `systemMessage` / `additionalContext` JSON format used by `sop12_guard.py` / `post_compaction_reanchor.py`!) stating:
         `[ALETHEIA AUTO-SOP27 TRIGGER] Unpeeled breakthrough detected: <cluster_id> (<artifact>). Automatically launch SOP-27 Recursive Why-Peeling (L0->L5) + LPI-95 5-Lens Neighbor Excavation (U-1..U-5) + exact-Q verifier + LPI-103 target-repo FUTURE_BACK_UNLOCKS.md without waiting for PI prompt.`
2. **Register in `$HOME/.gemini/config/plugins/aletheia-research/hooks.json`:**
   - Add `"aletheia-breakthrough-autopeel"` (`enabled: true`) with:
     - `PreInvocation`: `python3 -I -B ./scripts/breakthrough_autopeel_check.py --hook preinvocation` (`timeout: 5`)
     - `PostToolUse` (`matcher: "run_command|write_file"`): `python3 -I -B ./scripts/breakthrough_autopeel_check.py --hook posttool` (`timeout: 5`)
   - Validate JSON syntax AND run `agy plugin validate --strict "$HOME/.gemini/config/plugins/aletheia-research"` (if `agy` CLI supports it — check exact invocation used in recent kaizen logs!).
3. **Wire `K-15` into `$HOME/.gemini/config/plugins/aletheia-research/scripts/epistemic_health_check.py` (non-breaking!) & Update References:**
   - Add an advisory/warning check `K-15` (`unpeeled_breakthroughs`) calling `breakthrough_autopeel_check` (fail-open if script absent; keeps `HEALTHY` when `unpeeled == 0`, warns when `unpeeled > 0`).
   - Update `references/RETRODICTIVE_RECURSIVE_WHY.md` and `references/BREAKTHROUGH_CASCADE_PROTOCOL.md` with a concise "Automated Breakthrough Auto-Peel (`SOP-27` Hook + `K-15`)" section explaining the automatic trigger, 1-shot dedup state, and target-repo `FUTURE_BACK_UNLOCKS.md` requirement.
4. **Standalone Unit Test Suite (`$HOME/.gemini/config/plugins/aletheia-research/tests/test_breakthrough_autopeel.py`):**
   - Tests positive detection on synthetic unpeeled `N1` receipt, negative filter on PR/packaging receipts, automatic clearance once `SOP27_WHY_PEEL_*.md` exists, 1-shot deduplication (second invocation silent), `--mark-peeled`, and fail-open on malformed stdin JSON.
   - ZERO bare `assert`s (use explicit `if not cond: raise RuntimeError(...)` so `-O` parity holds!).

## 3. Verification Gates (ALL MUST PASS)
- Run 3x `-I` parity on BOTH `breakthrough_autopeel_check.py --scan --json` AND `tests/test_breakthrough_autopeel.py`:
  - `python3 -I -B ...`
  - `python3 -I -O -B ...`
  - `python3 -I -B -W error ...`
- Run `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/epistemic_health_check.py"` to confirm clean execution with `K-15`!
- Run `agy plugin validate --strict "$HOME/.gemini/config/plugins/aletheia-research"` (verify PASS!).
- Run `$HOME/.local/bin/aletheia audit-check --safety-scan "$HOME/.gemini/config/plugins/aletheia-research/scripts/breakthrough_autopeel_check.py"` and on `tests/test_breakthrough_autopeel.py`.
- Verify `AGENTS.md` size `< 24,000 B` and `PYCACHE=0`.

## 4. Receipt (Write to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/auto_sop27_hook_receipt.txt`, <=18 lines)
Include: `STATUS`, `SCRIPT_SHA256`, `TEST_SHA256`, `HOOKS_JSON_VALID`, `PLUGIN_VALIDATE`, `THREE_X_I_PARITY`, `EPISTEMIC_HEALTH_K15`, `AUDIT_CHECK`, `LIVE_SCAN_SUMMARY`.
