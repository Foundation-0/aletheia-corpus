You are a PR Packaging & Publication Worker (`rote_packaging` — Aletheia SOP-11b/14/24).
Task: Open a clean, folder-first public PR on `[REDACTED_SECRET:private_org_ref]` shipping the verified standalone Lean 4.37.1 bridge and architectural analysis for Stepanov-method absolute shtukas, finite-certificate Skolem decidability, lossless comparison-row inversion (connecting PR #72 and PR #73), and conditional converse-theorem pathways for motivic and elliptic-curve RH.

Source artifacts (DO NOT modify these originals):
  [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi476_stepanov_shtuka_skolem_motives/
    - StepanovShtukaSkolemMotivesBridge.lean (86 named theorems, standalone Lean 4.37.1, `lean -o` + `leanchecker --fresh` RC=0, zero warnings)
    - verify_stepanov_shtuka_skolem.py (independent exact Python verifier, R4 3-mode byte-identical)
    - STEPANOV_SHTUKA_ARCHITECTURAL_PEEL.md (39.5 KB architectural analysis)
    - STRIKE8A_RECEIPT.md (reference for verified counts and digests)

CRITICAL TOOLING SAFETY RULE:
- NEVER run `leanchecker --help`! In Lean 4.37.1, `leanchecker --help` has a runaway memory allocation bug that consumes 18+ GiB RAM and can OOM the host.
- Always invoke `lean -o` and `leanchecker --fresh <Module>` directly, wrapped with:
  `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/host_resource_guard.py --exec --pool lean --min-mem-gib 10 --timeout-seconds 240 -- ...`

MANDATORY HYGIENE & WRITING GATES (SOP-11b / SOP-24 `apros`):
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` FIRST and follow it strictly on ALL prose (`README.md`, `ARCHITECTURAL_ANALYSIS.md`, PR title, PR body).
2. SCRUB ZERO-LEAK POLICY on EVERY staged file (`.lean`, `.py`, `.md`, PR body, commit message):
   - ZERO `[REDACTED_SECRET:unix_home_path]` or local user paths
   - ZERO internal IDs (`Strike *`, `Scout *`, `LPI-*`, `SOP-*`, `CS-*`, `K-06`, `K-11`, `K-12`, `EXP-Q*`, `Track S*`, `AUDIT-*`, `PR A/B/C/D/E`, `lpi476*`, `strike8a*`)
   - ZERO AI model/vendor/CLI names (`Gemini`, `Carbon`, `Neon`, `Claude`, `Opus`, `Codex`, `Astra`, `Mistral`, `Vibe`, `Devin`, `Qwen`, `Anthropic`, `OpenAI`, `Google`)
   - ZERO em-dashes (`—`), en-dashes (`–`), or curly quotes/apostrophes (`’`, `“`, `”`) in prose (use ASCII `-`, `--`, `'`, `"` only); British spelling (`normalised`, `formalisation`, `characterisation`, `generalisation`, `behaviour`); unique URLs only (never repeat any URL); include the standard automated-posting blockquote from `apros/SKILL.md` at the top of the PR body.
   - IMPORTANT: Inspect `StepanovShtukaSkolemMotivesBridge.lean`, `verify_stepanov_shtuka_skolem.py`, and `STEPANOV_SHTUKA_ARCHITECTURAL_PEEL.md` with `rg -n` for ANY local path (`/home/`), internal ID (`LPI-476`, `SOP-`, `Strike 8A`, `Track S`, etc.), or model/vendor name (`Claude`, `Astra`, `OpenAI`, etc.)!
     - Scrub ONLY comments/strings/prose; keep every Lean theorem statement and proof identical. If `StepanovShtukaSkolemMotivesBridge.lean` is modified at all, re-verify with `[REDACTED_SECRET:unix_home_path]/.elan/bin/lean -o /tmp/pr_e_check/StepanovShtukaSkolemMotivesBridge.olean StepanovShtukaSkolemMotivesBridge.lean` AND `LEAN_PATH=/tmp/pr_e_check [REDACTED_SECRET:unix_home_path]/.local/bin/leanchecker --fresh StepanovShtukaSkolemMotivesBridge` (both wrapped with `host_resource_guard.py --exec --pool lean --min-mem-gib 10 --timeout-seconds 240 --`), confirm `RC=0` with 0 warnings/errors, then delete `/tmp/pr_e_check`.
   - Honest scope (`Foundation-0/f0#74`): state clearly that this standalone Lean 4.37.1 module verifies 86 theorems covering finite mathematics, algorithms on supplied certificates (signed shifts summing to zero on closed walks of legs, concrete order-3 recurrence vanishing at index 12 vs order-4 positive at all indices, lossless inversion between the PR #72 and PR #73 scalar comparison rows with active-row equality disproof of relaxed budget tests), and conditional implications. It does NOT establish unconditional motivic RH, elliptic-curve RH, effective Subspace theorem, or a general Skolem decision algorithm.

EXACT EXECUTION STEPS:
1. Clone `[REDACTED_SECRET:private_org_ref]` cleanly into `/tmp/pr_stage_def_stepanov_shtuka` (`gh repo clone [REDACTED_SECRET:private_org_ref] /tmp/pr_stage_def_stepanov_shtuka -- --depth 1`), inspect top-level folder conventions via `ls` and `gh pr list --repo [REDACTED_SECRET:private_org_ref] --limit 5`.
2. Create branch `feat/stepanov-shtuka-skolem-motives-bridge` off `main`.
3. Stage clean files in an idiomatic new folder (e.g. `stepanov-shtuka-skolem-motives/` matching existing folder layout):
   - `StepanovShtukaSkolemMotivesBridge.lean`
   - `verify_stepanov_shtuka_skolem.py`
   - `ARCHITECTURAL_ANALYSIS.md` (sanitized, `apros`-verified copy of `STEPANOV_SHTUKA_ARCHITECTURAL_PEEL.md`)
   - `README.md` (crisp, `apros`-verified overview + exact compile/replay/Python reproduction commands)
   - `SHA256SUMS.txt` (for all staged files in the folder)
4. Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` on `README.md`, `ARCHITECTURAL_ANALYSIS.md`, and `/tmp/pr_stage_def_stepanov_shtuka/PR_BODY.md` — MUST return `0 errors, 0 warnings` on every file!
5. Run final grep hygiene check across all staged files for `/home/`, `Strike`, `Scout`, `LPI-`, `SOP-`, `K-06`, `Gemini`, `Carbon`, `Neon`, `Opus`, `Astra`, `Codex`, `Mistral`, `Vibe`, `Claude`, `OpenAI` -> MUST be 0 hits!
6. Run staged `verify_stepanov_shtuka_skolem.py` in all 3 modes (`-I -B`, `-I -O -B`, `-I -B -W error`) from the staged folder -> MUST return `RC=0` byte-identically! Confirm `StepanovShtukaSkolemMotivesBridge.lean` passes (or matches original SHA-256 `e47946a772d30246445afcaa738a6a0dfa7e03cbb0e4b9c6b2dea1ed0b7bfe47`).
7. Commit cleanly (single commit), push branch (`git push -u origin feat/stepanov-shtuka-skolem-motives-bridge`), and open PR via `gh pr create --repo [REDACTED_SECRET:private_org_ref] --base main --head feat/stepanov-shtuka-skolem-motives-bridge --title "..." --body-file /tmp/pr_stage_def_stepanov_shtuka/PR_BODY.md`.
8. Read back the live PR body via `gh pr view <num> --repo [REDACTED_SECRET:private_org_ref] --json url,number,state,body` and run `verify_apros_gate.py --dupes --strict` on the live read-back body (`0/0` PASS).
9. Clean up `/tmp/pr_stage_def_stepanov_shtuka` and write compact receipt to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/PR_E_DEF_STEPANOV_SHTUKA_RECEIPT.md`
   containing PR URL, PR number, commit SHA, staged folder path, file SHA-256s, verifier R4 parity verdict, Lean check verdict, and live `apros` `0/0` PASS output.
