You are a PR Packaging & Publication Worker (`rote_packaging` — Aletheia SOP-11b/14/24).
Task: Open a clean, folder-first public PR on `Foundation-0/math0` shipping the verified standalone Lean 4.37.1 `StepanovOverWeilEngine` package (Mason-Stothers polynomial `abc`, Polynomial Fermat's Last Theorem for `n >= 3`, rational homogeneous kernel existence for `N < M`, Stepanov finite-field point-count certificates on `E_5 mod p` for `p = 5..23` and genus-2 quintic curves — 9 axiom-free certificates — and the exact Stepanov-vs-Diagonal-Weil separation theorem bridging into coercivity-defect trapping).

Source artifacts (DO NOT modify these originals):
  [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/wave3_stepanov_over_weil_astra/
    - StepanovOverWeilEngine.lean (1,885 lines, standalone Lean 4.37.1, `lean -o` + `leanchecker --fresh` RC=0, zero warnings, 9 axiom-free curve certificates, standard axioms only)
    - verify_stepanov_over_weil.py
    - verify_stepanov_over_weil_independent.py
    - STEPANOV_OVER_WEIL_MONOGRAPH.md
    - W3A_RECEIPT.md (reference for exact theorem list & digests)

CRITICAL TOOLING SAFETY RULE:
- NEVER run `leanchecker --help`! In Lean 4.37.1, `leanchecker --help` has a runaway 18+ GiB memory leak.
- Always invoke `lean -o` and `leanchecker --fresh StepanovOverWeilEngine` directly, wrapped with:
  `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/host_resource_guard.py --exec --pool lean --min-mem-gib 10 --timeout-seconds 240 -- ...`

MANDATORY HYGIENE & WRITING GATES (SOP-11b / SOP-24 `apros`):
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` FIRST and follow it strictly on ALL prose (`README.md`, `MONOGRAPH.md`, PR title, PR body).
2. SCRUB ZERO-LEAK POLICY on EVERY staged file (`.lean`, `.py`, `.md`, PR body, commit message):
   - ZERO `[REDACTED_SECRET:unix_home_path]` or local user paths
   - ZERO internal IDs (`Wave *`, `W3A`, `Strike *`, `Scout *`, `LPI-*`, `SOP-*`, `CS-*`, `K-06`, `EXP-Q*`, `Track S*`, `AUDIT-*`, `PR [A-F]`)
   - ZERO AI model/vendor/CLI names (`Gemini`, `Carbon`, `Neon`, `Claude`, `Opus`, `Codex`, `Astra`, `Mistral`, `Vibe`, `Devin`, `Qwen`, `Anthropic`, `OpenAI`, `Google`)
   - ZERO em-dashes (`—`), en-dashes (`–`), or curly quotes/apostrophes (`’`, `“`, `”`) in prose (ASCII `-`, `'`, `"` only); British spelling (`normalised`, `formalisation`, `characterisation`, `generalisation`, `behaviour`, `factorisation`); unique URLs only; include the standard automated-posting blockquote from `apros/SKILL.md` at the top of the PR body.
   - IMPORTANT: Inspect `StepanovOverWeilEngine.lean`, both `.py` verifiers, and `STEPANOV_OVER_WEIL_MONOGRAPH.md` with `rg -n` for ANY local path, internal ID, model name, or em/en dash! Scrub ONLY comments/prose if needed; if `.lean` is modified at all, re-run guarded `lean -o` + `leanchecker --fresh StepanovOverWeilEngine` and confirm `RC=0` with 0 warnings/errors!
   - Honest scope (`Foundation-0/f0#74`): state clearly that the standalone Lean 4.37.1 module proves rational/polynomial Mason-Stothers `abc`, Polynomial FLT for `n >= 3`, exact finite-field Stepanov certificates on concrete curves (`E_5 mod p` for `p = 5..23` and genus-2 quintics), and exact bare-operator Stepanov-vs-Diagonal-Weil coupling separation; it does NOT establish unconditional integer `abc`, general `GL_n` motivic RH, or unconditional effective Subspace over number fields.

EXACT EXECUTION STEPS:
1. Clone `Foundation-0/math0` cleanly into `/tmp/pr_stage_math0_stepanov_weil` (`gh repo clone Foundation-0/math0 /tmp/pr_stage_math0_stepanov_weil -- --depth 1`), check folder layout (`ls`).
2. Create branch `feat/stepanov-over-weil-engine` off `main`.
3. Stage clean files in `stepanov_over_weil/`:
   - `StepanovOverWeilEngine.lean`
   - `verify_stepanov_over_weil.py`
   - `verify_stepanov_over_weil_independent.py`
   - `MONOGRAPH.md` (sanitized, `apros`-verified copy of `STEPANOV_OVER_WEIL_MONOGRAPH.md`)
   - `README.md` (crisp, `apros`-verified overview + exact reproduction commands)
   - `SHA256SUMS.txt` (for all staged files in the folder)
4. Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` on `README.md`, `MONOGRAPH.md`, and `/tmp/pr_stage_math0_stepanov_weil/PR_BODY.md` -> MUST return `0 errors, 0 warnings` on every file!
5. Run final grep hygiene check across all staged files + PR body -> MUST be 0 hits!
6. Run BOTH staged Python verifiers in all 3 R4 modes (`-I -B`, `-I -O -B`, `-I -B -W error`) from the staged folder -> MUST return `RC=0` byte-identically with 0 bare asserts & 0 float literals! Verify `StepanovOverWeilEngine.lean` SHA-256 matches `aac1717d5031...` (or re-verify via guarded `lean -o` + `leanchecker --fresh`).
7. Commit cleanly (single commit), push branch (`git push -u origin feat/stepanov-over-weil-engine`), open PR via `gh pr create --repo Foundation-0/math0 --base main --head feat/stepanov-over-weil-engine --title "..." --body-file /tmp/pr_stage_math0_stepanov_weil/PR_BODY.md`.
8. Read back live PR body via `gh pr view <num> --repo Foundation-0/math0 --json url,number,state,body` and run `verify_apros_gate.py --dupes --strict` on live read-back (`0/0` PASS).
9. Clean up `/tmp/pr_stage_math0_stepanov_weil` and write compact receipt to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/PR_F_MATH0_STEPANOV_WEIL_RECEIPT.md`
   with PR URL, PR number, commit SHA, staged folder path, file SHA-256s, Lean & R4 verifier verdicts, and live `apros 0/0` PASS output.
