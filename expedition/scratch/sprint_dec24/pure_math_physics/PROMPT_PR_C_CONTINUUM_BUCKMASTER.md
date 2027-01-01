You are a PR Packaging & Publication Worker (`rote_packaging` — Aletheia SOP-11b/14/24).
Task: Open a clean, folder-first public PR on `Foundation-0/continuum` shipping the complete, kernel-checked Buckmaster Navier-Stokes Full-T0 Formalisation & Audit Suite — ALL 4 standalone Lean 4.37.1 (`lean -o` + `leanchecker --fresh` RC=0) modules + 8 dual R4 exact Python verifiers + 4 monographs/analyses + HF certificate topology summary!

Source artifacts (DO NOT modify these originals):
  1. Stage 13 Elimination & Impossibility Cert (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/buckmaster_nye_strike1_stage13_astra/`):
     - `Stage13EliminationCert.lean`
     - `verify_stage13_cert.py`
     - `verify_stage13_independent.py`
     - `STAGE13_DEEP_SOLVE.md`
  2. Paper, Lean & Lions Wall alpha=5/4 Criticality Engine (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/buckmaster_nye_strike2_paper_lean_opus56/`):
     - `DSSFractionalCriticalityEngine.lean`
     - `verify_dss_criticality.py`
     - `verify_dss_criticality_independent.py`
     - `PAPER_LEAN_WHY_PEEL.md`
  3. Certificate Audit Gap Closure (`cuBLAS P4`, `N27`, Raw T0 Zimmermann/Ozaki `glibc244.pdf` 192-Cell ULP Gate) (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/buckmaster_nye_strike3_audit_gaps_qwen4/`):
     - `AuditGapClosure.lean`
     - `verify_audit_gap_closure.py`
     - `verify_audit_gap_closure_independent.py`
     - `AUDIT_GAPS_CLOSURE_ANALYSIS.md`
  4. `fluid_lean` & `navier-stokes` Fidelity Bridge (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/buckmaster_nye_strike6_fluid_lean_neon/`):
     - `FluidBlowupFidelityBridge.lean`
     - `verify_fluid_fidelity.py`
     - `verify_fluid_fidelity_independent.py`
     - `FLUID_LEAN_AND_GAPS_TOMOGRAPHY.md`

MANDATORY HYGIENE & WRITING GATES (SOP-11b / SOP-24 `apros`):
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` FIRST and follow it strictly on ALL prose (`README.md`, sanitized copies of the 4 `.md` reports, PR title & PR body).
2. SCRUB ZERO-LEAK POLICY on EVERY staged file (`.lean`, `.py`, `.md`, PR body, commit message):
   - ZERO `[REDACTED_SECRET:unix_home_path]` or local user paths (NOTE: check all 8 `.py` scripts and 4 `.lean` files — if any `.py` script reads a local scratch path or upstream clone, make it cleanly self-contained / optional CLI flag while keeping 100% of mathematical checks passing standalone in the staged folder!).
   - ZERO internal IDs (`Strike 1..6`, `LPI-*`, `SOP-*`, `CS-*`, `K-06`, `EXP-Q*`, `Track S*`, `AUDIT-*`, `#8885..#8888`, `buckmaster-neon-*`, `buckmaster_nye_strike*`, `Scout 9A`, `Repair 3R`)
   - ZERO AI model/vendor/CLI names (`Gemini`, `Carbon`, `Neon`, `Claude`, `Opus`, `Codex`, `Astra`, `Mistral`, `Vibe`, `Devin`, `Qwen`, `Anthropic`, `OpenAI`, `Google`)
   - ZERO em-dashes (`—`) or en-dashes (`–`) in prose; British spelling; unique URLs only; include the standard automated-posting blockquote from `apros/SKILL.md` at the top of the PR body.
   - IMPORTANT: Inspect all 4 `.lean` files with `rg -n` for local paths (`/home/`), internal IDs (`Strike`, `LPI-`, `SOP-`, `K-06`, `#888`), or model names. If you sanitize ANY comment in a `.lean` file, you MUST re-compile and re-check that exact `.lean` file with `[REDACTED_SECRET:unix_home_path]/.elan/bin/lean -o` AND `[REDACTED_SECRET:unix_home_path]/.local/bin/leanchecker --fresh` wrapped with `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/host_resource_guard.py --exec --pool lean --min-mem-gib 10 --timeout-seconds 240 -- ...` and verify `RC=0` with `0` warnings! If a `.lean` file is ALREADY 100% clean of leaks, keep it byte-identical and confirm its SHA-256 matches the verified original!
   - Preserve complete Law-4 honesty: explicitly note we prove unconditional algebraic/rational/enclosure theorems and audit upstream Lean + certificate structure; we do NOT prove 3D Navier-Stokes blow-up independently and do NOT replay the 1.36 TB H200 dataset locally (only bounded 24 MiB Range-stream verification of the 80,670-file `alpha1/SHA256SUMS` manifest & `count/*.json` metadata).

EXACT EXECUTION STEPS:
1. Clone `Foundation-0/continuum` cleanly into `/tmp/pr_stage_continuum_ns_t0` (`gh repo clone Foundation-0/continuum /tmp/pr_stage_continuum_ns_t0 -- --depth 1`), inspect top-level folder layout & recent PRs (`ls`, `gh pr list --repo Foundation-0/continuum --limit 5`, e.g. PR #114) to match repo conventions.
2. Create branch `feat/navier-stokes-certificate-formal-audit-suite` off `main`.
3. Stage cleanly under a new folder (e.g. `navier-stokes-audit-suite/` with subfolders `stage13/`, `fractional-criticality/`, `certificate-audit-gaps/`, `fluid-fidelity/` + top-level `README.md` + `SHA256SUMS.txt`).
4. Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` on `README.md`, all 4 sanitized report `.md` files, and `/tmp/pr_stage_continuum_ns_t0/PR_BODY.md` -> MUST return `0 errors, 0 warnings` on every single file!
5. Run final grep hygiene check across ALL staged files for `/home/`, `Strike`, `LPI-`, `SOP-`, `K-06`, `Gemini`, `Carbon`, `Neon`, `Opus`, `Astra`, `Codex`, `Mistral`, `Vibe`, `Qwen` -> MUST be 0 hits!
6. Run ALL 8 staged Python verifiers in all 3 R4 modes (`-I -B`, `-I -O -B`, `-I -B -W error`) from inside their staged directories -> MUST return byte-identical `RC=0` with empty stderr and 0 bare asserts!
7. Commit cleanly, push branch `feat/navier-stokes-certificate-formal-audit-suite`, open PR via `gh pr create --repo Foundation-0/continuum --base main --head feat/navier-stokes-certificate-formal-audit-suite --title "..." --body-file /tmp/pr_stage_continuum_ns_t0/PR_BODY.md`.
8. Read back the live PR body via `gh pr view <num> --repo Foundation-0/continuum --json url,number,state,body` and run `verify_apros_gate.py --dupes --strict` on the live read-back (`0/0` PASS).
9. Clean up `/tmp/pr_stage_continuum_ns_t0` and write compact receipt to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/PR_C_CONTINUUM_NS_SUITE_RECEIPT.md`.
