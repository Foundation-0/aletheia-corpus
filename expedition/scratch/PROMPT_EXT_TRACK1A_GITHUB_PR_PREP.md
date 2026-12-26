# External CLI Task (`SOP-11c` Mechanical Prep — ZERO Gemini Tokens): Draft GitHub Branches/PRs + Palomar Package Prep for Track 1A (`BalaSupercongruence` -> `Foundation-0/math0` & `HypAtiyahSutcliffe` -> `Foundation-0/point-charges`)

## Guardrails (`SOP-11b`, `SOP-11c`, `SOP-24` `apros`, `PRIV=0`, `H4`)
- Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/source-examples.md` FIRST — EVERY README, PR title/body, and external prose MUST follow `apros` (Raz's voice: direct, dense conceptual movement, honest uncertainty, British/natural register, ZERO generic AI intros, ZERO internal IDs like `EXP-*`/`LPI-*`/`Track *`/`SOP-*`/`AUDIT-*`, ZERO host `/home/<user>` paths, ZERO model/CLI names, `PRIV=0`).
- Read the completed `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1a_aty_bala/FINDINGS.md`, `BalaSupercongruence.lean`, `HypAtiyahSutcliffe.lean`, `verify_bala_s_wall.py`, `verify_hyp_atiyah_sutcliffe.py`, `WHY_PEEL_AND_UNLOCKS.md` (if present), and `track1a_aty_bala_receipt.txt`.
- Run `aletheia audit-check <dir> --safety-scan --include-host-hygiene` (must PASS, `0` leaks, `0` bare `assert`s) and `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) on every Python script, and `LAKE_SERIAL=1 flock /tmp/lean_build.lock lean <file>.lean` (`0` sorry, literal `[]` axioms) on every Lean file!
- NEVER push secrets, `.dat` multi-MB blobs (keep repos clean & reproducible — generate polynomials via small deterministic scripts, NOT 20 MB binary `.dat` files!), or `[REDACTED_SECRET:private_org_ref]` references.

## Deliverables
1. **Draft PR #1 — `Foundation-0/math0` (`feat/bala-supercongruence-classification`, opened as `--draft` PR):**
   - Clean study directory `studies/bala-supercongruence-classification/`:
     - `README.md` (`apros` voice — exact statement of Theorem B, complete elementary proof, honest prior-art table citing Bala OEIS A363985/A363986/A363988/A363990, Coster, Osburn–Sahu–Straub, Wentao Li, DiscoCharlie, reproduction commands, and Lean axiom receipt).
     - `BalaSupercongruence.lean` + clean `lakefile.toml` + `lean-toolchain` (`leanprover/lean4:v4.36.0`) verified with `LAKE_SERIAL=1 flock /tmp/lean_build.lock lake build` & `leanchecker --fresh` (literal `[]` axioms!).
     - `verify_bala_s_wall.py` (`3x -I` PASS, `0` bare asserts).
     - `palomar_submission_draft.md` (strictly 1-paragraph mathematician-grade `Notes` template matching `[REDACTED_SECRET:unix_home_path]/Projects/expedition/palomar-submissions/01_all_r_fcq.md`, clearly marked `DRAFT_PENDING_FULL_UNIVERSAL_LEAN_FORMALIZATION` until the full $\forall m,n,p\ge 5,r\ge 1$ Lean theorem lands!).
   - Commit cleanly, push branch `feat/bala-supercongruence-classification` to `Foundation-0/math0`, and open a **Draft PR** (`gh pr create --draft ...`) — run `gh` standalone!
2. **Draft PR #2 — `Foundation-0/point-charges` (`feat/hyperbolic-atiyah-sutcliffe-n4-cert`, opened as `--draft` PR):**
   - Clean study directory `studies/hyperbolic-atiyah-sutcliffe-n4/`:
     - `README.md` (`apros` voice — exact Section A theorem statement & scope, honest prior-art citation to Svrtan 2014 & Tarłowski `Challenge.lean`, exact 2,019,607-term positive polynomial lower bound + `-1662` negative control reproduction steps, ZERO multi-MB `.dat` binaries checked into git!).
     - `HypAtiyahSutcliffe.lean` + `lakefile.toml` + `lean-toolchain` (`v4.36.0`), verified with `lake build` + `leanchecker --fresh` (literal `[]` axioms!).
     - Clean reproducible verifier scripts (`verify_hyp_atiyah_sutcliffe.py`, `planar.py`, `reduce.py`, `interior2.py`, `conv.cpp` — `3x -I` PASS on Python, `-O2 -Wall -Wextra -fsanitize=address,undefined` check on small test for C++!).
   - Commit cleanly, push branch `feat/hyperbolic-atiyah-sutcliffe-n4-cert` to `Foundation-0/point-charges`, and open a **Draft PR** (`gh pr create --draft ...`).
3. **Receipt:**
   - Write a <=12-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/ext_track1a_github_pr_receipt.txt` with exact commit SHAs, both Draft PR URLs, `lake build` / `leanchecker` / `3x -I` / `audit-check` verdicts, and confirmation of `0` binary bloat / `0` internal IDs / `0` host paths.
