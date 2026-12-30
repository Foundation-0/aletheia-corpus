# Rescue Audit, Pure-Init Lean Certification & PR Ship: Opus Strike 1 (Mod-3 Ternary Covering)

## Working Directory & Source Artifacts
- Workdir: `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus_strike01_ternary_covering_mod3`
- Existing artifacts on disk:
  - `verify_ternary_covering_exact.py` (33 KB)
  - `certificates/` (36 exact JSON covering-radius certificates)
  - `results/` (`baseline.csv`, `scan_gen_tb6_13.txt`, `scan_gen_tb14.txt`, `scan_r1_nodel.txt`, `make_certs_tb14.log`)
  - `prior_art/` & `search/`

## Mission (Honest Law-3/Law-4 Verification + Pure-Init Lean + PR Ship)
1. **Audit & 3x R4 Verification:**
   - Inspect `verify_ternary_covering_exact.py` and run it across ALL 36 certificates in `certificates/` under 3x R4 parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`, zero bare `assert`s, zero floats in verification path).
   - Compare every verified certificate `(t, b, R, M)` against BOTH `results/baseline.csv` (Keri tables + Shao/vlvw) AND existing `Foundation-0/quotient-lp-bounds` (`main` + open PRs, e.g., PR #45) and `Foundation-0/math0` (`main` + open PRs).
   - Classify EVERY certificate honestly (`N1` strict new improvement over Keri AND existing repo bounds vs `N0` exact certificate matching or reproducing known bounds). Never overclaim a tie as a record!
2. **Pure-Init Lean 4.37.1 Certification (`--pool lean`):**
   - Build a clean standalone pure-`Init` Lean 4.37.1 module `TernaryCoveringMod3.lean` (0 `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`, imports ONLY `Init`, matching `leanprover/lean4:v4.37.1`) certifying the mod-3 covering LP dual soundness theorem and at least the top verified exact certificates (preferring strict improvements if any, plus landmark certified bounds).
   - Serialize Lean build/check via `flock` on `$HOME/.cache/aletheia-pools/lean.lock` (check `heavy_model_loader.lock` idle first) and confirm `leanchecker --fresh TernaryCoveringMod3` returns `RC=0`.
3. **Stage, `apros`-Gate & Open PR on `Foundation-0/quotient-lp-bounds`:**
   - Clone `Foundation-0/quotient-lp-bounds` into `$HOME/.cache/pr_stage/qlp_opus_s01` (NEVER `/tmp`), create a clean branch (e.g., `feat/ternary-covering-mod3-certs`), add a tidy self-contained directory (e.g., `ternary_covering_mod3/`), commit only clean verified code, certificates, Lean files, and `README.md` (zero logs/pycache/temp).
   - Write `README.md` and PR body following `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`: verify with `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` (`0/0` errors), ZERO em dashes, ZERO `@`-mentions, ZERO internal IDs (`Opus`, `Strike`, `Door`, `META`, `CLOUD`, `LPI`, `SOP`, `CS`, `Track S`), ZERO `/home/<user>` paths, ZERO model/vendor/CLI names. End the PR body with a single plain-text note that this PR was posted via automated verification workflow.
   - Re-verify 3x R4 and `leanchecker --fresh` in a fresh verify clone of the pushed commit, open the PR via `gh pr create`, and remove `$HOME/.cache/pr_stage/qlp_opus_s01` completely post-push.
4. **Receipt:** Write `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus_strike01_ternary_covering_mod3/QLP_OPUS_S01_PR_RECEIPT.md` with PR URL, commit SHA, exact table of strict beats vs matches, 3x R4 hashes, Lean theorem count & `leanchecker --fresh` RC, and `apros` gate result.
