# Ship 7 Certified Ternary Linear Code Upper-Bound Improvements -> `Foundation-0/quotient-lp-bounds` PR

You are a `vibe mistral-5-0-flash` packaging, verification, and PR shipper.

## Source Artifact
`$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/cloud_u16_coding_finite_geom/CLOUD_U16_REPORT.md`
It contains complete verbatim Python exact-$\mathbb{Q}$ verifiers, exact integer Farkas certificates strengthened by Hamming weights modulo 3 (646 dual inequalities + 1,581 ordinary Delsarte LP inequalities), and a pure-`Init` Lean 4 proof module proving 7 strict `N1` upper-bound improvements on ternary linear codes (`[192,8]_3 <= 123`, `[193,8]_3 <= 124`, `[232,8]_3 <= 150`, `[233,8]_3 <= 151`, `[241,8]_3 <= 156`, `[242,8]_3 <= 157`, `[241,9]_3 <= 154`) against live Grassl (`codetables.de`) and MinT tables!

## Target Repository & Path
- Repo: `Foundation-0/quotient-lp-bounds`
- Branch: `feat/ternary-linear-code-mod3-farkas-bounds` (off fresh `origin/main`)
- Study path: `studies/ternary-linear-code-mod3-farkas-bounds/`
- Stage clone ONLY inside `$HOME/.cache/pr_stage/qlp-cloud-u16/` (NEVER `/tmp`!). Delete completely after verifying live PR!

## Mandatory Verification Steps
1. Read `CLOUD_U16_REPORT.md` completely and extract ALL verbatim code blocks (Python verifier(s), certificate data/generators, and the Lean 4 file) into clean files under `$HOME/.cache/pr_stage/qlp-cloud-u16/studies/ternary-linear-code-mod3-farkas-bounds/`.
2. Write a clean `README.md` and `REPORT.md` in Raz's voice per `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`:
   - Strip ALL internal IDs (`CLOUD-U16`, `Door *`, `LPI-*`, `SOP-*`, `CS-*`, `KG-*`, `Track S*`), `/home/` or `/Users/` paths, model/CLI/vendor names, `@`-mentions, and em dashes (`—`, U+2014)!
   - Preserve exact honest novelty wording (provisional `N1` against Grassl `codetables.de` & MinT retrieved 2026-12-29 UTC).
3. **Compile & Kernel-Check Lean on Lean 4.37.1 (`leanprover/lean4:v4.37.1`):**
   - Put the Lean file in `lean/` with standalone `lean-toolchain` (`leanprover/lean4:v4.37.1`) and `lakefile.toml`. (If any minor 4.33->4.37 syntax adjustment is needed, fix it cleanly WITHOUT introducing any `sorry`, `admit`, `axiom`, `native_decide`, or `unsafe`!)
   - Run under Host Resource Guard:
     `python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --exec --pool lean --min-mem-gib 10 --timeout-seconds 900 -- bash -c 'lake build && lake env leanchecker --fresh <ModuleName>'`
   - Record the Lean 4.37.1 compilation & `leanchecker --fresh` receipt and delete `.lake/` and `lake-manifest.json` before committing!
4. **3x R4 Replay & `SHA256SUMS`:**
   - Run the extracted Python verifier across ALL 3 modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) with `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES=""` and confirm byte-identical stdout, 0 bare `assert`s, and 25/25+ mutations rejected! Save stdout to `R4.txt`.
   - Generate `SHA256SUMS` over all tracked files in the study directory (excluding `SHA256SUMS` itself) and verify `sha256sum -c SHA256SUMS` exits `0`.
5. **Mandatory `apros` Gate:**
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` on `README.md`, `REPORT.md`, and the PR title & body file — MUST pass with **0 failures**!
6. **Push & Open PR:**
   - Commit cleanly, push branch, open PR via `gh pr create --repo Foundation-0/quotient-lp-bounds ...`.
   - Re-fetch live PR title & body via `gh pr view` and re-run `verify_apros_gate.py --dupes --strict` to confirm 0 failures on live GitHub!
   - Delete `$HOME/.cache/pr_stage/qlp-cloud-u16/` completely.
7. **Write Receipt:**
   - Write `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/cloud_u16_coding_finite_geom/QLP_CLOUD_U16_PR_RECEIPT.md` with Live PR URL, Commit SHA, Lean 4.37.1 `leanchecker --fresh` receipt, 3x R4 SHA-256, `apros` 0-failure receipt, and cleanup confirmation.
