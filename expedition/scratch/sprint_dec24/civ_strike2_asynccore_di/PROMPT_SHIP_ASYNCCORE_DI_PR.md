# Ship Sealed AsyncCore-DI Breakthrough PR to Foundation-0/silic0n

Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first!

## Source Artifact
All verified, sealed deliverables are in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/civ_strike2_asynccore_di/deliverable/` (`52/52` SHA256SUMS verified, `1,675` Yosys 0.72 SAT proofs + `4/4` delayed-wire SAT proofs, `16,000` adversarial skew transactions up to `100x` delay with `0` premature completions / `0` corruptions, `32/32` named mutations + `281/281` single-cell substitution rejections, `3x R4` byte-identical `9e3fd61a...`, honest switching-activity comparison vs synchronous baseline!).

## Steps
1. **Inspect `Foundation-0/silic0n` Structure:**
   - Clone or update a clean working checkout of `Foundation-0/silic0n` (e.g., `/tmp/ship_asynccore_di_silic0n`) on latest `main`.
   - Check existing directory layout, CI workflows (`.github/workflows/`), README, and recent PRs so our new study (`studies/asynccore-di/` or matching the repo's exact convention!) integrates cleanly and passes ALL CI checks!
2. **Stage Files Cleanly:**
   - Copy the sealed `deliverable/` contents into the target folder inside `Foundation-0/silic0n` (exclude any `__pycache__`, temporary logs, or raw host paths).
   - Verify `sha256sum -c SHA256SUMS` passes 100% INSIDE the repo directory!
   - Run a quick `3x R4` sanity check (`python3 -I -B`, `-I -O -B`, `-I -B -W error`) if fast (<30s) or verify exact hash & zero `/home/` paths, zero secrets, zero em-dashes (U+2014), zero internal IDs (`Track S*`, `EXP-*`, `SOP-*`, `CS-*`, `LPI-*`, `Wave-*`, `Round-*`) in all Markdown files!
3. **Draft PR Body (`apros 0/0` MANDATORY!):**
   - Write a crisp, honest, Raz-voice PR description covering:
     - The real wire-skew hazard caught & repaired (`23x` incomplete reset / `25x` dual-rail fault -> protected design `0` faults across `16,000` skew runs up to `100x`)
     - Formal Yosys 0.72 SAT proofs (`1,675` design + `4/4` delayed-wire + `752/752` non-vacuity witnesses) + `281/281` single-cell substitution + `32/32` mutation rejections
     - Exact average-case carry completion speedup (`2.35x` at 8b -> `9.97x` at 64b, `Theta(log N)` vs `Theta(N)`)
     - Honest switching-activity obstruction (`6.24x` uniform, `23.7x` small, `9.69x` sparse vs sync MAC — clear motivation for next-gen zero-suppressing / sparse event-driven async!)
     - Explicit scope & unit-weight proxy caveats
     - Footer: `> Automated posting by agentic team with human oversight.`
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <pr_body_file> --dupes --strict` -> MUST return `0` failures / `0` warnings!
   - Also check `README.md` / `FINDINGS.md` inside the staged PR folder with `verify_apros_gate.py --dupes --strict` (`0/0`!).
4. **Push Branch & Open PR (Standalone commands!):**
   - Create branch `feat/asynccore-di-formal-verified`, commit cleanly, push to `Foundation-0/silic0n`, and open PR with `gh pr create --repo Foundation-0/silic0n`.
   - Fetch back the live PR body via `gh pr view <num> --repo Foundation-0/silic0n --json body -q .body` and run `verify_apros_gate.py --dupes --strict` on the live body (`0/0` PASS!).
   - Check CI status (`gh pr checks <num> --repo Foundation-0/silic0n`).
5. **Write Receipt (`<=15` lines):**
   - Save `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/civ_strike2_asynccore_di/PR_SHIP_RECEIPT.md` with Live PR URL, commit SHA, target path, `SHA256SUMS` count, live `apros` verdict, and CI status.
