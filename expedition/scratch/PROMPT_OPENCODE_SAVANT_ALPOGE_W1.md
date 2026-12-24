You are executing Free-Compute Side-Project Wave 1 on `1337isnot1337/alpoge-lean-deobfuscated` (a public mathematical deobfuscation project).

Strict Rules & Guards:
- NEVER run `lake build` or `lean` locally (`MemAvailable` host guard; verify exclusively via `scripts/edition.py`, `scripts/check.py`, exact line-citation verification, and `aletheia audit-check`).
- NEVER include any AI model/vendor/CLI names, internal tracking IDs, or host paths (`[REDACTED_SECRET:unix_home_path]`) in any repo file, commit message, or GitHub issue.
- Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` briefly so all external prose (GitHub issue + guide prose) is direct, crisp, mathematically faithful, and free of stock intros or hype.
- Use zero bare `assert` statements in any Python verifier you create.

Step-by-Step Procedure:
1. Check live open issues and open PRs on `1337isnot1337/alpoge-lean-deobfuscated`:
   - `gh issue list --repo 1337isnot1337/alpoge-lean-deobfuscated --state open --limit 50`
   - `gh pr list --repo 1337isnot1337/alpoge-lean-deobfuscated --state open --limit 50`
   - Never touch anything already claimed or open (specifically do NOT touch `ERH.md` `#152/#156`, `ArtinHolomorphy.md` `#153/#157`, `#145`, or any other claimed guide/module).
2. Create a clean local checkout at `/var/tmp/alpoge_free_w1_savant` cloned from `https://github.com/1337isnot1337/alpoge-lean-deobfuscated.git` (check `git remote -v` in `/var/tmp/alpoge_erh_strike` to see our fork remote URL so we can mirror it cleanly).
3. Read `README.md`, `CONTRIBUTING.md`, and inspect `Guides/` (especially checking which Guides are flagged highest priority / untranslated and completely unclaimed). Select ONE high-signal unclaimed Guide (for instance `DedekindConjecture.md`, `EffectiveMordell.md`, `AbcInequalityFields.md`, `ErdosSzemeredi.md`, or whichever `README.md` / `Guides/` lists as highest-priority unclaimed).
4. Open ONE crisp claim issue on `1337isnot1337/alpoge-lean-deobfuscated` claiming Passages 1–2 (or the full guide if compact) of your chosen Guide, matching the exact style of issues `#152` and `#153` (`gh issue view 152 --repo 1337isnot1337/alpoge-lean-deobfuscated` to match conventions cleanly).
5. Create branch `feat/translate-<slug>` in `/var/tmp/alpoge_free_w1_savant`.
6. Recover ALL referenced and dependency-chain Lean source files via `scripts/edition.py` (verify SHA-256 against `data/source-files.tsv.gz`). Read every relevant theorem, helper lemma, explicit numeric constant, sign convention, and black-box call site in full.
7. Update ONLY `Guides/<ChosenGuide>.md` with a mathematically exact, crystal-clear translation matching the repo's exact citation format (`P.Mxxxxx:start–end`, identifier anchors, explicit black-box disclosure for any unexpanded callees, zero hallucinated steps, zero overclaiming).
8. Write a standalone zero-bare-assert verifier `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_alpoge_dec14_2026/verify_free_w1_citations.py` that verifies EVERY file reference, line span, and Lean identifier cited in `Guides/<ChosenGuide>.md` against recovered originals. Run it `3×` via `PYTHONDONTWRITEBYTECODE=1 python3 -I -B`, confirm `exit 0`, `MISMATCHES: 0`, and byte-identical output SHA-256 across all 3 runs.
9. From `/var/tmp/alpoge_free_w1_savant`, run `PYTHONDONTWRITEBYTECODE=1 python3 -I -B scripts/check.py` (confirm `exit 0`, `0` errors) and `$HOME/.local/bin/aletheia audit-check /var/tmp/alpoge_free_w1_savant/Guides/<ChosenGuide>.md` (confirm `PASS`).
10. Commit ONLY `Guides/<ChosenGuide>.md` on your branch (`git diff --stat main` = 1 file). **STOP before `gh pr create`** so an independent free-tier cross-family reviewer can audit and open the live PR!
11. Write a compact `<=14`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/alpoge_free_w1_savant_receipt.txt` with: Claim Issue URL, Target Guide, Branch + Commit SHA + Repo dir, Diff stat, Verifier script path + `3× -I` SHA-256 + counts (`MISMATCHES: 0`), `scripts/check.py` result, `aletheia audit-check` result, concise mathematical summary of decoded passages, and black-box disclosures.
