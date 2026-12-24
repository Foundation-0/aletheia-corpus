Contribute ONE high-precision, zero-fluff mathematical walkthrough PR to `1337isnot1337/alpoge-lean-deobfuscated` (Solo PR #31; all 30 prior PRs merged cleanly by the maintainer).

Worktree CWD: `$HOME/.cache/aletheia-work/alpoge_solo31` (synced to upstream `origin/main` `aa306060`; push branch to `fork` remote `ahrazzle`, open PR against `1337isnot1337/alpoge-lean-deobfuscated` `main`).

Strict Maintainer Rules & Workflow:
1. **Zero Collision Check FIRST:** Run `gh pr list -R 1337isnot1337/alpoge-lean-deobfuscated --state open --limit 50 --json number,title,files` to see which `Guides/*.md` files already have open PRs, and DO NOT touch any file with an open PR! Also run `git log -n 15 --oneline` to match the maintainer's exact crisp style and commit-title pattern (concrete mathematical action title, e.g., "Trace the ... step through ..." or "Derive the ... bound in ...").
2. **Select ONE High-Value Untouched Guide:** Pick ONE of the shortest untouched `Guides/*.md` files (e.g., `MordellPlaneCurves.md`, `BombieriLangHypersurface.md`, `SharpMordellConjecture.md`, `VojtaConjecture.md`, `ShafarevichVarieties.md`, `EffectiveMordell.md`, `ClassGroupsAndFields.md`, `BogomolovMiyaokaYau.md`, `BombieriLangConjecture.md`, or `EffectiveMordellSharp.md`) where a key mathematical proof step or bridge between Lean declarations is currently summarized too briefly or omits the explicit mathematical chain / parameter dependence.
3. **Ground 100% in Exact MIT Lean Source (ZERO Hallucinated Symbols!):**
   - Check the Lean source declarations referenced by your chosen Guide (check cached `Arithmetic_part*.tar.gz` in CWD first, or download the exact needed part tarball from the repo's documented MIT archive URL into `/tmp/` and clean it up before committing — NEVER commit tarballs or extracted `.lean` archives!).
   - Verify EVERY Lean identifier, file path, line/declaration link, hypothesis, constant, and proof step directly against the actual Lean file!
   - Keep the diff surgical (`+30` to `+75` lines, `0` unrelated churn, `0` reformatting of untouched paragraphs). Follow Raz's direct, precise technical prose (ZERO stock intros, ZERO meta-commentary, ZERO AI/vendor/internal-ID mentions, ZERO `Co-Authored-By` trailers).
4. **Verify Locally (DO NOT run `lake build` — repo is Lean v4.34.1!):**
   - Run `python3 scripts/check.py` -> MUST exit `0` (`CHECK_PY=RC0`), verifying all markdown links, symbol links, and formatting rules!
   - Confirm `git status` shows ONLY your single edited `Guides/<Name>.md` file (no untracked tarballs or temp files!).
5. **Commit, Push & Open PR:**
   - Checkout a clean branch (e.g., `git checkout -b guide/<short-slug>`).
   - Commit cleanly (author **Ahraz Arifuddin**, no `Co-Authored-By`).
   - Push to `fork` remote: `git push -q -u fork <branch>`.
   - Open PR via `gh pr create -R 1337isnot1337/alpoge-lean-deobfuscated --head ahrazzle:<branch> --base main --title "<concise mathematical title>" --body-file - <<'EOF'`.
6. **Write Receipt:**
   Write a concise `<=10` line receipt to `$HOME/Projects/expedition/scratch/v0_alpoge_solo31_receipt.txt`:
   - `PR_URL=...`
   - `FILE=Guides/<Name>.md`
   - `COMMIT_SHA=...`
   - `DIFF_STAT=...`
   - `CHECK_PY=RC0`
   - `SUMMARY=...`
