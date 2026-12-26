Contribute ONE high-precision, zero-fluff mathematical walkthrough PR to `1337isnot1337/alpoge-lean-deobfuscated` (Solo PR #32; 30 prior PRs merged cleanly by the maintainer; `#525` on `Guides/EffectiveMordellSharp.md` is currently open — DO NOT touch `Guides/EffectiveMordellSharp.md`!).

Worktree CWD: `$HOME/.cache/aletheia-work/alpoge_solo32` (synced to latest `origin/main`; push branch to `fork` remote `ahrazzle`, open PR against `1337isnot1337/alpoge-lean-deobfuscated` `main`).

Strict Maintainer Rules & Workflow:
1. **Zero Collision Check FIRST:** Run `gh pr list -R 1337isnot1337/alpoge-lean-deobfuscated --state open --limit 50 --json number,title,files` to see ALL currently open PRs, and DO NOT touch ANY file touched by an open PR (especially NOT `Guides/EffectiveMordellSharp.md`)! Check `git log -n 15 --oneline` to match the maintainer's exact crisp mathematical title & style.
2. **Select ONE High-Value Untouched Guide:** Pick ONE of the shortest untouched `Guides/*.md` files (e.g., `MordellPlaneCurves.md`, `BombieriLangHypersurface.md`, `SharpMordellConjecture.md`, `VojtaConjecture.md`, `ShafarevichVarieties.md`, `EffectiveMordell.md`, `ClassGroupsAndFields.md`, `BogomolovMiyaokaYau.md`, or `BombieriLangConjecture.md`) where an explicit mathematical derivation, parameter transfer, or bridge between Lean declarations is missing or compressed.
3. **Ground 100% in Exact MIT Lean Source (ZERO Hallucinated Symbols!):**
   - Verify EVERY Lean identifier, file path, line/declaration link, hypothesis, constant, and proof step directly against the actual Lean source (use cached `Arithmetic_part*.tar.gz` in CWD first, or fetch the needed MIT part tarball into `/tmp/` and remove it before committing — NEVER commit tarballs or extracted `.lean` files!).
   - Keep the diff surgical (`+30` to `+75` lines, `0` unrelated churn, `0` reformatting of untouched paragraphs). Direct, precise technical prose (ZERO stock intros, ZERO meta-commentary, ZERO AI/vendor/internal-ID mentions, ZERO `Co-Authored-By`).
4. **Verify Locally (DO NOT run `lake build` — repo is Lean v4.34.1!):**
   - Run `python3 scripts/check.py` -> MUST exit `0` (`CHECK_PY=RC0`).
   - Confirm `git status` shows ONLY your single edited `Guides/<Name>.md`.
5. **Commit, Push & Open PR:**
   - Checkout a clean branch `guide/<short-slug>`, commit cleanly (author **Ahraz Arifuddin**, zero `Co-Authored-By`), push `git push -q -u fork <branch>`, and open PR via `gh pr create -R 1337isnot1337/alpoge-lean-deobfuscated --head ahrazzle:<branch> --base main --title "<concise mathematical title>" --body-file - <<'EOF'`.
6. **Write Receipt:**
   Write a concise `<=10` line receipt to `$HOME/Projects/expedition/scratch/v0_alpoge_solo32_receipt.txt`:
   - `PR_URL=...`, `FILE=Guides/<Name>.md`, `COMMIT_SHA=...`, `DIFF_STAT=...`, `CHECK_PY=RC0`, `SUMMARY=...`.
