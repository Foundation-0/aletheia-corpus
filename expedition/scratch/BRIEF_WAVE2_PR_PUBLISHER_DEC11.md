# Brief: `wave2-pr-publisher` — `apros`-Vetted PR Publication for 3 Verified Org Branches (Dec 11, 2026)

## Objective
Publish 3 already-verified local org branches as clean, branch-protected GitHub PRs under `SOP-11b` / `SOP-14` / `SOP-24` (`apros`), with ZERO new repos created, ZERO secret/host-path/internal-ID leaks, and exact SHA-256 receipts.

## Mandatory Skills & Rules
1. **LOAD AND APPLY `apros` (`$HOME/.gemini/config/skills/apros/SKILL.md` + `references/source-examples.md`)** to every PR title, PR body, and any commit-facing prose you write. No AI-slop, no generic hype, natural British-spelling technical prose preserving exact mathematical claims and honest Law-4 caveats.
2. **NO INTERNAL IDs** in PR titles/bodies/diffs (`Track S*`, `EXP-Q*`, `KG-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `#74xx`, `Wave 2B`, `Wave 2C`, `Astra`, model/vendor/CLI names). Write as clean public engineering contributions.
3. **Zero host-path / secret / pycache leaks**: run `aletheia audit-check` (via `$HOME/.local/bin/aletheia`) on each repo working tree before pushing. Check `git status` and `git diff --stat origin/main..HEAD` carefully.
4. **Standalone `gh` and `git push` commands**: run each network/git push command cleanly.
5. **NEVER create any new repo, NEVER push to `main`, NEVER touch `wc-*` or `private-data`.**

## The 3 Verified Local Branches to Publish
1. **`Moissanite-Labs/silikernels`**
   - Local repo: `[REDACTED_SECRET:unix_home_path]/Projects/astra-w2b-silikernels`
   - Branch: `feat/astra-w2b-e8-simd-gemv` (expected HEAD `1a1d3e191c...` — verify exact commit SHA)
   - Findings summary: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W2B_E8_SIMD_DEC11.md`
   - Clean public branch name to push (if `feat/astra-w2b-e8-simd-gemv` contains `astra-w2b`, create a clean alias branch `feat/e8-avx512-vnni-gemv` at the exact same commit — DO NOT rewrite code, only ensure zero internal codenames or host paths in tracked files; if any tracked file has `[REDACTED_SECRET:unix_home_path]` or `Wave 2B` or `Astra`, make one minimal hygiene commit on the clean branch and re-verify `make test` / `verify`!).
   - Verify whether any existing open PR duplicates this (`gh pr list -R Moissanite-Labs/silikernels --state open`).
   - Open PR to `main`.

2. **`Foundation-0/bayt-al-hikma`**
   - Local repo: `[REDACTED_SECRET:unix_home_path]/Projects/astra-w2b-bayt-al-hikma`
   - Branch: `feat/astra-w2b-classical-operator` (expected HEAD `847ac6f292...` — verify exact commit SHA)
   - Findings summary: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W2B_BAYT_FORMAL_DEC11.md`
   - Use clean public branch name `feat/sharaf-al-din-al-tusi-cubic-lean4` (same commit, or minimal hygiene commit if any `[REDACTED_SECRET:unix_home_path]` / internal codename exists in tracked files).
   - Check open PRs (`gh pr list -R Foundation-0/bayt-al-hikma --state open`) to avoid duplication.
   - Open PR to `main`.

3. **`aska-physical/impedence-analyzers`**
   - Local repo: `[REDACTED_SECRET:unix_home_path]/Projects/astra-w2c-aska2/impedence-analyzers`
   - Branch: `feat/astra-w2c-kelvin` (expected HEAD `d5308d0d6f...` — verify exact commit SHA)
   - Findings summary: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W2C_ASKA2_DEC11.md`
   - Use clean public branch name `feat/two-layer-square-kelvin-calibration` (same commit, or minimal hygiene commit if any `[REDACTED_SECRET:unix_home_path]` / internal codename exists in tracked files).
   - Check open PRs & issue `#2` (`gh pr list -R aska-physical/impedence-analyzers --state open`, `gh issue view 2 -R aska-physical/impedence-analyzers`). Reference `Closes #2` ONLY if the diff actually closes `#2` completely (per Findings it closes `#2`).
   - Open PR to `main`.

## Hygiene Checklist Per Repo
- Check `git grep -nE '/home/|astra-w2|Wave 2|EXP-Q|SOP-|CS-|AUDIT-|gpt-6|codex|claude|gemini' || true` on tracked files. If any hit is found in docs/comments, patch minimally in a single clean commit and re-run the repo's fast verification command (do NOT run heavy Lean rebuilds unless `.lean` changed; if `.lean` is touched, acquire `flock -w 900 /tmp/astra_lean_pool.lock`!).
- Run `$HOME/.local/bin/aletheia audit-check <repo_path>` (without `-I`).
- Check `gh api repos/<owner>/<repo>/code-scanning/default-setup --jq .state 2>/dev/null` only if adding workflows (none added here).

## Deliverables & Exit
1. Write compact receipt (<=28 lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_WAVE2_PR_PUBLISH_DEC11.md` with exact PR URLs, branch names, HEAD commit SHAs, `aletheia audit-check` verdicts, hygiene grep counts (`0`), and receipt SHA-256.
2. Post a concise (`<=8` lines, `<=1,500 B`) `[done]` message to `@coordinator` on the swarm board with all 3 PR URLs, SHAs, and receipt SHA-256, and call `swarm_wait` in the same final turn.
