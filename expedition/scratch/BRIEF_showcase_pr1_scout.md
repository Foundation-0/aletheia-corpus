# Worker Brief: `showcase-pr1-scout` (Full Read-Only Excavation of `Foundation-0/wc-showcase` PR `#1`)

Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` first.
Zero local GPU usage. **STRICTLY READ-ONLY on GitHub** (DO NOT merge, close, push, or comment on PR `#1` yet!). Check `isPrivate` and zero secret/host-path leaks (`$HOME` only in written docs).

## Task (`SOP-9` Full-Branch & Open-PR Excavation)
1. Inspect `Foundation-0/wc-showcase` PR `#1` (`gh pr view 1 -R Foundation-0/wc-showcase ...`, `gh pr diff 1 -R Foundation-0/wc-showcase`, plus any PR comments/reviews and all non-`main` branches of `Foundation-0/wc-showcase`!).
2. Extract and analyze EVERY substantive addition/change in PR `#1`:
   - Author, branch name, commit SHAs, file list, exact diff summary, mergeability vs `main` (`c027fc8a7ad7`).
   - What exact data, UI/UX, architecture, narrative, metrics, interactive visualizations, or insights PR `#1` introduces!
   - Cross-check any numerical claims/metrics in PR `#1` against our verified `wc-opti` (`R01..R05`) & `wc-spec` (`R01..R04`) ground truth (flag any discrepancy, stale metric, or broken assumption honestly!).
   - Verify hygiene: zero secrets, zero host paths, zero weights/binaries, zero broken JSON/JS syntax.
   - Check how PR `#1` fits cleanly with our upcoming **v2.2 (`wc-opti` R05 + `wc-spec` R05 + `784` Lean thms + *Proof-Carrying Loom* / Dec 13 HALO centerpiece)** — and draft a concise, appreciative, high-signal technical feedback comment for the author (do NOT post yet!).
3. Write full excavation report to `$HOME/Projects/expedition/scratch/WC_SHOWCASE_PR1_EXCAVATION.md`.
4. Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check "$HOME/Projects/expedition/scratch/WC_SHOWCASE_PR1_EXCAVATION.md" --safety-scan --include-host-hygiene` (`0` findings!).

## Done Criteria & Handoff (`SOP-17`)
Post `<=8` lines (`<=1,500 B`) `[done]` to `@coordinator` with: PR `#1` author/title/branch/diff stats/mergeable state, top 3–4 substantive contributions & valuable findings in PR `#1`, metric parity & hygiene check result, merge recommendation (`CLEAN MERGE` / `MERGE + SYNC` / `NEEDS FIX`), `audit-check 0`, and `WC_SHOWCASE_PR1_EXCAVATION.md` SHA-256. End final turn with `post_message` + `swarm_wait`.
