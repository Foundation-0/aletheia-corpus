# Brief: scout-wc-spec-pr4 (Read-Only Deep Excavation of `Foundation-0/wc-spec` PR `#4`)

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/scout.md` first.

## Strict Safety & Read-Only Rules
- Verify `isPrivate == true` on `Foundation-0/wc-spec`.
- **100% READ-ONLY on GitHub and `$HOME/Projects/wc-spec`!** Do NOT comment, review, approve, merge, push, or modify any files in `$HOME/Projects/wc-spec` (other workers read it!).
- Inspect PR `#4` via `gh pr view 4 -R Foundation-0/wc-spec --json ...` and `gh pr diff 4 -R Foundation-0/wc-spec` (or an isolated temporary clone/worktree inside `$HOME/.cache/aletheia-snaps/wc_spec_pr4/` that you delete cleanly before exiting so `SNAP_GONE=1`).
- **Strict `H4` & Privacy:** Private competition repo — ZERO external non-ZDR calls, ZERO Claude, ZERO public leaks, ZERO secret printing!

## Deep Excavation Checklist
1. Extract PR `#4` metadata: title, author, head branch, base branch, `headRefOid`, commit list, changed files & line stats, PR body/comments, CI/checks status, mergeability (`mergeable`/`mergeStateStatus`), and whether it conflicts with `main@a40404c49370`.
2. Read the actual code, scripts, proofs, data schemas, and reports in PR `#4` (`<=120L` slices via `rg -n`):
   - What exact scientific / engineering / algorithmic contribution does PR `#4` bring (e.g. corpus, verifier, Lean tactics, RL/SFT objective, eval harness, training recipe, benchmark results)?
   - Run lightweight local CPU verification in the isolated temp copy if safe (`0` local GPU, `0` weight pulls, `0` Modal spend — e.g., syntax/unit tests/`pytest`/Lean build if small and pure CPU, `nice -n 10`).
   - Check for any subtle bugs, edge cases, axiom leaks (especially `grind` or bare `omega` `∧`-leaks!), truncation limits, data leaks vs the `120` unseen eval problems (`fp=5cf85359603e9b0c...`), or scope gaps!
3. **Convergence Map (`SOP-19` & `wc-spec` Round 05):**
   - Map exact synergies and exact integration plan between PR `#4` and our Round 05 breakthroughs (`Stage-4 QRat/T2/T3 corpus`, `EXP-P396` `CISPO` anti-collapse RL, `EXP-P400` `G10_BBP` spectral early stopping, `EXP-P393-P395` `NO grind` + `constructor <;> omega` zero-choice rule, `2048`-tok Riccati, `P382`/`P385`/`P390`)!
4. Write a clean, comprehensive report `$HOME/Projects/expedition/scratch/WC_SPEC_PR4_EXCAVATION.md` + run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check "$HOME/Projects/expedition/scratch/WC_SPEC_PR4_EXCAVATION.md" --safety-scan --include-host-hygiene` (`0` findings), remove temp clone (`SNAP_GONE=1`).

## Done Contract
Call `post_message` (`<=8L`, `<=1500 B`, `[done]`, PR `#4` summary/author/branch/commits/files, headline results/contributions, bugs/risks caught, Round 05 convergence plan, report path + SHA-256, `SNAP_GONE=1`) and `swarm_wait(since=<head>)` in the SAME final turn.
