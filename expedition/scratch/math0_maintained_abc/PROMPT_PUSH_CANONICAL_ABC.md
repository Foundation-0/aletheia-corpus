# Final Step: Verify Precompiled `AbcImproved` Oleans, Write `apros` Docs & Open PR on `Foundation-0/math0`

ALL Lean modules in `/tmp/wt_math0_abc_improved/studies/abc-improved/lean/` are ALREADY compiled into `/tmp/abc_improved_olean/` (`AbcImproved.olean`, `AbcImproved/*.olean`, `Consequences/*.olean`, `Effective/*.olean`). Do NOT recompile unless a check fails!

## Fast Steps (Work in `/tmp/wt_math0_abc_improved`)
1. Verify all `.olean` modules in `/tmp/abc_improved_olean/` (setting `LEAN_PATH="/tmp/abc_improved_olean:[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/repo/.lake/build/lib/lean"`):
   - Run `timeout 45 $HOME/.local/bin/leanchecker -v <Module>` (NEVER `--fresh`!) in ONE single bash loop over every module in `/tmp/abc_improved_olean` (exit `0`). Keep all shell verification under 90 seconds total!
   - Run a single short `#print axioms` scratch script checking every exported theorem (confirm subset of `[propext, Classical.choice, Quot.sound]`), and grep `studies/abc-improved/lean/` confirming `0` `sorry`/`admit`/`axiom `/`native_decide`/`unsafe`.
   - Run `3x R4` on all `.py` files in `studies/abc-improved/scripts/` (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) and confirm `0` bare `assert`s.
2. Delete `studies/abc-improved/.lake` and `/tmp/abc_improved_olean` so ZERO build artifacts get staged.
3. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and write `studies/abc-improved/README.md` and `studies/abc-improved/CHANGELOG.md` in crisp, grounded `apros` prose:
   - Canonical home for our maintained improved `abc` proof since `lsernau/abc-lean` (`6b1a33c`, Apache-2.0) is not accepting contributions.
   - Version table: v0 upstream $\exp(2^{2^{12n+89}})$ -> v1 verified `AbcImproved.abc_explicit_sharp` $\exp(2^{2^{\lfloor 23n/2 \rfloor + 84}})$ -> v2+ open roadmap targets (Witt `2^35`, aux poly `j=2900`).
   - Honest prior-art note on qualitative finiteness in `lsernau/abc-lean` and unconditional Beal in `openai/math`.
   - Exact module/theorem inventory and build/verification commands.
4. Run strict zero-leak scan across ALL files in `studies/abc-improved/` (`0` hits for `[REDACTED_SECRET:unix_home_path]`, `LPI-`, `SOP-`, `CS-`, `W2-`, `EXP-`, `Astra`, `Mistral`, `Claude`, `Gemini`, `Codex`, `vibe`, `qwen`, `aletheia` case-insensitively).
5. Commit on `feat/canonical-abc-improved`, push to `Foundation-0/math0`, and open the PR via `gh pr create --repo Foundation-0/math0 --base main --head feat/canonical-abc-improved ...` (in `apros` prose, noting cleanly that it consolidates and supersedes the sharpened-`abc` and effective-bounds pieces from `#190` and `#196`).
6. Remove `/tmp/wt_math0_abc_improved` cleanly (`git worktree remove` or `rm -rf` + `git worktree prune`).
7. Write a compact receipt (`<= 35 lines`, max 150 chars/line) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_maintained_abc/PR_RECEIPT_CANONICAL_ABC.md` with PR URL, commit SHA, module count, axiom/leanchecker status, Python `3x R4` status, and leak-scan count (`0`).
