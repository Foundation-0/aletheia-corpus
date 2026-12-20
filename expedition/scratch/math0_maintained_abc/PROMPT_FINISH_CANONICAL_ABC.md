# Continuation: Finish Verification, `apros` Docs & PR Push for `studies/abc-improved/` in `Foundation-0/math0`

The previous worker already set up `/tmp/wt_math0_abc_improved/studies/abc-improved/` with `LICENSE`, `NOTICE`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `lean/`, and `scripts/`, then hit the turn limit right before final verification, docs, and push.

## Steps (Work directly in `/tmp/wt_math0_abc_improved`)
1. Inspect `studies/abc-improved/lean/` and `studies/abc-improved/scripts/` to see what is already compiled/refactored. Check `git branch` in `/tmp/wt_math0_abc_improved` (ensure it's `feat/canonical-abc-improved` off `origin/main`).
2. Complete Lean 4 verification on EVERY `.lean` file in `studies/abc-improved/lean/` using Lean `v4.36.0` and prebuilt oleans from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/repo/.lake/build/lib/lean` (do NOT rebuild Mathlib from scratch!):
   - Compile all `.lean` files into a temporary `/tmp/abc_improved_olean` build dir (exit `0`).
   - Run `$HOME/.local/bin/leanchecker -v` on every compiled module (exit `0`).
   - Run `#print axioms` on every public top-level theorem confirming ONLY subset of `[propext, Classical.choice, Quot.sound]`, plus grep confirming `0` `sorry`/`admit`/`axiom `/`native_decide`/`unsafe`.
   - Run `3x R4` checks on every Python script in `studies/abc-improved/scripts/` (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) and confirm `0` bare `assert`s.
3. Delete `studies/abc-improved/.lake` and `/tmp/abc_improved_olean` (NEVER commit `.lake/` or `.olean` files; verify `git status` shows only clean source/doc/config files).
4. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and write crisp, grounded `apros` prose for:
   - `studies/abc-improved/README.md` (canonical home for our maintained improved `abc` formalization since `lsernau/abc-lean` is not accepting contributions; version table v0 upstream $\exp(2^{2^{12n+89}})$ vs v1 verified $\exp(2^{2^{\lfloor 23n/2 \rfloor + 84}})$ vs v2+ open targets; exact module & theorem inventory; honest prior-art note referencing `lsernau/abc-lean` qualitative finiteness and `openai/math` unconditional Beal; clear Lake build & `leanchecker` instructions).
   - `studies/abc-improved/CHANGELOG.md` (v0 upstream baseline -> v1 consolidated sharpened release -> v2+ roadmap).
5. Run a strict zero-leak scan across ALL files in `studies/abc-improved/`:
   - `0` matches for `[REDACTED_SECRET:unix_home_path]`, `LPI-`, `SOP-`, `CS-`, `W2-`, `EXP-`, `Astra`, `Mistral`, `Claude`, `Gemini`, `Codex`, `vibe`, `qwen`, `aletheia` (case-insensitive check on model names & internal IDs!). Also ensure no leftover `Astra` namespace or file names remain!
6. Commit cleanly on `feat/canonical-abc-improved`, push to `Foundation-0/math0`, and open the PR via `gh pr create --repo Foundation-0/math0 --base main --head feat/canonical-abc-improved ...` (in `apros` prose, noting cleanly that it consolidates our sharpened `abc` proof and effective consequences from `#190` and `#196` into one canonical versioned home for ongoing improvements).
7. Remove `/tmp/wt_math0_abc_improved` cleanly (`git worktree remove` from the main `math0` repo or `rm -rf` + `git worktree prune`).
8. Write a compact receipt (`<= 35 lines`, max 150 chars/line) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_maintained_abc/PR_RECEIPT_CANONICAL_ABC.md` with PR URL, commit SHA, exact file count, verified Lean module + axiom + `leanchecker -v` summary, Python `3x R4` summary, and leak-scan count (`0`).
