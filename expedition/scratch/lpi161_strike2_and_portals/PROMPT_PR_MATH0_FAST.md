Finish opening the `Foundation-0/math0` PR from `/tmp/wt_math0_tropical_erdos311` (branch `feat/tropical-farkas-z5-and-erdos311-crossing`). Complete in <= 120 seconds!

CRITICAL TIP (DO NOT RUN `lake build` OR DOWNLOAD MATHLIB IN THE WORKTREE):
1. First `rm -rf /tmp/wt_math0_tropical_erdos311/studies/erdos-open-progress/erdos-311/lean/.lake` (and any `.lake` under `studies/tropical-farkas-z5/`).
2. Verify the committed `.lean` files in `/tmp/wt_math0_tropical_erdos311` using the ALREADY-BUILT Mathlib `LEAN_PATH` from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/peel_311_astra/lean` (same fast pattern as `math_resurrections/replay_lean.sh`, takes ~20s total!):
   ```bash
   dest=$(mktemp -d)
   export LEAN_PATH="$dest:$(cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/peel_311_astra/lean && lake env printenv LEAN_PATH)"
   # compile and fresh-check each new .lean file in /tmp/wt_math0_tropical_erdos311 with:
   # lean +leanprover/lean4:v4.33.1 -o "$dest/<ModName>.olean" <path.lean>
   # leanchecker +leanprover/lean4:v4.33.1 --fresh -v <ModName>
   ```
   (Ensure zero `sorry`, zero `admit`, zero custom `axiom`s; clean up `$dest` after.)
3. Run BOTH Python verifiers inside `/tmp/wt_math0_tropical_erdos311` under full `3x R4` (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) and confirm 0 bare `assert`s + identical stdout.
4. Check `rg` across all added/modified files in `/tmp/wt_math0_tropical_erdos311` for ZERO matches of `LPI-|SOP-|CS-|FB-|EXP-|Track S|AUDIT-|[REDACTED_SECRET:unix_home_path]|codex|astra|mistral|vibe|gemini|claude`.
5. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` briefly if needed for PR prose. Make sure `studies/tropical-farkas-z5/README.md` and `studies/erdos-open-progress/erdos-311/` docs clearly state honest scope (attributing prior `#185` bound for Erdős #311 without claiming an improved upper bound).
6. Stage ONLY tracked source files (NEVER `.lake/`!), commit, `git push -u origin feat/tropical-farkas-z5-and-erdos311-crossing`, open the PR with `gh pr create --repo Foundation-0/math0`, and remove the worktree (`git -C [REDACTED_SECRET:unix_home_path]/Projects/math0 worktree remove --force /tmp/wt_math0_tropical_erdos311`).
7. Write a <=15-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi161_strike2_and_portals/math_resurrections/PR_RECEIPT_MATH0.md` with PR URL, commit SHA, files, 3x R4, and Lean fresh-checker receipts.
