# Post 6 Verified `apros`-Clean Peer Comments & Next-Wave M1 Max Directive (Our Org Repos)

Post the 6 pre-staged, verified peer responses and next-wave Apple Silicon (M1 Max) ping-pong directive from:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/orda_aska_wave_dec27/posts/`

## Exact 6 Targets (All Our Own Org Repos — `SOP-11b`)
1. `posts/comment_math0_378.md` -> PR comment on `Foundation-0/math0` PR `#378`
2. `posts/comment_interp_39.md` -> PR comment on `Moissanite-Labs/interp` PR `#39`
3. `posts/comment_weft_565.md` -> PR comment on `Moissanite-Labs/weft` PR `#565`
4. `posts/comment_kernels_64.md` -> PR comment on `Moissanite-Labs/kernels` PR `#64`
5. `posts/comment_holosphere_36.md` -> PR comment on `Moissanite-Labs/holosphere` PR `#36`
6. `posts/directive_m1_max_next_wave.md` -> Issue comment on `Moissanite-Labs/kernels` Issue `#52` (`https://github.com/Moissanite-Labs/kernels/issues/52`)

## Mandatory Pre-Post Once-Per-Thread Footer Check & `apros` Gate
Work in a clean scratch copy directory `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/post_orda_dec27` (remove when finished!) so you never mutate `posts/` directly without traceability:
1. For EACH of the 6 target threads, inspect existing body + comments via `gh pr view` / `gh issue view` (`--json body,comments`) to check whether the disclosure string `Automated posting by agentic team with human oversight.` already appears in that thread.
2. **Once-per-thread rule:**
   - If the disclosure ALREADY appears in the thread, strip the trailing `> Automated posting by agentic team with human oversight.` line (and trailing blank line) from the copy to be posted so we NEVER duplicate the disclosure in the same thread!
   - If the disclosure does NOT yet appear in the thread, keep the trailing `> Automated posting by agentic team with human oversight.` line.
3. **Pre-post content & `apros` gate on every staged body:**
   - Verify `0` `/home/` host paths, `0` em-dashes (U+2014), `0` internal IDs (`V1`..`V20`, `LPI-`, `SOP-`, `Track S`, `CS-`, `AUDIT-`, `WHY_PEEL`, `WhyPeel`, `why_peel`), `0` vendor/model/CLI names.
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <body_file> --dupes --strict` on ALL 6 prepared bodies. Confirm **0 failures and 0 warnings** on every single one before posting!
4. **Post all 6 comments** (`gh pr comment <num> --repo <owner/repo> --body-file <file>` for the 5 PRs; `gh issue comment 52 --repo Moissanite-Labs/kernels --body-file <file>` for the M1 Max directive). Capture each exact returned comment URL!
5. **Live Read-Back Verification:**
   - For all 6 newly posted comments, fetch the live comment body back via `gh api` (or `gh pr view` / `gh issue view` last comment), save to `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/post_orda_dec27/live_<name>.md`, and run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <live_file> --dupes --strict` confirming **0 failures, 0 warnings**, and exact disclosure count across the entire thread = 1!
6. **Cleanup & Receipt:**
   - Remove `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/post_orda_dec27` (`rm -rf`) and confirm absent.
   - Write a compact receipt (`<= 28` lines, `<= 2400` bytes!) to:
     `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/orda_aska_wave_dec27/NANO_POST_ORDA_PINGPONG_RECEIPT.md`
     listing Status (`PASS`/`FAIL`), all 6 exact live comment URLs, whether footer was stripped (once-per-thread count verified `= 1`), pre-post + live read-back `apros` gate results (`0/0` each), and cleanup confirmation.

Never run `pkill`, `killall`, or `leanchecker --help`.
