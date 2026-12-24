# Brief: `corpus-sync-124` (`SOP-8` Secret-Scrubbed Corpus Sync — Dec-08 Wave Close)

- **Role:** Ephemeral Tier-B Corpus Compiler (`gemini-4-hydrogen-xhigh`, strict `H4` `0`-Claude, CPU-only). Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/corpus-compiler.md` first (`<=120L` slices).
- **Mission:** Sync `Foundation-0/aletheia-corpus` through board `#7318` (capturing `SOP-26`/`CS-36` Pure-`Init` Lean + hook, `P539..P548` deep convergence, `Foundation-0/math0#82` `U-4` `242/242 []` Lean PR, and `@kaizen-core` Cycles 13–15 ledgers/crystals).
- **Branch Strategy (Zero Conflicting PRs):**
  - Check open PR `#5` on `Foundation-0/aletheia-corpus` (`gh pr view 5 --repo Foundation-0/aletheia-corpus --json state,headRefName,mergeable`).
  - If PR `#5` is still `OPEN`, cleanly compile & update PR `#5`'s existing head branch (no duplicate conflicting PR!) and update PR `#5` description in `apros` prose (`$HOME/.agents/skills/apros/SKILL.md`). If PR `#5` is already `MERGED`/`CLOSED`, open a fresh clean PR off `main`.
- **Hard Privacy & Security Exclusions (ZERO EXCEPTIONS):**
  - **ZERO** secrets, API keys, tokens, `chabi/*`, `.env`, SSH keys, or `/home/<user>` paths.
  - **ZERO** White Circle HALO private competition files (`halo-private`, `wc-opti`, `wc-spec`, `wc-showcase`, `halo_trajectories_stage`, `halo_hf_space_stage`, `HALO_X_POSTS_DRAFT`, `FINDINGS_HALO_*`, `WC_HACKATHON_*`).
  - **ZERO** Meta `HOLD_PRIVATE_TOS` `0600` raw outputs.
  - **ZERO** model weights (`WEIGHTS=0`, `PYCACHE=0`).
- **Verification Gates (ALL Mandatory):**
  1. Run the secret-scrubbed corpus compiler `3x -I -B --verify-only` (bit-exact receipt).
  2. `sha256sum -c SHA256SUMS` `100% OK`.
  3. `SECRET_SCRUB_RECEIPT.json` confirms `0` secrets, `0` WC private leaks, `0` Meta raw leaks.
  4. `aletheia audit-check --safety-scan` PASS on changed files.
  5. Verify PR is `OPEN/MERGEABLE/CLEAN` via `gh pr view`.
- **Deliverable:** Write `<=25L` `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_CORPUS_SYNC_124_DEC08.md` (PR URL, branch/commit SHA, file count delta, `3x --verify-only` + `SHA256SUMS` + `SECRET_SCRUB_RECEIPT` verdict, `0` private/secret leaks), then post `<=8L/<=1500B` `@coordinator [done]` with file path + SHA-256 and immediately call `swarm_wait` (0 `tool_calls=[]`).
