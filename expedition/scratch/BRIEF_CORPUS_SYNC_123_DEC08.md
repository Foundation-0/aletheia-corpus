# Brief: `corpus-sync-123` — `SOP-8` Dec-08 Harvest Sync to `Foundation-0/aletheia-corpus` (`2026-12-08`)

## Role & Constraints
- Load profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/corpus-compiler.md`
- Load skill: `$HOME/.agents/skills/apros/SKILL.md` (mandatory for PR title/body, `SOP-24`).
- **STRICT `H4` (`0` Claude):** NEVER invoke Claude.
- **STRICT ISOLATION / PRIVACY GUARDRAILS:**
  - Verify `Foundation-0/aletheia-corpus` visibility and current `origin/main` first (`git fetch origin`). Branch cleanly off latest `origin/main` (e.g., `corpus-sync-123-dec08-harvest`) so there are **ZERO merge conflicts** (note: check whether any open PR exists on `aletheia-corpus` before branching/pushing so we don't duplicate or conflict with an open sync PR!).
  - **ZERO private White Circle competition code/transcripts/trajectories** (`wc-opti`, `wc-spec`, `wc-showcase`, `halo-private`, `halo_trajectories_stage`) in the compiled corpus!
  - **ZERO Meta `HOLD_PRIVATE_TOS` `0600` raw API outputs** (`meta_sam31*`), **ZERO live secrets** (`chabi/*`, `.env`, tokens, API keys), **ZERO host-path literals** (`/home/<user>`, `/Users/<user>`), **`WEIGHTS=0`**, **`PYCACHE=0`**.
  - **Do NOT touch `GAP-01` history** (that's PI credential rotation); ensure the new sync commit itself has `0` secrets in `SECRET_SCRUB_RECEIPT.json` and `audit-check --safety-scan`.

## Mission (`SOP-8`)
Run the deterministic secret-scrubbed corpus compiler to sync the entire verified Dec-08 expedition harvest (Cycles 8–12, Portals 539–548, `Theta` PR `#1`/Issue `#2` & `S^{127}` probe, `siliquant#144`/`#145` & `HF_GEMMA_AUDIT_DEC08.md`, `SubQ 4M` retroactive weave `53/53` oracle cert, `GSI` 5-repo Lean audit, `Stepanov` toy cert, `gravity#32`, `0ld-ways#3`, and updated ledgers/crystals) into `Foundation-0/aletheia-corpus`.

## Mandatory Gates (`RC=0`)
1. Run `3x` deterministic verification (`-I -B --verify-only` or compiler's exact 3x check) confirming bit-exact reproducibility.
2. Run `sha256sum -c SHA256SUMS` (`RC=0`, `0` failures).
3. Verify `SECRET_SCRUB_RECEIPT.json` reports **`0` secrets** AND run `aletheia audit-check --safety-scan` (`0` leaks/paths).
4. Verify `git diff --stat origin/main` has `0` conflicts, `WEIGHTS=0`, `PYCACHE=0`, and zero private WC competition code.
5. Push branch cleanly and open (or update if an open draft sync PR exists) a clean `apros` PR on `Foundation-0/aletheia-corpus`.

## Final Turn (`SOP-17`)
- Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_CORPUS_SYNC_123_DEC08.md` (`<=25L` receipt with PR URL, commit SHA, file delta count, `3x` verify SHA, `sha256sum -c` & `SECRET_SCRUB_RECEIPT.json` verdicts).
- Call `post_message` (`<=8L`, `<=1,500 B`, `[done]` with file path, SHA-256, PR URL, SHA, verdicts) AND `swarm_wait(since=...)` in the same final turn. Never emit `tool_calls=[]`.
