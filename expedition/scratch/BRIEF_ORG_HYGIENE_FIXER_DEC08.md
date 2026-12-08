# Brief: `org-hygiene-fixer` — Surgical Org PR Fixes (`siliquant#143` + `gravity` D5 Law-4 + `0ld-ways#2`) (`2026-12-08`)

## Role & Constraints
- Load profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md`
- **MANDATORY SKILL:** Read `$HOME/.agents/skills/apros/SKILL.md` before writing ANY PR title/body/comment or README prose (`SOP-24`).
- **STRICT `H4` (`0` Claude):** `siliquant` is quantization; NEVER invoke Claude.
- **Public Org PRs (`SOP-11b`):** Open clean PRs on our own org repos (`Moissanite-Labs/siliquant`, `Foundation-0/gravity`, `Foundation-0/0ld-ways`) — NEVER force-push or clobber existing feature branches, NEVER push to HF, NEVER touch 3rd-party repos.
- **Zero Leaks:** `0` secrets, `0` host paths (`/home/<user>`, `/Users/<user>`), `0` internal expedition IDs (`Track S*`, `EXP-Q*`, `SOP-*`, `CS-*`, `AUDIT-*`), `PYCACHE=0`.

## Deliverables
1. **`Moissanite-Labs/siliquant#143` (`exp/gemma-27b-1e`):**
   - Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/HF_GEMMA_AUDIT_DEC08.md` to get the exact defects in `siliquant#143` (`experimenter-m1.md` `L555, L576` 2 macOS user-home host-path leaks; false `siliquant llama.cpp fork` / `434 F16 attention matrices` / `block-hadamard` / `560 weights per ball` statements; 3 doc/math typos at `L118, L360-361, L273/412/512`).
   - Clone or work in an isolated worktree of `Moissanite-Labs/siliquant` based on `origin/exp/gemma-27b-1e`. Create a clean non-destructive branch `fix/pr143-host-paths-and-gguf-spec`, apply the surgical fixes, run `audit-check --safety-scan` (`0` leaks/paths) and existing CPU unit tests (`3x -I -B`), push the branch, and open a clean `apros` PR targeting **`exp/gemma-27b-1e`** (so `#143` gets the fixes cleanly without force-pushing the MacBook branch!). Also post a brief `apros` comment on `#143` linking to the fix PR and summarizing the verified binary GGUF header facts.

2. **`Foundation-0/gravity` (`D5` Law-4 Honesty Fix from `subq-4m-weaver` `#7289`):**
   - Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/SUBQ_4M_RETRO_WEAVE_DEC08.md` section `D5` and verify the exact primary evidence in `Foundation-0/gravity` (`README.md:L1-40` + the disjoint KiDS-1000 `d_s=0.94`, `chi^2=75.5` vs `31.5` source files/results inside `Foundation-0/gravity` or `frontier_portals.md:L240`).
   - Open a clean `apros` PR against `main` on `Foundation-0/gravity` (branch `docs/readme-kids1000-law4-caveat`) adding the honest disjoint KiDS-1000 caveat directly next to the `README.md:L12` headline claim (exact verified numbers, zero internal IDs/host paths).

3. **Quick Triage Check on `Foundation-0/0ld-ways#2` (`CYA-GAP-03` `check.yml:38`):**
   - Inspect `Foundation-0/0ld-ways#2` CI failure (`check.yml:38`) from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/ORG_DELTA_DEC08_REPORT.md`. If it is a clean, self-contained fix, open/post the exact minimal patch; if it touches contested teammate design, just post a crisp diagnostic comment and log in the findings receipt.

4. **Receipt & Final Turn (`SOP-17`):**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ORG_HYGIENE_DEC08.md` (`<=30L`, exact PR URLs, SHAs, test & `audit-check` PASS receipts).
   - Call `post_message` (`<=8L`, `<=1,500 B`, `[done]` with file path, SHA-256, PR URLs) AND `swarm_wait(since=...)` in the same final turn. Never emit `tool_calls=[]`.
