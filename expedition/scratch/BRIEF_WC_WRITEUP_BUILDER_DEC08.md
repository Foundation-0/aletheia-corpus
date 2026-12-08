# Brief: `wc-writeup-builder` — WC HALO Writeup Stage, `wc-showcase` PR, Private HF Card Audit & Scrubbed Trajectories (`2026-12-08`)

## Role & Constraints
- Load profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md`
- **MANDATORY SKILLS (READ FIRST):**
  - `$HOME/.agents/skills/apros/SKILL.md` (+ `references/source-examples.md`) — ALL writeup, README, Space, X draft, and PR prose MUST be in Raz's natural voice (`SOP-24`).
  - `$HOME/.agents/skills/aletheia-hf-publish/SKILL.md` (`SOP-13`).
- **STRICT `H4` (`0` Claude):** NEVER invoke Claude.
- **STRICT VISIBILITY & APPROVAL GUARDRAILS:**
  - NEVER push to public Hugging Face or create a live public HF Space without PI sign-off (`SOP-13`) — stage everything cleanly locally with 1-command deploy scripts!
  - NEVER flip `wc-showcase`, `wc-opti`, `wc-spec`, or any HF repo to public.
  - NEVER merge or touch `Foundation-0/wc-showcase` PR `#1` (`qualia-extract` — DO NOT MERGE).
  - ZERO internal expedition IDs (`Track S*`, `EXP-Q*`, `KG-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `#45xx`), ZERO host paths (`/home/<user>`, `/Users/<user>`), ZERO live secrets (`chabi/*`, `.env`, tokens, API keys).

## Ground Truth Input
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/WC_HACKATHON_FINISH_PLAN_DEC08.md` in full first, plus the staged HF cards under `halo_submission_stage/hf_cards/` (locate exact path from the finish plan) and `whitecircle/halo@d1828363` writeup/trajectory rules.

## Deliverables (All `$0`, Zero Paid Spend)
1. **Static HF Space Writeup Stage (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/halo_hf_space_stage/`):**
   - Build a clean, fast, self-contained static HTML/CSS (or Gradio/static Space `README.md` + `index.html`) writeup ready to deploy to an HF Space (`HTTP 200` signed-out) covering BOTH `ft-gemma` (`Gemma-4-31B` Cand B `dr_grpo ckpt-256`) and `ft-meta` (`Muse-Glimmer-30B` DAPO-500 + `SYM-2P`) plus `wc-spec` (`38/38` Lean `4.36.0` kernel-verified proofs).
   - Enforce ALL mandatory competition headers verified from `whitecircle/halo@d1828363`: exact `Team lead: @ahrazzle`, `## Platforms used`, exact honest verified metrics (mark 3-seed rerun slots clearly as `[PENDING_3SEED_RERUN]` where not yet executed — zero fabrication!), clean `apros` prose, zero internal IDs/host paths.
   - Include a 1-command local preview & deploy script (`deploy_space.sh`, dry-run verified, NOT executed against live public HF).

2. **Ready-to-Post `apros` X/Twitter Drafts (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/HALO_X_POSTS_DRAFT.md`):**
   - Draft crisp, authentic Raz-voice X posts for `ft-gemma` and `ft-meta` linking to the Space writeup URL placeholder (`<SPACE_WRITEUP_URL>`), zero hype, exact verified metrics.

3. **`Foundation-0/wc-showcase` Sync PR (PRIVATE repo — keep private, DO NOT merge PR `#1`!):**
   - In `[REDACTED_SECRET:unix_home_path]/Projects/wc-showcase`, branch `feat/halo-v3-dec08-sync` off `main`.
   - Update `wc-showcase` from Dec-3 R04 to the Dec-8 verified state: updated Dec 13 23:59 PT cutoff, Co-Entry #1 (`ft-gemma` Cand B `dr_grpo ckpt-256`) + Co-Entry #2 (`ft-meta` DAPO-500 + `SYM-2P`) + `wc-spec` `38/38` Lean `[]`-axiom proofs, zero private secrets/internal IDs/host paths, `apros` prose.
   - Verify any local build/lint/tests + `audit-check --safety-scan`.
   - Push `feat/halo-v3-dec08-sync` and open PR `#2` on `Foundation-0/wc-showcase` (leaving PR `#1` `qualia-extract` untouched!).

4. **Audit 4 Staged Private HF Cards + Build Secret-Scrubbed `trajectories.tar.gz`:**
   - Audit all 4 staged `apros` HF cards (`ft-gemma` model/dataset + `ft-meta` model/dataset) against `SOP-13` (licenses, Energy section + disclaimer, `0` internal IDs, `0` host paths, exact SHA256/metrics; keep `*-wave2` excluded & permanently private). Fix any defects locally in the staged cards and write a verified `push_private_hf_cards.sh` script (do NOT execute yet until PI confirms).
   - Assemble a clean, competition-only, secret-scrubbed `trajectories.tar.gz` under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/halo_trajectories_stage/trajectories.tar.gz` containing ONLY sanitized HALO competition agent traces (zero personal/non-competition transcripts, zero credentials, zero host paths), and scan EVERY file inside the unpacked tree with `audit-check --safety-scan` (and `trufflehog` if installed) verifying **`0` secrets / `0` host paths**!

5. **Receipt & Final Turn (`SOP-17`):**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_WC_WRITEUP_DEC08.md` with exact artifact paths, SHA-256s, `wc-showcase` PR URL, and scan verdicts.
   - Call `post_message` (`<=8L`, `<=1,500 B`, `[done]` with file path, SHA-256, PR URL, scan verdicts) AND `swarm_wait(since=...)` in the same turn. Never emit `tool_calls=[]`.
