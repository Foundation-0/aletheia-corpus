# Brief: `sili-vertical-pub-prep` — Clean Public-Release Sanitization & Verification of `Moissanite-Labs/sili-vertical` (`$0`)

Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` AND load mandatory global skill **`apros`** (`$HOME/.agents/skills/apros/SKILL.md` + `references/source-examples.md`, or `$HOME/.gemini/config/skills/apros/SKILL.md`) BEFORE drafting ANY external prose (`README.md`, repo description, Issue `#1`, commit messages)!

## Authorization & Strict Guardrails
- PI explicitly approved flipping `Moissanite-Labs/sili-vertical` public (`isPrivate: false`), contingent on **zero leaks in full git history, zero internal IDs, `apros` prose, and blinded pre-flip audit PASS (`SOP-14`)**.
- **DO NOT flip `isPrivate: false` in this worker!** Prepare and verify the clean local branch + sanitized staging state, keeping the repo `isPrivate: true` until our blinded pre-flip council certifies `PASS (0 P0 | 0 P1)`!
- **DO NOT touch** `$HOME/Projects/expedition/scratch/track2b_v2/` (used concurrently by `run-track2b-stage2`) or `$HOME/Projects/expedition/scratch/eka1_adapter/`.
- **ZERO local GPU/weight loads (`WEIGHTS=0`, `ELF=0`, `PYCACHE=0`).**

## Objectives (`$0`)
1. **Audit & Archive Current State:**
   - Record current commit SHAs of `main` (`d092a47b`) and `feat/track2b-v5-adapters` (`7471182f`) plus a backup tag/bundle in `$HOME/Projects/expedition/scratch/sili_vertical_prepub_backup.bundle` (OUTSIDE the repo!) so zero history is ever lost.
   - Inventory EVERY leak caught by `#6613` and full `git log --all -p` scan (`#6463/#6468/#6469`, `EXP-CAUSAL-ENDOCRINE-FV-WSC`, `CausalEndocrineGate.lean:6`, `feat/track2b-v5-adapters`, `Track 2B`, `SOP-*`, `CS-*`, `KG-*`, `AUDIT-*`, `[REDACTED_SECRET:unix_home_path]`, private HF repo names if not yet public, secrets, tokens).
2. **Integrate Audited `.slqw v5` Adapters & Scrub Working Tree:**
   - Bring the audited Track 2B `.slqw v5` runtime/adapter suite cleanly onto the public release tree (integrating `feat/track2b-v5-adapters` cleanly without any internal/scratch/private identifiers!).
   - Scrub EVERY internal ID (`Track *`, `EXP-*`, `KG-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `#6xxx`), host path (`[REDACTED_SECRET:unix_home_path]`), and internal reference from all source files, Lean files (`CausalEndocrineGate.lean`, etc.), tests, comments, workflows, and docs.
   - Draft a crisp, publication-grade **`README.md`**, GitHub repo description, and clean Issue `#1` replacement text using **`apros`** (British spelling, Raz's voice, causal density, honest `Law 4` scope/oracle tags, zero stock founder/researcher hype, zero internal IDs!). Save proposed Issue `#1` body to `$HOME/Projects/expedition/scratch/SILI_VERTICAL_PUBLIC_ISSUE1.md` (do NOT overwrite remote git history or flip public yet — prepare clean orphan branch `release/public-clean` locally so the blinded audit can inspect the exact byte-for-byte tree & commit log before force-push + flip!).
3. **Full Verification Gates (`release/public-clean` branch):**
   - `git log release/public-clean -p` full-history leak scan: **`0`** internal IDs, **`0`** host paths, **`0`** secrets, **`WEIGHTS=0`**, **`ELF=0`**, **`PYCACHE=0`**.
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/sili-vertical --safety-scan --include-host-hygiene` **`PASS`**.
   - Lean `4.36.0` verification (`17/17 []` + `leanchecker --fresh RC=0`, zero `sorry`/non-standard axioms).
   - C11/CUDA test suite (`ASan+UBSan PASS`, `sass-audit <=48 regs LDL/STL=0`, Python `3x -I -B` bit-exact).
   - Verify `.github/workflows/` CodeQL default-setup check (`gh api repos/Moissanite-Labs/sili-vertical/code-scanning/default-setup --jq .state 2>/dev/null`) so CI stays green!
4. **Receipt & Final Turn (`SOP-17`):**
   - Write `$HOME/Projects/expedition/scratch/SILI_VERTICAL_PUB_PREP_RECEIPT.md` with exact branch SHA, leak-scan `0/0` counts, Lean/SASS/`3x -I` hashes, backup bundle path, and `apros` checklist.
   - Post `<=8L / <=1,500 B` `[done]` message to `@coordinator` + `swarm_wait`.
