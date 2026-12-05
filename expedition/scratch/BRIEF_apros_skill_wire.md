# Assignment: Permanently Install & Enforce `apros` External-Writing Skill Across Aletheia

## PI Standing Order
- Source skill directory: `[REDACTED_SECRET:unix_home_path]/Documents/apros/apros/` (`SKILL.md` + `references/`).
- Mandate: **"to be used on for all external writing. nothing should go out without this."**

## Required Execution Steps
1. **Inspect `apros` & Skill Discovery Conventions:**
   - Read `[REDACTED_SECRET:unix_home_path]/Documents/apros/apros/SKILL.md` and list/read `[REDACTED_SECRET:unix_home_path]/Documents/apros/apros/references/*` (`<=120L` slices).
   - Read `[REDACTED_SECRET:unix_home_path]/.gemini/antigravity-cli/builtin/skills/agy-customizations/SKILL.md` (`<=120L` slices) to confirm the highest-priority user-global skill directory (`$HOME/.agents/skills/` vs `$HOME/.gemini/config/skills/` — notice `aletheia-hf-publish`, `hf-cli`, `superwhisper` live in `$HOME/.agents/skills/` and `omarchy`/`diagnose-crash` live in `$HOME/.gemini/config/skills/`).
   - Install `apros` cleanly into the canonical global skills directory (symlink or clean copy excluding `.DS_Store`; verify `SKILL.md` frontmatter `name`/`description` is valid so Antigravity auto-discovers `apros` in EVERY future session!).
2. **Codify Permanently into Aletheia Rules, Skills & Shipper Profiles (Zero Regression):**
   - Before editing any plugin file, back up touched files to `$HOME/Projects/expedition/scratch/apros_wire_backup/`.
   - Add the mandatory **External Writing Gate (`apros`)** cleanly to:
     1. `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/rules/AGENTS.md` (CRITICAL: verify final size is strictly **`< 24,000 B`**! Currently `23,978 B` — tighten phrasing cleanly with ZERO dropped laws/SOPs/checks so it stays `< 24,000 B`!).
     2. `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/skills/aletheia-research/SKILL.md` (verify strictly **`< 24,000 B`**!).
     3. `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/skills/aletheia-research/QUICK_REFERENCE.md`.
     4. `[REDACTED_SECRET:unix_home_path]/.agents/skills/aletheia-hf-publish/SKILL.md` (mandatory `apros` pass on every HF `README.md` model card / dataset card).
     5. `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/profiles/shipper.md` (if it exists — mandatory `apros` pass on all PRs, issues, READMEs, and external prose).
   - Ensure **ZERO host-path leaks** in committed/public artifacts (use `$HOME/Documents/apros/apros/` or skill name `apros` rather than hardcoded username where appropriate, while referencing the installed skill cleanly!).
3. **Verify Strictly:**
   - Run `agy plugin validate --strict` on `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research` (must PASS!).
   - Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check <path> --safety-scan` on modified plugin docs & your receipt (must PASS!).
   - Run `python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/reanchor_receipt.py` (or check `AGENTS.md` byte size `< 24,000 B` and `SKILL.md` `< 24,000 B`) and verify `test_sop12_guard` passes if present.
   - Verify `apros` `SKILL.md` parses cleanly and contains zero broken relative links to `references/`.
4. **Receipt & Clean Handoff:**
   - Save a concise receipt + a 12-line summary of `apros`'s core writing rules & checklist to `$HOME/Projects/expedition/scratch/APROS_WIRE_RECEIPT.md` (with `sha256sum` and exact byte counts of `AGENTS.md` & `SKILL.md`).
   - Append a concise dated `SOP-12` entry to `$HOME/Projects/expedition/verification/AUDIT_LOG.md` (using atomic EOF append).
   - Final turn: `post_message` (`<=8L`, `<=1500 B`, `[done]`, installed skill path, `AGENTS.md`/`SKILL.md` byte counts, `agy plugin validate --strict` verdict, receipt path + SHA-256) AND call `swarm_wait` in the same turn.
