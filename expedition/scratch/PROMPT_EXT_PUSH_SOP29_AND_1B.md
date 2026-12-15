[SOP-11c Fast Validation & Push (< 3 min): SOP-29 -> aletheia#156 + Track 1B -> incentre-lattices Draft PR]
Hard constraints: PRIV=0, H4, 0 chabi/ access, 0 host-path leaks, 0 internal IDs or AI/model names in repo/PR text. Do NOT run `lake build` (Lean artifacts are already built and verified). Do NOT open any PR to `mgpai22/*`.

Step 1 — Validate SOP-29 plugin & push to `Foundation-0/aletheia#156`:
- Run:
  1. `wc -c "$HOME/.gemini/config/plugins/aletheia-research/rules/AGENTS.md" "$HOME/.gemini/config/plugins/aletheia-research/skills/aletheia-research/SKILL.md"` (confirm both `< 24000`).
  2. `agy plugin validate --strict "$HOME/.gemini/config/plugins/aletheia-research"`
  3. `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/epistemic_health_check.py"`
  4. `PYTHONDONTWRITEBYTECODE=1 "$HOME/.local/bin/aletheia" audit-check "$HOME/.gemini/config/plugins/aletheia-research" --safety-scan --include-host-hygiene`
- Check if `LPI-87` is already in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_IDEAS_LEDGER.md` and `SOP-29` in `cartography/KAIZEN_CHANGELOG.md`; if missing, append a concise entry (do NOT touch `EXPERIMENTATION_QUEUE.md`).
- In `/var/tmp/aletheia_sop29_sync` (branch `feat/sync-aletheia-research-plugin-dec15`, files already staged/modified): run `aletheia audit-check adapters/antigravity/aletheia-research --safety-scan --include-host-hygiene`, `git add adapters/antigravity/aletheia-research/rules/AGENTS.md adapters/antigravity/aletheia-research/skills/aletheia-research/SKILL.md adapters/antigravity/aletheia-research/skills/aletheia-research/references/BREAKTHROUGH_CASCADE_PROTOCOL.md`, commit `"Add SOP-29 tiered breakthrough cascade protocol (B1-B4)"`, and `git push origin feat/sync-aletheia-research-plugin-dec15` (updates `Foundation-0/aletheia#156`).

Step 2 — Push Track 1B Draft PR in `/var/tmp/incentre_track1b_pr`:
- Ensure `/var/tmp/incentre_track1b_pr/studies/radon-eisenstein-l1-braid/spectral_gap.py` exists (copy from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1b_radon_eisenstein/spectral_gap.py` if missing) and `.lake/` is gitignored.
- Run `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) on `spectral_gap.py`, `eisenstein_bifurcation.py`, `finite_l1_braid.py` (all fast `<5s`) AND run `PYTHONDONTWRITEBYTECODE=1 "$HOME/.local/bin/aletheia" audit-check /var/tmp/incentre_track1b_pr/studies/radon-eisenstein-l1-braid --safety-scan --include-host-hygiene` (must report `0` leaks/paths).
- Commit `.gitignore` + `studies/radon-eisenstein-l1-braid/` (NEVER `.lake/`), push `feat/radon-eisenstein-l1-braid`, and open a `--draft` PR on `Foundation-0/incentre-lattices` with concise `apros` prose (0 internal IDs, 0 AI names, crediting `mgpai22/math` & `1337isnot1337/solved-conjectures` inspiration honestly).

Write a <=12-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/ext_push_sop29_1b_receipt.txt` with: `AGENTS.md`/`SKILL.md` bytes, `agy plugin validate --strict` & `epistemic_health_check` status, `Foundation-0/aletheia#156` new SHA, and `Foundation-0/incentre-lattices` Draft PR URL + SHA + `audit-check` verdict.
