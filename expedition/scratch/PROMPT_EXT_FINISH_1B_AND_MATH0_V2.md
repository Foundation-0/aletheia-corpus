[SOP-11c / Fast Wrap-Up (< 4 min): Track 1B Draft PR + Sync AlphaXiv v2 into Foundation-0/math0#113]
Hard constraints: PRIV=0, H4 (0 Claude), 0 chabi/ access, 0 internal IDs (`Track *`, `EXP-*`, `LPI-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `KG-*`), 0 host paths (`[REDACTED_SECRET:unix_home_path]`), 0 AI/model/CLI names in repo files or PR bodies. Use `apros` prose style. Do NOT open any PR to `mgpai22/*`.

Task 1 — Finish Track 1B Draft PR in `/var/tmp/incentre_track1b_pr` (already prepared on branch `feat/radon-eisenstein-l1-braid`):
1. Check `studies/radon-eisenstein-l1-braid/` (ensure `.lake/` is gitignored and NOT committed, and check `spectral_gap.py` is present in `studies/radon-eisenstein-l1-braid/` alongside `eisenstein_bifurcation.py` & `finite_l1_braid.py` — copy from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1b_radon_eisenstein/spectral_gap.py` if missing!).
2. Run `flock /tmp/lean_build.lock lake build` + `$HOME/.local/bin/leanchecker --fresh` inside `studies/radon-eisenstein-l1-braid/` (confirm `0` errors, `0` warnings, `0` sorry, `RC=0`), and confirm `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) passes cleanly on all 3 `.py` scripts (`0` bare asserts).
3. Run `PYTHONDONTWRITEBYTECODE=1 "$HOME/.local/bin/aletheia" audit-check /var/tmp/incentre_track1b_pr/studies/radon-eisenstein-l1-braid --safety-scan --include-host-hygiene` (must PASS with `0` safety / `0` path findings; fix any leak if found).
4. Commit `studies/radon-eisenstein-l1-braid/` (excluding `.lake/`), push `feat/radon-eisenstein-l1-braid`, and open a `--draft` PR on `Foundation-0/incentre-lattices`.

Task 2 — Sync AlphaXiv Paper v2 + `verify_genus1_asd_s34.py` into `Foundation-0/math0` Draft PR `#113` (`feat/bala-supercongruence-classification`):
1. Clone `Foundation-0/math0` branch `feat/bala-supercongruence-classification` into `/var/tmp/math0_v2_sync`.
2. Inspect the existing study folder added in PR `#113`, and add `manuscript/` containing the audited v2 files from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1a_aty_bala/alphaxiv_paper/` (`paper.tex`, `paper.md`, `references.bib`, `METADATA.json`) plus `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1a_aty_bala/verify_genus1_asd_s34.py` (sanitize any internal IDs or host paths in `verify_genus1_asd_s34.py` header/comments if any exist while preserving exact math!).
3. Verify `verify_genus1_asd_s34.py` across `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`, `0` bare asserts) and run `aletheia audit-check <study_dir> --safety-scan --include-host-hygiene` (MUST report `0` safety / `0` path findings!).
4. Commit & push to `feat/bala-supercongruence-classification` (updating PR `#113` automatically) and post a short factual update comment on `Foundation-0/math0#113` (in `apros` prose, `0` internal IDs/AI names).

Write a <=15-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/ext_finish_1b_math0v2_receipt.txt` with: `incentre-lattices` Draft PR URL + SHA + axiom summary + `leanchecker RC`, `math0#113` updated SHA + `verify_genus1_asd_s34.py` `3x -I` SHA-256, and both `aletheia audit-check` verdicts.
