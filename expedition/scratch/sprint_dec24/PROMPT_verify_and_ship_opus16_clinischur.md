Verify, complete packaging, and ship `CliniSchur` (Precision Medicine confounder-whitened $D_s$-optimal biomarker assay optimizer, sequential ICU triage planner, and information-theoretic clinical grounding auditor) built in `$HOME/Projects/expedition/scratch/sprint_dec24/opus16_clinischur` to a public GitHub PR.

### Hard Constraints
1. **ZERO GPU** (`NVRM 0x62` host halt — set `CUDA_VISIBLE_DEVICES=""`). CPU-only verification!
2. **Verify everything from primary artifacts (`3x -I`):**
   - Inspect `$HOME/Projects/expedition/scratch/sprint_dec24/opus16_clinischur` (`clinischur/*.py`, `tests/verify_all.py`, `benchmarks/*.py`, `results/*.json`, `pyproject.toml`).
   - Run `tests/verify_all.py` cleanly in all 3 R4 parity modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` with `PYTHONPATH=.` if needed). Fix any real bug found — never invent numbers or paper over failures!
   - Inspect `results/bench1_liquid_biopsy.json`, `results/bench2_icu_triage.json`, and `results/bench3_grounding_audit.json` against `benchmarks/report.py` and `benchmarks/run_all.py`; re-run any incomplete step cleanly if needed.
   - Add `LICENSE` (Apache-2.0 or MIT matching org convention), generate `SHA256SUMS` over all tracked files, and verify `sha256sum -c SHA256SUMS`.
3. **External Writing Gate (`apros` / `SOP-24`) & Prominent Medical Research Disclaimer:**
   - Read `$HOME/.agents/skills/apros/SKILL.md` and `$HOME/.agents/skills/apros/references/clean-writing.md`.
   - Write a crisp, jargon-light, first-principles `README.md` grounded strictly in measured benchmark JSONs and exact-arithmetic tests.
   - **MANDATORY MEDICAL DISCLAIMER:** Include a prominent, unmistakable disclaimer near the top of `README.md` stating clearly that this software is a mathematical research prototype evaluated on synthetic cohorts only, is **NOT** a medical device, is **NOT** clinically validated, and must **NOT** be used for clinical diagnosis, triage, or treatment decisions.
   - Run `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" --dupes README.md` (and on the PR body markdown) and require `exit 0` (`0` errors, `0` warnings).
   - **ZERO** `/home/<user>` paths, **ZERO** internal IDs (`Track S*`, `EXP-*`, `LPI-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `#45xx`), **ZERO** model/CLI/vendor names, **ZERO** em dashes, **ZERO** secrets, **ZERO** `__pycache__` committed.
   - Include the mandatory closing disclosure footnote in the PR description:
     `> Automated posting by agentic team with human oversight.`
4. **Target Repo Selection (`SOP-14`):**
   - Run `gh repo list aska-physical --limit 30` and `gh repo list Foundation-0 --limit 30` plus `python3 -I -B "$HOME/Projects/expedition/scripts/repo_rate_limit_guard.py" --status` (if present).
   - Prefer a **folder-first PR** into the best-matching existing public repository (`aska-physical` or `Foundation-0`, checking org conventions and avoiding repo sprawl); only create a new public repo `aska-physical/clinischur` (with PR from a feature branch, checking `code-scanning/default-setup` per `SOP-14`) if the org uses 1-repo-per-domain-engine AND `repo_rate_limit_guard.py` confirms headroom (`<10` repos/UTC-day).
   - Push feature branch, open PR cleanly, verify clean `git status` and `gh pr checks`.
5. **Receipt (`<=35L`):**
   - Write `$HOME/Projects/expedition/scratch/sprint_dec24/OPUS16_CLINISCHUR_RECEIPT.md` (`<=35L`) with: target repo + PR URL + head SHA, `3x -I` test counts, exact measured benchmark highlights (liquid biopsy confounder-whitened gain, ICU sequential triage cost/accuracy, clinical grounding audit tightness), `SHA256SUMS` status, `verify_apros_gate.py --dupes` exit status, and explicit synthetic-cohort/non-clinical scope note.
