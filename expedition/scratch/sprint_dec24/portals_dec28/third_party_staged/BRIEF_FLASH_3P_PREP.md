# Blinded Pre-Post Verification & Staging for Approved 3rd-Party PRs / Technical Contributions (`LPI-416`)

**CRITICAL EXECUTION RULES:**
- NEVER call `self.wait`; run synchronous bash commands only.
- Cap every bash command at `<= 45s` (`timeout 45`).
- **DO NOT POST OR PUSH ANYTHING TO GITHUB IN THIS STEP!** This is strictly read-only blinded verification & clean `apros 0/0` text staging in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec28/third_party_staged/` so a dedicated shipper posts only 100% verified, zero-defect contributions.

## Candidates to Verify & Stage (Check ALL 3 Cleanly!)

### Candidate 1 — `heht24-cyber/fmm-oblique-records` (`MIT`) & `dronperminov/fastmatrixmultiplication` (`MIT`)
- Source patches:
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local49_fast_ultra_fmm_oblique_cross/deliverable/peer_contributions/sparse_reader.patch`
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local49_fast_ultra_fmm_oblique_cross/deliverable/peer_contributions/rational_parity.patch`
- Inspect BOTH patch files AND clone live `HEAD` of both target repos into `/tmp/verify_3p_fmm/` (shallow clone, read-only, delete after):
  1. Check exact target repo for each patch (`git apply --check`). Does each patch apply cleanly to live `HEAD`? Has upstream ALREADY fixed either bug on `main` or in an open PR (check `gh pr list` / `gh issue list`)?!
  2. Reproduce the exact failure BEFORE the patch and confirm exact PASS AFTER the patch using independent tests (all 3 Python R4 modes if Python, or exact build/test if C++/other)!
  3. Confirm zero copied code from any non-permissive source, zero internal IDs/host paths/em dashes, clean minimal diff!
  4. If verified & still unfixed upstream, stage:
     - `fmm_pr1_title.txt` + `fmm_pr1_body.md` + `fmm_pr1.patch` (and `fmm_pr2_*` if both apply to separate repos!) — every `.md` verified `0/0` by `python3 -I -B $HOME/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict`!
     - If already fixed upstream or patch invalid on live HEAD, mark `SKIP (reason)` honestly!

### Candidate 2 — `Cyphrme/factoring-trust` (Additive Mathematical Sharpenings + License Note)
- Source files:
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v30_factoring_trust_extensions/UPSTREAM_PR_PROPOSALS.md`
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v30_factoring_trust_extensions/deliverable/`
- Check live `Cyphrme/factoring-trust` (`gh issue list`, `gh pr list`, latest commits) to confirm NONE of the 5 mathematical findings or license-file gap have already been opened/fixed by anyone (including us!).
- Check whether our Lean 4.37.1 + Python companion study is ALREADY live in a public `Foundation-0/math0` or `[REDACTED_SECRET:private_org_ref]` PR (search `gh pr list --repo Foundation-0/math0 --search "factoring"` and `[REDACTED_SECRET:private_org_ref]`) so we can link a live public reproducible artifact if one exists!
- Draft ONE concise, respectful, high-signal, additive technical issue (`cyphrme_issue_title.txt` + `cyphrme_issue_body.md` — NEVER 7 separate spam issues! Present the 5 Lean-verified exact results concisely with minimal counterexamples + gentle note about GitHub SPDX license detection).
- Verify ZERO copied code from `Cyphrme/factoring-trust`, ZERO internal IDs (`LPI-*`, `SOP-*`, `OPUS`, `V30`, `Track S*`, `AUDIT-*`, etc.), ZERO host paths, ZERO em dashes, and PASS `verify_apros_gate.py --dupes --strict` (`0/0`)!

### Candidate 3 — `jschmied/slrn#135` (Apache-2.0 — Technical Comment on `O(d)` Gauge Obstruction)
- Source files:
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec27_eve/issue135.json` (and `JSCHMIED_SLRN_T0.md`)
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local43_cartridges_trace_hkv_engine/deliverable/` (`MATHEMATICS.md`, `README.md`)
- Check live `gh issue view 135 --repo jschmied/slrn --comments` so our comment is 100% relevant to the latest state of issue #135 (and check we haven't already commented!).
- Independently verify every mathematical claim/number we cite in the comment against the deliverable's exact receipts/code (no hallucinated numbers!).
- Draft a crisp, humble, technically substantive comment (`slrn135_comment.md`) in Raz's voice, verify ZERO internal IDs/host paths/em dashes, and PASS `verify_apros_gate.py --dupes --strict` (`0/0`)!

## Cleanup & Output
- Delete `/tmp/verify_3p_fmm/` when finished.
- Write a crisp verification & staging receipt (`<= 60` lines) to:
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec28/third_party_staged/BLINDED_3P_PREP_REPORT.md`
  with an explicit `VERDICT: READY` or `VERDICT: SKIP` row for each candidate, exact live HEAD SHAs, exact `apros 0/0` check outputs, and zero-leak scan proof (`0` hits across `third_party_staged/`).
