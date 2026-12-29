# Post Verified Technical Bug Report Issue on `WissiW/aurel` (MIT, 3rd-Party Contribution)

IMPORTANT VIBE EXECUTION RULE: NEVER call `self.wait`. Run synchronous bash commands only.

## Source & Standing Rules
- Source audit report (READ-ONLY):
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec28/aurel_ozaki_sm86/ASTRA_AUREL_OZAKI_REPORT.md`
- Exact `apros` gate script: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py`.
- Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first.
- ZERO internal IDs (`LPI-`, `SOP-`, `AUDIT-`, `Track S`, `EXP-Q`, `KG-`, `CS-`, `OPUS`, `ASTRA`, `CLAUDE`, `CODEX`), ZERO `/home/` host paths, ZERO em dashes (`—`).

## Steps (fail closed if ANY upstream assumption fails!)
1. **Live Upstream Check (NO guessing):**
   - Check `gh repo view WissiW/aurel --json licenseInfo,defaultBranchRef,hasIssuesEnabled,isArchived`. Fail closed if not MIT, archived, or issues disabled!
   - Check `gh issue list -R WissiW/aurel --state all --limit 10` to confirm NONE of these 3 findings has already been reported. If already reported, STOP without posting and write the receipt noting it!
   - Check `gh api repos/WissiW/aurel/commits/main --jq .sha` to capture exact live `main` HEAD SHA.
   - Read the exact live upstream files on `WissiW/aurel` (via `gh api` or a read-only shallow clone in `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/aurel_issue_verify/`, delete after!) to independently verify EVERY single file path, line number, and code snippet for all 3 findings reported in `ASTRA_AUREL_OZAKI_REPORT.md`:
     1. **Shipped `aurel.q8` vs README mismatch:** verify the actual byte header / dimensions of `aurel.q8` (claimed: 44 state features, rank-8 rays, 2 parameter sets vs README description) — quote exact file/lines and verified byte counts.
     2. **Host FP16 splitter overflow on finite `|x| >= 65536`:** verify exact file and line where casting to FP16 overflows to `±inf` and leaves residual `∓inf` (producing NaN/inf downstream on finite FP32 inputs), plus a concise 2-line fix note (scale or clamp/guard).
     3. **Device splitter strict-aliasing UB (`half2` via `uint32_t*`):** verify exact file and line where `half2` is type-punned through `uint32_t*` instead of `memcpy` / `__half2_raw` / `reinterpret_cast` safe helper.
   - If ANY of the 3 findings does NOT actually exist on live `WissiW/aurel` `main`, OMIT that item (or STOP if none reproduce!). Report ONLY 100% live-verified findings!

2. **Draft Concise, Helpful Issue (`apros 0/0`):**
   - Save draft to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec28/third_party_staged/aurel_issue.md`.
   - Tone: concise, collegial, respectful technical note appreciating the compact 19 KiB wave-PDE architecture, listing ONLY the live-verified findings with exact pinned commit SHA / file:line links (`https://github.com/WissiW/aurel/blob/<SHA>/...`), minimal repro/check details, and optional brief fix suggestions.
   - End once with:
     `> Automated posting by agentic team with human oversight.`
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict .../aurel_issue.md` -> MUST pass `0` failures, `0` warnings!
   - Verify HTTP 200 on every GitHub URL cited in the draft!

3. **Post & Read-Back Verify:**
   - Open issue via:
     `gh issue create -R WissiW/aurel --title "Three small findings in aurel.q8 documentation and FP16 splitter" --body-file .../aurel_issue.md`
   - Capture live issue URL & number, fetch back via `gh issue view <NUM> -R WissiW/aurel --json body --jq .body`, save to `.../aurel_issue_live.md`, and re-verify `verify_apros_gate.py --dupes --strict .../aurel_issue_live.md` -> `0` failures, `0` warnings!
   - Clean up `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/aurel_issue_verify/`.

4. **Compact Receipt (`<= 30` lines):**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec28/aurel_ozaki_sm86/NANO_AUREL_MIT_ISSUE_RECEIPT.md` with live issue URL, verified `main` SHA, confirmed findings list, `apros` results (draft & live), and SHA-256 of posted body.
