# Assignment: Blinded 2-Arch `SOP-23` Pre-Submit Audit & Auto-Submission — 3 `kindelia/Kindelia` PRs

## Scope & Target Fork Branches (`ahrazzle/Kindelia` vs `kindelia/Kindelia:main @ 9ea000c4`)
- **PR1:** `fix/diff-at-overflow-and-type-root-oob @ 67604bff1154fc3b33ad3c0d1a9afdee5c2b6283`
- **PR2:** `fix/net-recv-part-spoof-kind @ 32a2e2a504f8f2e708b07e59b883f580f05e33f6`
- **PR3:** `feat/lean4-consensus-laws @ 61b4ee6d4c8007ce7383310f560823550a0bb999`
- **Build Receipt:** `$HOME/Projects/expedition/scratch/KINDELIA_PR_BUILD_RECEIPT.md` (`sha256: dbaed383...`)
- **PR Drafts (`apros`-styled):** `$HOME/Projects/expedition/scratch/KINDELIA_PR_DRAFTS.md` (`sha256: c5c35ad3...`)

## Hard Rules (`SOP-11`, `SOP-23`, `SOP-24`, `profiles/council-router.md`)
1. **CONTAINMENT:** NEVER copy upstream `kindelia/Kindelia` source into `$HOME/Projects/expedition/`. Stage read-only diffs/snapshots strictly inside `$HOME/.cache/aletheia-snaps/kindelia_prs_audit/` and delete completely post-verdict (`SNAP_GONE=1`).
2. **NO LICENSE MENTIONS:** Do NOT mention LICENSE/licensing in any PR title, body, or comment (PI explicit directive).
3. **2-Arch Blinded External Audit (Non-RL C/Bend/Lean — `H4` not triggered):**
   - Use `$HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py`:
     - Auditor 1: `qwen` CLI -> `qwen4-max` (freshly reset! `--max-session-turns 36 --max-wall-time 900`, `<=500L` slices)
     - Auditor 2: `claude` CLI -> `claude-opus-5-5` (`-p --effort low --output-format stream-json --max-turns 24 --tools Read,Grep,Glob --no-session-persistence`) OR `vibe` (`mistral-large-4-0`, RO `--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`) if Claude quota is low (`<=15%`). **BAN `opencode-go` and `grok` (exhausted).**
   - **Clean-Prompt Rule:** ZERO model/vendor/tier/CLI names in external auditor prompts!
   - Export exact `git diff main..<branch>` for PR1, PR2, PR3 + `PR3` Lean files + `KINDELIA_PR_DRAFTS.md` into `$HOME/.cache/aletheia-snaps/kindelia_prs_audit/` and audit EVERY PR independently for:
     - **PR1:** Real `diff_at` signed-overflow fix parity with Bend (`ux >> 10`), zero C UB/regressions, `type_root` OOB fix completeness.
     - **PR2:** Real C + Bend (`net.c`, `net.bend`, `LAWS.bend`, `PROOF.bend`) parity fix for 3-packet spoofed-kind bug, zero legitimate-packet regressions, zero new DoS/memory leaks.
     - **PR3:** Pure-`Init` Lean `4.36.0` (`packages: []`, `35/35 []` axioms, `leanchecker --fresh RC=0`) fidelity to `PAPER.md` & actual C/Bend consensus formulas (zero spec drift or vacuous theorems!).
     - **All 3 PRs (`SOP-23` + `SOP-24`):** Read `[REDACTED_SECRET:unix_home_path]/.gemini/config/skills/apros/SKILL.md` (`<=120L` slices) and verify `KINDELIA_PR_DRAFTS.md` & `lean/README.md` obey `apros` (natural Raz voice, concise, no stock intros/hype, British/natural phrasing where appropriate, ZERO internal IDs `Track S*`/`SOP-*`/`CS-*`/`KG-*`/`AUDIT-*`/`P447`/`Aletheia`, ZERO host paths, ZERO secrets, ZERO license mentions!).
4. **Independent Host Verification (`$0`):**
   - Check latest `kindelia/Kindelia` `main` + open PRs (`gh pr list -R kindelia/Kindelia --state open`) to confirm zero conflicts or duplicate PRs appeared in the last 30 minutes.
   - Independently re-verify `audit-check --safety-scan` on `KINDELIA_PR_DRAFTS.md` and the 3 PR diffs (zero leaks/internal IDs/host paths) and confirm PR3 `leanchecker --fresh RC=0` in the isolated clone.
5. **Conditional Auto-Submission (PI Already Greenlit Posting Post-Audit!):**
   - **ONLY FOR EACH PR THAT SCORES `P0 == 0` AND `P1 == 0` ACROSS BOTH BLINDED AUDITORS + HOST CHECKS:**
     - Submit that PR cleanly to `kindelia/Kindelia` from `ahrazzle:<branch>` via standalone `gh pr create -R kindelia/Kindelia --base main --head ahrazzle:<branch> ...` using the `apros`-verified title & body from `KINDELIA_PR_DRAFTS.md`!
     - Record exact live PR URL (`https://github.com/kindelia/Kindelia/pull/...`).
   - **FOR ANY PR WITH `P0 > 0` OR `P1 > 0`:** DO NOT submit that PR — record exact file:line `P0`/`P1` findings so we hotfix it cleanly first!
   - Clean up BOTH `$HOME/.cache/aletheia-snaps/kindelia_prs_audit/` AND `$HOME/.cache/aletheia-snaps/kindelia_pr_work/` once all cleared PRs are submitted (or keep `kindelia_pr_work` only if a PR is held for hotfix). Verify `SNAP_GONE=1` on the audit snapshot!
6. **Report & Clean Handoff:**
   - Write full audit + submission report to `$HOME/Projects/expedition/verification/reports/AUDIT_KINDELIA_PRS_R1_DEC05.md` and raw critiques to `$HOME/Projects/expedition/scratch/BLIND_AUDIT_KINDELIA_PRS_R1_CRITIQUES.md` (`audit-check PASS`), append verdict to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
   - Final turn: `post_message` (`<=8L`, `<=1500 B`, `[done]`, per-PR `PASS/HOLD` & `P0|P1|P2` counts, live `kindelia/Kindelia` PR URLs opened, `SNAP_GONE=1`, report path + SHA-256) AND call `swarm_wait` in the same turn.
