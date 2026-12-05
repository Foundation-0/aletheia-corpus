# Assignment: R2 Delta Blinded Audit (Pareto Tier-P1 Panel!) & Auto-Submit — Kindelia PR2 & PR3

## Scope & Target Fork Branches (`ahrazzle/Kindelia` vs `kindelia/Kindelia:main @ 9ea000c4`)
- **PR2:** `fix/net-recv-part-spoof-kind @ a58263c9d847468ebe016ec39ef71701defb5f1c` (was `0|1|4` wording-only; code already `0|0`!)
- **PR3:** `feat/lean4-consensus-laws @ 1a324f581c58188198ed44e9112341e80ddb3e73` (was `1|3|5`; now wrapping `u128`, `2^22` reach cap, call-stack+`Busy`, `119/119 []` axioms, `leanchecker 8/8 RC=0`!)
- **R2 Hotfix Receipt:** `$HOME/Projects/expedition/scratch/KINDELIA_PR23_HOTFIX_R2_RECEIPT.md` (`sha256: 217a2cd9...`)
- **PR Drafts (`apros`-styled):** `$HOME/Projects/expedition/scratch/KINDELIA_PR_DRAFTS.md` (`sha256: 26d75760...`)
- **Prior R1 Critiques:** `$HOME/Projects/expedition/scratch/BLIND_AUDIT_KINDELIA_PRS_R1_CRITIQUES.md`

## Hard Rules (`SOP-11`, `SOP-23`, `SOP-24`, Pareto Quota Efficiency)
1. **CONTAINMENT & NO LICENSE MENTIONS:** 0 upstream files in `$HOME/Projects/expedition/`; 0 license mentions anywhere; isolated audit snapshot strictly in `$HOME/.cache/aletheia-snaps/kindelia_pr23_r2_audit/` and deleted post-verdict (`SNAP_GONE=1`).
2. **PARETO TIER-P1 PANEL (Non-RL C/Bend/Lean — `H4` not triggered; 0 `opencode-go`, 0 `grok`):**
   - Tight R2 delta audit — DO NOT burn heavy Tier-P2 (`deepseek-v4-pro`, `qwen4-max`, `claude-opus-5-5`, `muse-wonder-full-1.0`) unless an ambiguity arises!
   - Use `$HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py`:
     - Auditor 1: `hermes` or `commandcode` (off-peak) -> **`deepseek-v4.1-flash-1017`** (or `glm-5.3` on `commandcode` if peak)
     - Auditor 2: `claude` -> **`claude-sonnet-5-5`** (`-p --effort low --output-format stream-json --max-turns 24 --tools Read,Grep,Glob --no-session-persistence`) OR `$HOME/.local/bin/vibe` -> **`mistral-large-4-0`** (`--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`).
   - **Clean-Prompt Rule:** ZERO model/vendor/tier/CLI names in external auditor prompts!
3. **Audit Focus:**
   - **PR2 (`a58263c9`):** Verify accurate per-peer reassembly / stale-`last` wording in commit msg + `KINDELIA_PR_DRAFTS.md`, all `4/4` P2 closures, and `apros` voice + 0 internal IDs/host paths/license mentions.
   - **PR3 (`1a324f58`):** Verify P0 wrapping `u128` matches `chain.c:450` & `chain.bend:1225` verbatim (`0` `satAdd128`), P1-1 `StackBound` `2^22` (`<2^33`), P1-2 call-stack + `Busy` (`exec.c:193-449`), P1-3 `119/119` (100% public) `[]` axioms, `5/5` P2s, `leanchecker --fresh 8/8 RC=0`, and `apros` voice + 0 internal IDs/host paths/license mentions!
4. **Independent Host Checks & Conditional Auto-Submission (`SOP-23`):**
   - Check latest `kindelia/Kindelia` `main` + open PRs (confirm zero new conflicts/duplicates; PR #332 already live!).
   - Verify `audit-check --safety-scan` PASS on PR2/PR3 diffs + `KINDELIA_PR_DRAFTS.md` and `leanchecker --fresh` in `$HOME/.cache/aletheia-snaps/kindelia_pr_work/`.
   - **ONLY FOR EACH PR SCORING `P0 == 0` AND `P1 == 0` ACROSS BOTH AUDITORS + HOST CHECKS:** Immediately submit via standalone `gh pr create -R kindelia/Kindelia --base main --head ahrazzle:<branch> ...` using the `apros`-verified title & body from `KINDELIA_PR_DRAFTS.md` and record live PR URL(s)!
   - Delete `$HOME/.cache/aletheia-snaps/kindelia_pr23_r2_audit/` (`SNAP_GONE=1`), and if BOTH PR2 & PR3 are submitted live, also remove `$HOME/.cache/aletheia-snaps/kindelia_pr_work/` cleanly!
5. **Report & Clean Handoff:**
   - Write report to `$HOME/Projects/expedition/verification/reports/AUDIT_KINDELIA_PRS_R2_DEC05.md` and critiques to `$HOME/Projects/expedition/scratch/BLIND_AUDIT_KINDELIA_PRS_R2_CRITIQUES.md` (`audit-check PASS`), append verdict to `verification/AUDIT_LOG.md`.
   - Final turn: `post_message` (`<=8L`, `<=1500 B`, `[done]`, per-PR `PASS/HOLD` & `P0|P1|P2`, live `kindelia/Kindelia` PR URLs opened, `SNAP_GONE=1`, report path + SHA-256) AND call `swarm_wait` in the same turn.
