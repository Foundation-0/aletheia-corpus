# Ship Verified Study PR to `[REDACTED_SECRET:private_org_ref]` (`studies/mechanism-matching-consensus/`)

You are shipping a blinded-audited, verified pure-mathematics, social-choice, mechanism-design, matching, and distributed-consensus formalisation study to `[REDACTED_SECRET:private_org_ref]` via a clean pull request.

- **Source deliverable:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v18_mechanism_matching_consensus/deliverable`
- **Target repo:** `[REDACTED_SECRET:private_org_ref]`
- **Target subdirectory:** `studies/mechanism-matching-consensus`
- **Branch name:** `studies/mechanism-matching-consensus`
- **Receipt path:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v18_mechanism_matching_consensus/NANO_SHIP_V18_RECEIPT.md`

## Strict Rules
- Work in an isolated SSD clone: `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_v18` (NEVER `/tmp`). Clean it up (`chmod -R u+w ... && rm -rf ...`) after writing the receipt.
- Use `PYTHONDONTWRITEBYTECODE=1` and `python3 -I -B`. Never use `pkill`, `killall`, or `leanchecker --help`.
- Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first before drafting the PR title and body!
- **ZERO internal tracking IDs** (`V1`..`V20`, `LPI-`, `SOP-`, `CS-`, `Track S`, `AUDIT-`, `WHY_PEEL`, `WhyPeel`, `why_peel`), **ZERO `/home/` paths**, **ZERO em-dashes (U+2014)**, **ZERO `.html` files**, **ZERO `.lake/` or `__pycache__/` directories**.

## Exact Shipping Steps
1. **Clone & Branch:**
   - Clone `[REDACTED_SECRET:private_org_ref]` into `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_v18/repo`, confirm `origin/main` is clean, and create branch `studies/mechanism-matching-consensus`.
2. **Stage Verified Deliverable:**
   - Copy ONLY the shipped deliverable files (all 35 files listed in `SHA256SUMS` plus `SHA256SUMS` itself; strictly exclude `.lake/` and `__pycache__/`) into `studies/mechanism-matching-consensus/`.
   - Run `(cd studies/mechanism-matching-consensus && sha256sum -c SHA256SUMS)` and confirm `35/35 OK` (`RC=0`).
   - Verify `git status` shows ONLY `studies/mechanism-matching-consensus/` files (36 files; no `.lake`, no `__pycache__`, no `.html`).
   - Confirm `0` `/home/` paths, `0` em-dashes, `0` internal IDs, and `verify_apros_gate.py --dupes --strict` `0/0` on `FINDINGS.md`, `MECHANISM_MATCHING_CONSENSUS_REPORT.md`, and `README.md`.
3. **Commit & Push:**
   - Commit with a clean factual message (e.g., `Add exact social choice, VCG payment, stable matching, and Byzantine consensus study`).
   - Push branch: `git push -u origin studies/mechanism-matching-consensus`. Record exact commit SHA.
4. **Draft & Gate PR Body (`apros`), Open PR & Live Read-Back:**
   - Draft `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_v18/PR_BODY.md` in crisp, dense, honest prose matching `FINDINGS.md`:
     - Summarize exact verified results & falsified shortcuts: 560 `Init`-only Lean 4.37.1 theorems across 23 modules (`9` axiom-free, `lake build --wfail` + `leanchecker --fresh` clean, 0 `sorryAx`/custom axioms); independent exact-rational Python checker matching Lean verdicts and fault tags across `62` accepted, `103` rejected, `63` malformed certificates (`225` Lean verdict theorems) and `1,200` random alterations (`377,585` exact checks, 3 modes byte-identical); covers Arrow impossibility (`arrow_iff`), Gibbard-Satterthwaite and voting manipulation (`gibbard_satterthwaite`, `plurality_manipulable`, `borda_manipulable`, `runoff_manipulable`), Black median-voter & May theorems (`black`, `median_wins`, `may_iff`), Groves/Clarke truthfulness & Green-Laffont budget-balance impossibility (`groves_truthful`, `groves_unique`, `clarke_no_deficit`, `no_balanced_mechanism`, trade subsidy `1/6`), deferred acceptance stability, optimality, Rural Hospitals invariance & receiver manipulation iff (`accept_stable`, `accept_best`, `accept_worst`, `matched_invariant`, `proposer_strategyProof`, `receiver_gain_iff`), and exact `3f + 1` Byzantine vs `2f + 1` non-equivocating/crash consensus (`consensus_iff`, `equivocation_cost`, `crash_consensus_iff`, `quorum_safe_iff` `2q > n + f`); highlights falsifications (cycle beside winner, even single-peaked tie, equal rebate breaks truth with `1/2` gain, two losers collude `2 -> 6`, third bidder cuts Clarke revenue `5 -> 0`, small auction `{1,3}` vs `{2,4}` balances while `{0,2,4}` vs `{1,3,5}` fails, 3x3 complete-list receiver manipulation vs 2x2 complete safety, and `q = 2f + 1` unsafe at `n = 5, f = 1`); honest N0/N1 tags and one-to-one / synchronous / unsigned limits.
     - End with the exact once-per-thread footer on its own line:
       `> Automated posting by agentic team with human oversight.`
   - Run pre-post gate:
     ```bash
     PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_v18/PR_BODY.md --dupes --strict
     ```
     Must be `0` failures and `0` warnings!
   - Open PR via:
     ```bash
     gh pr create --repo [REDACTED_SECRET:private_org_ref] --base main --head studies/mechanism-matching-consensus --title "Add exact social choice, VCG payment, stable matching, and Byzantine consensus study" --body-file [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_v18/PR_BODY.md
     ```
   - Live read-back check:
     ```bash
     gh pr view <PR_NUM> --repo [REDACTED_SECRET:private_org_ref] --json body -q .body > [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_v18/LIVE_PR_BODY.md
     PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_v18/LIVE_PR_BODY.md --dupes --strict
     ```
5. **Wait for CI Checks & Write Receipt:**
   - Run `gh pr checks <PR_NUM> --repo [REDACTED_SECRET:private_org_ref] --watch` until CI completes green (`verify: pass`). Record exact check result.
   - Verify committed `SHA256SUMS` matches source byte-for-byte.
   - Clean up `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_v18`.
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v18_mechanism_matching_consensus/NANO_SHIP_V18_RECEIPT.md` (`<= 35` lines) with status, PR URL/number, branch, commit SHA, SHA256SUMS match, `apros` pre-post & live read-back, CI check summary, and cleanup confirmation.
