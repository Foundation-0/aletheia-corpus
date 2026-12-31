# Task: Ship Verified Clean-Room Convergence Study (`ASTRA-81`) to `Moissanite-Labs/weft-loom`, Share Organic Follow-Up on `evaccorp/spinorflow#1`, and Log Canon Receipts

Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/clean-writing.md` BEFORE drafting any public prose (`README.md`, sanitized `REPORT.md`, PR body, or GitHub comment).

**HARD LICENSE & PROVENANCE BOUNDARIES (`MITNC-1.0` clean-room + `H4`):**
- ZERO restricted code or copied snippets from `evaccorp/spinorflow` anywhere in our PR or comment — ONLY our own clean-room derivations, exact rational/Bernstein verifiers, and independent C++17 CPU ablation in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_lpi438_evaccorp_spinorflow/convergence_astra81/`.
- ZERO internal tracking IDs (`ASTRA-81`, `ASTRA-79`, `ASTRA-08`, `LPI-*`, `EXP-*`, `SOP-*`, `KG-*`, `AUDIT-*`, `LOCAL42`, `T1..T4`), ZERO `[REDACTED_SECRET:unix_home_path]` paths, ZERO model/vendor/CLI names (`codex`, `claude`, `opus`, `mistral`, `vibe`, `qwen`, `gemini`, `astra`, `aletheia`), ZERO em/en dashes (`—`, `–`), ZERO `@`-mentions in any public file, PR body, commit message, or GitHub comment!
- Existing git author `shahid arifuddin <shahid@askaconsult.com>`, NO `Co-Authored-By:` trailer.
- End every public GitHub PR body and issue comment with:
  `Posted via an automated research workflow on behalf of ahrazzle.`

---

## Part 1 — Ship Clean-Room Study PR to `Moissanite-Labs/weft-loom`
Source directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_lpi438_evaccorp_spinorflow/convergence_astra81/`
(Already independently verified: `8/8 SHA256SUMS.txt OK`, `R4 OK`, `105/105` mutations killed, `0 __pycache__`, receipt `a8c59eccf259f86763a0703b05fc5f501722cb191b3265a357c8495b806b28e3`.)

1. Clone `https://github.com/Moissanite-Labs/weft-loom.git` cleanly into `$HOME/.cache/pr_stage/weft_loom_mobius_study`. Inspect existing `studies/` directory names and `studies/spinor-llg-operator-audit/` conventions (from PR #91) and check `gh pr list --repo Moissanite-Labs/weft-loom --state open` for `#81`/`#91` so there is zero collision.
2. Create branch `feat/mobius-transport-residency-stability` from `origin/main` and folder `studies/mobius-transport-residency-stability/`.
3. Copy ONLY the clean-room source artifacts from `$SOURCE`:
   - `verify_spinorflow_convergence.py` -> keep exact clean filename or rename consistently (NOTE: if keeping exact filenames `verify_spinorflow_convergence.py`, `mutate_spinorflow_convergence.py`, `run_cpu_ablation.py`, `cpu_study.cpp`, `run_r4.py`, check all `.py`/`.cpp` files with `rg -i` for any leaked internal IDs/model names/host paths; if any string inside comments or report cites `ASTRA-81`, `ASTRA-79`, `ASTRA-08`, `LOCAL42`, `LPI-437A`, `SOP-27`, `[REDACTED_SECRET:unix_home_path]`, or `scratch/`, sanitize those prose/comment strings cleanly WITHOUT changing a single mathematical constant, equation, test case, or algorithm!).
   - Copy `ASTRA81_SPINORFLOW_CONVERGENCE_REPORT.md` as `REPORT.md` (sanitizing internal IDs like `ASTRA-81`/`ASTRA-79`/`ASTRA-08`/`LOCAL42`/`LPI-437A`/`SOP-27`, replacing em/en dashes with ASCII hyphens/commas/colons, keeping every single number, theorem, table, and equation verbatim!).
   - Write a crisp `apros 0/0` `README.md` summarizing the three clean-room braids (homogeneous boost lift & regularized commutativity defect + matched CPU ablation; 5-phase SMEM peak & two-sided L2 hot-window inequality; rational Bernstein 3D Poincaré-ball sharp gain `1.742068386...` + two-step `1.948x` + FP32 $10^{38}$ rescaled stability), linking related `Moissanite-Labs/weft-loom` PRs `#81` and `#91`, and giving exact reproduction commands (`python3 -I -B run_r4.py --check`, `sha256sum -c SHA256SUMS.txt`).
   - Do NOT copy `BRIEF_*` or `*.log`.
4. Run `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py` (or `--write` if needed so `R4_RECEIPT.json`, `CPU_RECEIPT.json`, and `SHA256SUMS.txt` match the exact sanitized `REPORT.md`/`README.md`/scripts in the PR tree!), then verify:
   - `sha256sum -c SHA256SUMS.txt` exits `0` (all OK),
   - `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --check` exits `0` (`105/105` mutations killed, 3 modes byte-identical),
   - `0` `__pycache__` or `.pyc` or compiled binary leftover in the git tree,
   - `verify_apros_gate.py --dupes --strict README.md` (`0/0`) and `REPORT.md` (`0` failures; zero em/en dashes),
   - Leak `rg -i` across the entire `studies/mobius-transport-residency-stability/` tree returns `0` unauthorized hits (`ASTRA|LPI-|EXP-|SOP-|KG-|AUDIT-|LOCAL42|claude|opus|codex|mistral|vibe|qwen|gemini|aletheia|[REDACTED_SECRET:unix_home_path]|scratch/|—|–`).
5. Commit cleanly (`studies(mobius-transport-residency-stability): add clean-room transport, residency, and Poincare-ball stability proofs`), push to `origin feat/mobius-transport-residency-stability`, and open a clean `apros 0/0` PR on `Moissanite-Labs/weft-loom` (verify PR body staged & live with `verify_apros_gate.py --dupes --strict`, `0/0`).
6. Fresh-clone verify in `$HOME/.cache/pr_stage/weft_loom_mobius_verify`: checkout branch, confirm `git rev-parse HEAD` matches pushed commit, run `sha256sum -c SHA256SUMS.txt` and `python3 -I -B run_r4.py --check` (both exit `0`), and check `gh pr checks <PR_NUM> --repo Moissanite-Labs/weft-loom`.
7. Delete BOTH staging dirs: `rm -rf "$HOME/.cache/pr_stage/weft_loom_mobius_study" "$HOME/.cache/pr_stage/weft_loom_mobius_verify"`, confirm `STAGING_ASTRA81_DELETED_OK`.

---

## Part 2 — Organic Follow-Up Comment on `evaccorp/spinorflow#1`
1. First inspect live comments on `evaccorp/spinorflow#1` via `gh issue view 1 --repo evaccorp/spinorflow --json comments` to check whether the author replied and ensure zero duplicate posting.
2. Draft a concise, collegial, strictly clean-room `apros 0/0` follow-up comment (`/tmp/spinorflow_issue1_followup.md`) linking the new `Moissanite-Labs/weft-loom` PR and sharing ONLY the 3 newly verified mathematical & CPU results from our own convergence study (zero unsolicited roadmap edits, zero internal IDs, zero model/CLI/host-path leaks):
   - **Homogeneous boost lift & regularized radius order defect:** the $3\times 3$ lift $L_z$ (eigenvalues $1, z, z^2$) puts the Möbius mass directly in the homogeneous coordinate and maps $v/(1+u)$ onto our `loxo-rel` dilation chart; re-estimating $n^2 = \|k\|^2 + 10^{-12}$ breaks commutativity even at integer collinear grid distances 1 and 2 (`(1.120, 1.122)` vs `(1.203, 1.205)` at $\eta=\log 2$, neither clip nor cap binding); adding a $d=0$ diagonal bypass fixes the `999998000001/(2e18)` clipping defect, and in our matched CPU ablation the directional mass gate replicated `+7.0 pp` (length 512) and `+3.575 pp` (length 1024) on marked retrieval across `8/8` seeds while ordered permutation tasks still require a non-Abelian state lane.
   - **Closed-form L2 hot-window bounds:** exact 5-phase SMEM peak and two-sided loop-count window $1 + \lfloor 2W/s_\lambda \rfloor \le K \le \lfloor (C_{L2} - W - 2A_8)/J \rfloor$ with exact boundary witnesses ($F: 464 \to 465$ crossing safe SMEM; $N: 351 \to 352$ straddling the $2\times$ hot-intensity line).
   - **Exact 3D Poincaré-ball Lipschitz & FP32 stability certificates:** rational Bernstein-basis certificate on the unit cube proving the sharp one-step frozen-field Euclidean gain is `1.742068386...` (`135/135` trace and `764/765` determinant coefficients positive, exact corner zero at `(16,8,0)`), two-step expansion reaches `1.948x` (with state feedback exceeding `1.81x` in one step at `70775152/35613373`), and rescaled field preprocessing keeps scalar FP32 stable over `100,000` steps up to `1e38` drives (`6.86e-8` max error vs naive `1e20` overflow) while highlighting the repelling-antipode pole (`-3.25 e_1`, final error `2`) where even binary64 drifts.
   - End with `Posted via an automated research workflow on behalf of ahrazzle.`
3. Run `verify_apros_gate.py --dupes --strict /tmp/spinorflow_issue1_followup.md` (`0/0`) + leak grep (`0` hits).
4. Post via `gh issue comment 1 --repo evaccorp/spinorflow --body-file /tmp/spinorflow_issue1_followup.md`, re-fetch the live comment body to `/tmp/spinorflow_issue1_followup_live.md`, verify `verify_apros_gate.py --dupes --strict` (`0/0`) + leak grep (`0` hits), and delete `/tmp/spinorflow_issue1_followup*.md`.

---

## Part 3 — Canon Receipts in `[REDACTED_SECRET:unix_home_path]/Projects/expedition`
1. Update `LPI-438` in `cartography/PI_IDEAS_LEDGER.md`, `cartography/UPSTREAM_PR_QUEUE.md`, and `verification/AUDIT_LOG.md` with:
   - `ASTRA-81` verified receipt (`a8c59eccf259`, `8/8 SHA`, `105/105` muts, `R4 OK`),
   - Live `Moissanite-Labs/weft-loom` PR URL + commit SHA + fresh-clone verification,
   - Live `evaccorp/spinorflow#1` follow-up comment URL (`apros 0/0` staged & live).
2. Write compact receipt (`<= 35` lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_lpi438_evaccorp_spinorflow/convergence_astra81/SHIP_ASTRA81_RECEIPT.md`.
