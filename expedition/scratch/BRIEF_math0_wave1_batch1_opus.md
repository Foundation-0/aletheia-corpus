ALETHEIA-SCOPE: pure-math

# Task: Package & Push Finalized Wave 1 Erdős Partial Solves (`#273`, `#699`, `#677`, `#44`, `#352`) to `Foundation-0/math0` + Update Clean Tracker Issue `#173`

## Objective
Package all five Wave 1 Erdős problem investigations that have already completed their `gpt-6.3-astra ultra` pass into a clean, self-contained, reproducible PR on **`Foundation-0/math0`**, and refresh the clean two-section Erdős breakthrough tracker issue **`Foundation-0/math0#173`**.

The 5 finalized Wave 1 problem directories (all under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/`):
1. **`#273` (Wave 1 + Wave 2):** `full_solve_273/` and `full_solve_273_wave2/` (receipt: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/full_solve_273_wave2_receipt.txt`) — successor prime $> 300{,}000$, modulus prime factor $\ge 23$, `3,279,034`-modulus construction achieving `< 1%` uncovered density (`0.99936164%`), 6 Lean-verified conditional lifting lemmas, `40/40` controls.
2. **`#699`:** `full_solve_699/` (receipt: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/full_solve_699_receipt.txt`) — all admissible triples with $n \le 10^{24}$ verified, all $i \ge 120$ closed unconditionally, $n < 2^{332193}$ for $i \in \{4,5,6,8\}$, Ridout/cubic $233 N^{1/5}$ bound for $i=3$.
3. **`#677`:** `full_solve_677/` (receipt: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/full_solve_677_receipt.txt`) — $M(m,k) \nmid M(n,k)$ for all $k \ge 1$, $m \ge n+k$ whenever $0 \le n \le 3.5 \times 10^9$ or $m \le 10^7$.
4. **`#44`:** `full_solve_44/` (receipt: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/full_solve_44_receipt.txt`) — every Sidon prefix of size $\le 3$ admits near-optimal extensions, $\limsup F_A(M)/\sqrt{M} \ge (1 + 1/(16(k-3)))/\sqrt{2}$ for size $k \ge 4$ ($151/192$ at $k=4$), single-block obstruction $1/\sqrt{2} + \Theta(1/k)$.
5. **`#352`:** `full_solve_352/` (receipt: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/full_solve_352_receipt.txt`) — elementary proof $\mu(A) \le 2400 \cdot 2^{600} a$ + Lean 4 `0 sorry` (NOTE: MUST credit prior Lean 4 proof in `https://github.com/humanfia/math` explicitly and frame honestly as an independent verification/formalization — NEVER claim first-to-solve novelty!).

## Mandatory Hygiene, Writing & Repo Rules
1. **MANDATORY `apros` (`SOP-24`):** Before writing ANY `README.md`, PR body, or GitHub issue update, read BOTH:
   - `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`
   - `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md`
   Write in Raz's composed prose: direct, mathematically dense, honest scope, zero filler, zero internal jargon.
2. **CHECK EXISTING `Foundation-0/math0` LAYOUT FIRST:** Inspect `main` and open PRs on `Foundation-0/math0` so we place these cleanly under the repo's exact `erdos/` (or equivalent) directory structure and never duplicate or overwrite existing files!
3. **STRICT HYGIENE:**
   - **Author:** `Ahraz Arifuddin <shahid@askaconsult.com>`. Never force-push.
   - **ZERO** internal IDs (`SOP-*`, `LPI-*`, `EXP-*`, `Track S*`, `CS-*`, `AUDIT-*`, `KG-*`, `Wave 1/2`), **ZERO** host paths (`[REDACTED_SECRET:unix_home_path]`, `shahid`), **ZERO** model/CLI/vendor names (`claude`, `codex`, `astra`, `gemini`, `devin`, `openai`, `anthropic`), **ZERO** `Co-Authored-By`, **ZERO** `__pycache__`, **ZERO** `.lake/` build caches or giant (>5 MB) binary blobs! (Keep large computed data tables compact or reproducible via scripts.)
   - Re-verify every included verification script passes `PYTHONDONTWRITEBYTECODE=1 python3 -I -B`, `-I -O -B`, and `-I -B -W error` (skip any multi-minute brute search; run the fast certificate-verifier scripts!).
   - Verify any included `.lean` files have `0 sorry` and standard axioms only (do not include partial `sorry`-bearing scratch files).
4. **Update Clean Two-Section Tracker Issue `Foundation-0/math0#173`:**
   - First read the current body of `Foundation-0/math0#173` via `gh issue view 173 --repo Foundation-0/math0`.
   - Remember the user's strict formatting preference for `#173`: **ONLY TWO SECTIONS**:
     1. **New Solves & Record Improvements** (highlighting our `teorth/optimizationproblems` merges `#1140` (`95a`) and `#1141` (`1b`), plus active consolidated/record PRs `#1142` (`1a`), `#1143` (`90a`), and the `49a`, `100a`, `98a` records, linking directly to PRs/commits/files).
     2. **Meaningful Progress on Open Problems** (clean bullet list of `#273`, `#699`, `#677`, `#44`, `#352` independent formalization, etc., linking directly to this new PR and files).
   - **ZERO** repo management noise, **ZERO** PR-consolidation logistics, **ZERO** internal IDs!

## Final Deliverable
1. Open PR on `Foundation-0/math0` from branch `feat/erdos-open-progress-batch1` (cut cleanly from latest `origin/main`).
2. Update `Foundation-0/math0#173` cleanly.
3. Write a compact receipt (<= 30 lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_wave1_batch1_receipt.txt` with `PR_URL`, `COMMIT_SHA`, `PROBLEMS_PACKAGED`, `LEAN_FILES_INCLUDED`, `R4_VERIFIED_SCRIPTS`, `ISSUE_173_UPDATED=YES`, `HYGIENE_LEAKS=0`, `PYCACHE=0`, `CLEANUP_OK=YES`.
