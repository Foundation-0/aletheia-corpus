# Replace `Foundation-0/math0#167` with a Clean, Minimal Erdős Problems Tracker Issue

You are an autonomous research writer and mathematician working in `[REDACTED_SECRET:unix_home_path]/Projects/expedition`.

## PI Directive (Follow Strictly!)
The user explicitly reviewed `Foundation-0/math0#167` and requested:
> "the breakthrough tracking issue needs to be much simpler and cleaner. i just want the issue to first highlight any new solves or records we achieved. then below that any meaningful progress on open problems. that's it. not repo management and PR status and all that noise. close the current issue and give me a new clean one please"

## Exact Structure & Aesthetic (STRICT!)
Write ONE clean, crisp GitHub issue on **`Foundation-0/math0`** titled:
**`Erdős Problems — Solves, Records, and Open-Problem Progress`**

The issue MUST contain **ONLY**:
1. A 1–2 sentence intro (plain, direct, human, `apros` voice — zero fluff, zero repo-ops talk).
2. **`## New Solves & Record Improvements`**
   - Bullet list (or compact 3-column table: `Problem`, `Result`, `Proof`) highlighting EVERY verified solve, disproof, or record improvement we achieved across our work (pull exact verified facts from our receipts AND check existing `#167` so no earlier verified Erdős solve/record is dropped!).
   - Must include at minimum (verify exact numbers & live URLs from disk receipts + GitHub!):
     - **Erdős #901** — Exact lower bounds $m(7) \ge 135$, $m(8) \ge 276$, $m(9) \ge 565$ (improving the Grill–Linzmayer and Nov 2026 SII records by $+4$, $+9$, $+22$; tying $m(6) \ge 67$, plus $m(5) \ge 33$) → [math0#170](https://github.com/Foundation-0/math0/pull/170).
     - **Erdős #840 / First Autoconvolution Constant $C_{1a}$** — Exact rational upper bound $C_{1a} < 1.502664611731$ (improving both Wright's `teorth/optimizationproblems` table entry and Kang's `#1072` 524,288-cell bound by $> 8796 \times 10^{-15}$) → [math0#170](https://github.com/Foundation-0/math0/pull/170) (also link the `teorth/optimizationproblems` PR if `scratch/teorth_1a_pr_receipt.txt` already exists!).
     - **Erdős #307** — Improved prime-count split lower bounds over Bonfioli (`v1.78.4`): 3 primes on one side force $\ge 213$ total primes (was `211`); 4 primes on one side force $\ge 70$ total primes (was `66`) → [math0#169](https://github.com/Foundation-0/math0/pull/169).
     - **Erdős #142** — Tightened 5D torus upper bound to $424 \le r_4((\mathbb{Z}/4\mathbb{Z})^5) \le 450$ (improving prior `476` upper bound by `26`), sharp `424` at the maximum `24` compatible separated fibres, plus growing prime-length MRST plateau → [math0#168](https://github.com/Foundation-0/math0/pull/168) (and upstream verification PRs [erdos142-z4-4-exact128-hadamard#1](https://github.com/0thernes/erdos142-z4-4-exact128-hadamard/pull/1), [erdos142-mrst-all-prime#1](https://github.com/0thernes/erdos142-mrst-all-prime/pull/1)).
     - **Erdős #203** — Disproved the proposed `0.713` coverage ceiling at period `5,040` (`18,217,229 / 25,401,600 ≈ 0.71717` attained, exact upper bound `537,371 / 725,760`), plus unconditional finite-cover obstruction requiring $\ge 2{,}137$ distinct primes $p > 10^6$ with $d_p > 20{,}000$ → [math0#166](https://github.com/Foundation-0/math0/pull/166).
     - **Erdős #160** — Verified $h(98) \le 8$ (exact classification of the 2 minimal 4-substitution repairs of Schluer's 97-word), explicit $h(N) \le 3 (N/4)^{\log_{21727}(102)}$ verified over `472,040,802` directed APs, and proposed improved asymptotic bound $\log h(N) = O((\log N)^{13/14}\log\log N)$ (explicitly marked *under independent review* unless `scratch/v2_blinded_audit_erdos160_receipt.txt` already confirms `PASS`!) → [incentre-lattices#135](https://github.com/Foundation-0/incentre-lattices/pull/135).
     - **Erdős #1084** — Unconditional exact rational kissing-boundary defect coefficients $c_3 = 7/2$, $c_4 = 16/5$, $c_8 = 71667/10000$, $c_{24} = 200841/10000$ in $f_d(n) < \frac{\tau_d}{2}n - c_d n^{1-1/d}$ → [incentre-lattices#134](https://github.com/Foundation-0/incentre-lattices/pull/134).
     - **Any earlier verified Erdős solves/disproofs/records from `#167`** (check `scratch/erdos_portal/MATH0_ERDOS_TRACKER_ISSUE.md` and live `#167` — e.g., `#1052`, `#281`, `#317`, `#287`, `#1088`, `#652`, etc., putting genuine solves/disproofs/records in Section 1 and genuine partial progress/obstructions in Section 2!).
     - Also include any Wave 2D/2E receipts (`erdos_wave2d_634_receipt.txt`, `erdos_wave2d_1100_1095_receipt.txt`, `erdos_wave2e_149_61_receipt.txt`) if they exist on disk before you publish!
3. **`## Meaningful Progress on Open Problems`**
   - Concise, readable mathematical entries (1–2 crisp sentences each + direct link to the PR/proof!) for every open Erdős problem where we proved a real obstruction, finite classification, sharper constant, or structural theorem (`#217`, `#1088`, `#317`, `#287`, `#668`, `#28`, `#107`, plus `#1150` finite order-16 Hadamard certification noting the Sept 2026 prior negative resolution, plus earlier open-problem progress from `#167`, plus any newly landed Wave 2D/2E results!).
4. **WHAT TO EXCLUDE (STRICT ZERO-NOISE RULE!):**
   - **NO** PR merge-gate / CI status / review-required / branch-name / commit-SHA tables!
   - **NO** "Repos linked", "GitHub links verified", "Verification hygiene", "Appendix / Source Index / Revision Index" comments!
   - **NO** upstream repo housekeeping chatter or non-Erdős infrastructure items!
   - **NO** internal IDs (`LPI-*`, `SOP-*`, `STRIKE-*`, `Wave`, `O01..O12`, `P698..P702`, `CS-*`, `EXP-*`), **NO** host paths (`[REDACTED_SECRET:unix_home_path]`), **NO** AI vendor/model names!
   - Keep the ENTIRE issue concise, scannable, well under ~10,000 characters (a single crisp page — ZERO appendix comments!).

## Execution Steps
1. Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/MATH0_ERDOS_TRACKER_ISSUE.md` AND the Wave 2 receipts in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/` (`erdos_wave2*_receipt.txt`, `teorth_1a_pr_receipt.txt` if present, `v2_blinded_audit_erdos160_receipt.txt` if present).
2. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and write the clean issue body in Raz's voice (British spelling where natural, direct mathematical prose, honest about open scope).
3. Save the draft to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/MATH0_ERDOS_CLEAN_TRACKER.md`.
4. Verify every URL in the draft returns HTTP 200 and scan for zero internal IDs / host paths / AI names / repo-ops noise.
5. Open the new issue on `Foundation-0/math0` (`gh issue create -R Foundation-0/math0 --title "Erdős Problems — Solves, Records, and Open-Problem Progress" --body-file ...`).
6. Close `Foundation-0/math0#167` cleanly (`gh issue close 167 -R Foundation-0/math0 --reason "not planned" --comment "Replaced by #<NEW_NUM> for a simpler overview focused directly on solves, records, and open-problem progress."`).
7. Write exact 1-per-line receipt (`<=14L`) to BOTH:
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_erdos_clean_issue_receipt.txt`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_erdos_clean_issue_ext_receipt.txt`
   Include: `NEW_ISSUE_URL`, `NEW_ISSUE_NUMBER`, `OLD_ISSUE_CLOSED=https://github.com/Foundation-0/math0/issues/167`, `SOLVES_AND_RECORDS_COUNT`, `OPEN_PROGRESS_COUNT`, `BODY_CHARS`, `LINKS_VERIFIED`, `HYGIENE=PASS`, `PYCACHE=0`.
