# SOP-27 Recursive Why-Peel, Prior-Art Verification & SOP-22 Unlock Horizon: `LubellMulticolour` (+ `#12704`/`#12705`/`#12714` Check)

Perform a rigorous **SOP-27 Recursive "Why?" Peel** (with T1–T4 false-bedrock sieve), **Law 4 Prior-Art & Issue Verification**, and **SOP-22 Unlock Horizon (`U-1..U-5`)** on `LubellMulticolour`.

## Primary Files to Read
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_lubell_triple/OPUS56_LUBELL_TRIPLE_REPORT.md`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_lubell_triple/deliverable/README.md`
3. The new Lean files in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_lubell_triple/deliverable/LubellMulticolour/` (`Values.lean`, `Upper.lean`, `Gap.lean`, `Middle.lean`, and any others).

## Four Core Tasks
1. **Peel the Sporadic $n = 6, k = 4$ Anomaly (`six_value`: $4 + \frac{2}{\binom{6}{3}} = \frac{41}{10}$ vs `near_value`: $k + \frac{1}{\binom{n}{2}}$ for $n \ge 5, n \neq 6$):**
   - Why does $n = 6, k = 4$ beat $4 + \frac{1}{\binom{6}{2}} = 4 + \frac{1}{15}$ by jumping to $4 + \frac{2}{\binom{6}{3}} = 4 + \frac{1}{10}$?
   - Notice $\frac{2}{\binom{n}{3}} > \frac{1}{\binom{n}{2}} \iff n < 8$ — so arithmetically $n = 7$ STILL satisfies $\frac{2}{\binom{7}{3}} = \frac{2}{35} > \frac{1}{21} = \frac{1}{\binom{7}{2}}$!!
   - **SO WHY DOES $n = 7, k = 5$ NOT ACHIEVE $5 + \frac{2}{\binom{7}{3}}$?!** Peel this to the exact structural obstruction in `Values.lean`/`Upper.lean`/`Gap.lean`/`Middle.lean`! What exact algebraic/combinatorial coincidence occurs at $n = 6$ (middle layer $3 = n/2$, self-complementary 3-sets, 2 heavy colours on pairs + 2 middle-layer colours, etc.) that breaks at $n = 7$?
2. **Peel `heavy_colour`, `anti_gap`, `pair_gap`, and `multicolour_equality` (SOP-27 + T1–T4 False-Bedrock Sieve):**
   - Strip domain labels (`Stage A -> B`): what is the bare operator behind `heavy_colour` (at most 2 of $k$ legal colours can exceed LYM weight 1 because every heavy colour consumes an entire $\{x\}$-or-$\{x\}^c$ transverse slice across all $n$ elements!)?
   - What is the bare operator behind `anti_gap` (an antichain with sizes $\ge j$ containing some but not all $j$-sets loses at least $1/\binom{n}{j}$)? Does it generalize cleanly to arbitrary weighted posets / regular bipartite shadow inequalities (Kruskal-Katona / LYM shadow gap)?
   - Check T1–T4 false-bedrock traps: e.g. are `k = n - 2` equality cases or weight-1 legal family classification genuinely open/hard or immediate corollaries?
3. **Verify Exact `google-deepmind/formal-conjectures` Issues (`#12704`, `#12705`, `#12714`) & Public Prior-Art Status:**
   - Using `gh api` (read-only! NEVER post anything!), inspect the title, body, and comments of `google-deepmind/formal-conjectures` issues `#12704`, `#12705`, and `#12714`.
   - Clarify the `#12704` vs `#12705` issue number discrepancy (notice our prior note said `#12704`, while the report mentions `#12705` and an existing public comment omitting `isitsolved/lean-receipts`!). Report exact titles, arXiv IDs, comment counts, and whether `#12714` (`arXiv:2612.40025`) is still genuinely open and uncontested.
4. **SOP-22 Unlock Horizon (`U-1..U-5`) & Exact Cross-Track Seams (Law 5 — Zero Smuggling!):**
   - Check genuine bare-operator overlaps with our other `Foundation-0/math0` studies (`LubellRigidity`, `QldpcHolonomy`, `OreStrong`, `Ramsey`, etc.) ONLY via typed objects/invariants.
   - Rank top 3 concrete follow-up theorems (`U-5`).

## Output Requirement
Write your complete analysis to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_lubell_triple/SOP27_WHY_PEEL_LUBELL_MULTICOLOUR.md`

Keep concise (`<= 150` lines), cite exact `file:line` references, include a T1–T4 Sieve table and exact `formal-conjectures` issue status table. Do NOT modify any files in `deliverable/` and do NOT post to GitHub.
