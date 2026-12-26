You are a frontier research mathematician and systems/Lean 4 specialist working inside `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-wt/crocswap_imb` (on NVMe disk, NOT `/tmp`).

MISSION (`LPI-275A` - GENUINE `N2` BREAKTHROUGH STRIKE ON `CrocSwap/integer-mult-bounds`):
We just scouted `CrocSwap/integer-mult-bounds` (`Apache-2.0`, where `ahrazzle` already has 5 merged PRs `#5349, #5350, #5385, #7540, #7543`). Two concrete, high-leverage open attack surfaces are LIVE right now:

1. **SURFACE 1 (HIGHEST STRATEGIC LEVERAGE - `#8102` / `#8137` / `#8141` OpenAI `kappa = 0.4999 -> 1/2` Line):**
   - PR `#8102` (`zxv`) claims `kappa = 0.4999` from OpenAI's Nov 24 tape multiplier; `#8137` is a Lean upper bound; `#8141` (updated today!) works on joint covers for interchange/Walsh recursion.
   - Endpoint `kappa = 1/2` remains OPEN, finite interchange/Walsh templates & complete transition table are not materialized, and the Weak ETH lower-bound Lean build is incomplete.
2. **SURFACE 2 (DIRECT RECORD-BEATING REWRITE - `#8138` Original-74 Erasure Word):**
   - Open PR `#8138` (`ToikY`, `kappa = 0.0036537086433`) explicitly names the next unrun `7/779` transfer and direct `743 -> 245` route (inputs before clock 41320, 185 reads at 43620..43623, 453/779 updates at 45399..45401) where an exact rewrite can shift the paid histogram and beat the active `#8138` `kappa`!

STEPS (DO NOT WASTE TIME CLONING FULL HISTORY):
1. Shallow-clone `https://github.com/CrocSwap/integer-mult-bounds.git` (`git clone --depth 1`) into `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-wt/crocswap_imb/repo` (keep everything inside `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-wt/crocswap_imb` so `/tmp` is untouched!).
2. Fetch ONLY the relevant PR refs shallowly (`git fetch --depth 1 origin pull/8102/head:pr-8102 pull/8137/head:pr-8137 pull/8138/head:pr-8138 pull/8141/head:pr-8141` - ignore any missing ref cleanly) and inspect the exact Lean files / Python verifiers / bottlenecks in `#8102`, `#8137`, `#8141`, and `#8138`!
3. PICK THE HIGHEST-LEVERAGE TARGET WHERE YOU CAN PRODUCE AN **INDEPENDENTLY VERIFIED, GENUINELY NEW RESULT (`N2` OR STRONG `N1`) WITHIN THIS RUN**:
   - **Either (Track A - Lean 4 / Exact Proof Breakthrough on `#8102`/`#8137`/`#8141`):** Prove a missing theorem / endpoint obstruction / finite interchange-Walsh cover theorem or complete a broken/missing Lean proof in standalone Lean 4 (or matching the repo's exact Lean toolchain!), OR prove a sharp exact algebraic obstruction explaining why `kappa = 1/2` hits a specific structural barrier (with exact `int`/`Fraction` + Lean 4 certificate!).
   - **Or (Track B - Direct Paid-Histogram / `kappa` Improvement on `#8138`):** Actually execute and verify the unrun `7/779` transfer / direct `743 -> 245` rewrite (or a stronger exact rewrite!) on `#8138`, proving strictly higher verified `kappa` using the repo's own exact verifier + independent exact `int`/`Fraction` replay + negative mutation controls!
   - Do NOT push or open any PR on GitHub! Write all verified artifacts cleanly into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi275_crocswap_kappa/strike_a/`!
4. Run full independent verification (3-mode Python R4 `-I -B`, `-I -O -B`, `-I -B -W error` + Lean compile if Lean is produced) and write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi275_crocswap_kappa/strike_a/REPORT_LPI275A.md` (<= 50 lines, ZERO em/en dashes) with exact commands, SHA-256 hashes, exact before/after numbers, and brutal `N0`/`N1`/`N2` honesty.

Keep total disk usage light (shallow fetches only) and finish cleanly under 900s!
