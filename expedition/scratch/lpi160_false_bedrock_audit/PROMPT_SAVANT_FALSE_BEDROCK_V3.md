# LPI-160 Corpus Expedition V3: 3-Turn Fast Recursive False-Bedrock Audit

## STRICT 3-TURN EXECUTION PLAN (FOLLOW EXACTLY — DO NOT DEVIATE)
Each model turn with ~286K tokens takes ~45–60s. To guarantee completion well inside the budget:
- **Turn 1 (READ ONLY — ALL 4 IN PARALLEL):** Issue 4 parallel `read` calls on `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi160_false_bedrock_audit/CORPUS_FALSE_BEDROCK_PACKET_COMPACT.md`:
  1. `offset=1, limit=2000`
  2. `offset=2001, limit=2000`
  3. `offset=4001, limit=2000`
  4. `offset=6001, limit=2000`
  **STOP READING AFTER TURN 1!** Do NOT run shell commands, do NOT read any other repo files, do NOT run Python scripts. Everything you need (all 7 ledgers + 359 scratch summaries with exact `L<n>` line numbers) is already inside `CORPUS_FALSE_BEDROCK_PACKET_COMPACT.md`.
- **Turn 2 (WRITE FIRST):** Write BOTH files in parallel:
  1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi160_false_bedrock_audit/SUMMARY_SAVANT_FALSE_BEDROCK.md` (strictly `<= 35` lines: Top 10 ranked False-Bedrock misses with exact `file:L...` ref + `false wall -> peeled operator`, count of confirmed True Bedrocks, and top cross-corpus blind spot).
  2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi160_false_bedrock_audit/FALSE_BEDROCK_CANDIDATES.json` (valid JSON object with `candidates` array [12-15 items] and `true_bedrocks` array [>=6 items]).
- **Turn 3 (WRITE FULL REPORT):** Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi160_false_bedrock_audit/REPORT_SAVANT_FALSE_BEDROCK_EXPEDITION.md` (~12–20 KB crisp, high-density technical report), then STOP.

## Analytical Mission: Recursive False-Bedrock Peeling (4-Test Sieve)
Audit the entire corpus packet to uncover **every major theorem, mechanism, or ML/physics/math breakthrough we walked past by stopping at False Bedrock**:
- **True Bedrock:** Irreducible physical/logical/information-theoretic limit (Kolmogorov/Rice, Shannon, Landauer, Gödel/Lawvere, or tight unconditional impossibility proof).
- **False Bedrock:** A stopping wall (`FALSIFIED`, `KILLED`, `PARTIAL`, `OBSTRUCTION`, `WALL`, `DROPPED`, `SURPRISE`, `STALLED`) caused by:
  * **T1** Prototype/capacity/bug friction,
  * **T2** Basis/metric/coordinate/representation trap (e.g., Euclidean squared vs Green, scalar vs Pontryagin characters, raw tuples `O(N^k)` vs pushforward `O(Nd^2)`),
  * **T3** Un-dualized / un-lifted / un-inverted obstruction (primal kill not peeled into dual certificate, symmetry quotient, or phase-boundary classifier),
  * **T4** Local L1/L2 stopping (stopped at one narrow fail or pass without peeling the parent generating law).

## Required Content (Zero Vocabulary Smuggling, Explicit Math Only)
- **Top 12–15 Ranked False-Bedrock Resurrections** spanning Math / Erdős / Number Theory / Physics / Continuum / Fractals / ML (`SiliQuant`/`Weft`/`SiliSense`/`Model Specializer`) / Bayt al-Hikma / Aletheia. Each entry MUST give:
  1. Exact citation (`file:L...`, Track/LPI/AUDIT ID) from the packet.
  2. Original stopping wall (exact verdict, number, or formula).
  3. Recursive Why-Peel (`L1 -> L5`) + Sieve tag (`T1`/`T2`/`T3`/`T4`).
  4. **Your own concrete mathematical shot:** exact repaired operator/theorem/lifting (explicit equation, NO vague prose).
  5. **1-shot falsifiable kill gate** + estimated yield (`HIGH`/`MED`) + target repo.
- **Confirmed True Bedrock Calibration List (>= 6 items):** Past kills/obstructions in the packet that genuinely ARE True Bedrock and must NOT be reopened.
- **Cross-Corpus Puzzle Artwork / Meta-Pattern:** The single recurring blind spot in our methodology that caused most early stops at False Bedrock.
