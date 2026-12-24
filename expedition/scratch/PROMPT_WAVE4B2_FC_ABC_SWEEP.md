You are running a fast, read-only static sweep over `google-deepmind/formal-conjectures` to build a complete, ranked catalog of ALL open Erdős problems that are closable via the ABC conjecture (`Theorems.abc` / `of_abc`) under the Wave 4A-1 **2B Partition Criterion**.

Target directory (read-only): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/_sources/formal-conjectures/FormalConjectures/ErdosProblems/`
Also check `FormalConjectures/Wikipedia/` or `FormalConjectures/Other/` if any ABC-adjacent problems (e.g. Pillai, Catalan, Brocard, Fermat-Catalan, Szpiro, Hall, Beal) live there!

The 2B Partition Criterion:
ABC (`c ≤ K(ε) · rad(abc)^(1+ε)`) closes a problem iff:
(a) Conclusion is finiteness (`Set.Finite`, `Finite`, `∃ N, ∀ n ≥ N, ...`, `Filter.Tendsto ... atTop`) or upper bound on growth/count (NOT existence/infinitude like `Set.Infinite`, unless negating an infinitude of high-quality abc triples), AND
(b) On the problem's integer equation/family `a + b = c`, `limsup log rad(abc) / log c < 1` (e.g. powerful / squarefull / `k`-full numbers, high powers `x^k + y^m = z^n`, factorials `n! ± 1` where `rad(n!) ≤ 4^n << n!`, consecutive smooth/powerful numbers, Brocard `n! + 1 = m^2`, Pillai `a^x - b^y = c`, Hall `|x^3 - y^2|`, etc.).

Instructions:
1. Write a clean Python 3 script (in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/scan_fc_abc_targets.py`, run with `python3 -I -B`) to scan EVERY `.lean` file in `ErdosProblems/` (and check `Wikipedia/`/`Other/` briefly):
   - Extract: filename, problem number, whether it is open (`category research open` + contains `sorry`), theorem names, keywords matched (`Powerful`, `Squarefull`, `primeFactors`, `factorial`, `radical`, `Finite`, `Infinite`, `Tendsto`, `pow`, `gcd`, `Coprime`, `Nat.Prime`, `consecutive`, `Brocard`, `Pillai`, `Catalan`, `Fermat`).
   - Exclude problems we ALREADY proved (`936`, `977` factorial) or are currently running in Wave 4A-2 (`367`, `935`, `373`, `393`, `208`) — list them in a separate "Already Proved / In Flight" table so nothing is missed!
2. Inspect the top 20–30 NEW candidate `.lean` files directly (read their exact Lean statements!) and classify each honestly into:
   - `TIER_A_IMMEDIATE_ABC`: Clean `of_abc` + unconditional closure via `Theorems.abc` in `<200` LoC of Lean (verify the exact `rad` bound `limsup log rad / log c < 1`!).
   - `TIER_B_REQUIRES_AUX`: Needs ABC + known classical lemma (e.g. Baker/S-unit/Pell/smooth-count/Thue-Siegel) — state exactly what auxiliary lemma is needed.
   - `TIER_C_OBSTRUCTED`: Fails criterion (a) or (b) — give 1-line mathematical reason.
3. Write TWO files in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/`:
   - `FC_ABC_CLOSABLE_CATALOG.md` (full ranked catalog with exact theorem names, signatures, and 2B mathematical justification)
   - `FC_ABC_CLOSABLE_SUMMARY.md` (STRICTLY `<=30` lines executive summary: total files scanned, count open, top 10 NEW Tier-A immediate ABC targets ranked by ease + impact!).
