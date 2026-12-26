# Independent Adversarial Audit of a Proposed Lean 4 Proof of Taletskii's k=3 Domination Theorem

- **Scope:** Strictly pure finite combinatorics, graph theory, and Lean 4 formal verification.
- **Environment:** Read-only audit of the 3 files inside `$HOME/.cache/aletheia-snaps/taletskii_audit/` (`TaletskiiDomination.lean`, `TaletskiiDominationReport.md`, `verify_oracle.py`). Do NOT search outside `$HOME/.cache/aletheia-snaps/taletskii_audit/`. CPU-only (`CUDA_VISIBLE_DEVICES=""`).

## Your Role (Adversarial Referee for *Sbornik: Mathematics* / *Journal of Combinatorial Theory, Series B*)
A proposed formal proof claims to resolve the remaining `k = 3` case of D. S. Taletskii's 2023 conjecture (*Sbornik: Mathematics* 214(11), 1627–1650): for every finite simple graph `G` with average degree at most `3` (`2|E| <= 3|V|`), the number of `3`-dominating sets is at most the number of independent sets (`d_3(G) <= i(G)`), with equality iff `G` is `3`-regular, via a stronger varying-demand inequality `D_r(G) <= (11/9)^{2|E| - sum r_v} i(G)` for `0 <= r_v <= 3`.

**Be ruthlessly skeptical.** Try to BREAK the formalization, definitions, boundary cases, or mathematical claims:
1. **Definition Fidelity Audit (Zero Cheating / Zero Vacuity):**
   - Inspect `nb`, `demandSets`, `dominatingSets`, `independentOn`, `independentSets`, `twoCliques`, `taletskii_threshold`, `varying_threshold`, `demand_bound`, and `demand_comparison` in `TaletskiiDomination.lean`.
   - Does `dominatingSets G S k` match the EXACT standard definition of `k`-dominating sets of the induced finite simple graph `G[S]` (every `v ∈ S \ D` has at least `k` neighbors in `D`, including `D = ∅`, `D = S`, isolated vertices, disconnected graphs, empty graph `S = ∅`)?
   - Does `independentSets G S` match the EXACT standard definition of independent sets of `G[S]` (including `∅`, singletons)?
   - Are there ANY hidden hypotheses, typeclass traps (`DecidableRel`, `Fintype`, universe issues, `SimpleGraph` self-loop assumptions), or vacuous implications in `taletskii_threshold` or `varying_threshold`?
   - Check the equality condition `∀ v ∈ S, (nb G S v).card = k` carefully: what happens when `S = ∅`? What happens when `k = 0`? Does `taletskii_threshold` hold literally for `k = 0, 1, 2, 3` and fail for all `k >= 4`?
2. **Proof & Technical Soundness Audit:**
   - Check for ANY `sorry`, custom `axiom`, `native_decide`, `unsafe`, `implemented_by`, or suspicious `decide +kernel` calls (and check whether `decide +kernel` is restricted purely to finite counterexample verification vs universal claims!).
   - Inspect the core branching/potential proof (`base_bound`, `high`, `cap_one`, `demand_count`, `demand_bound`, `demand_comparison`) for conceptual clarity, correctness, and whether the `11/9` rate can be simplified or tightened!
   - Inspect `verify_oracle.py` for zero bare assertions, zero floating-point drift, and whether the census claims in `TaletskiiDominationReport.md` actually match what `verify_oracle.py` checks.
3. **Verdict & Recommendations:**
   - Emit an explicit top-line verdict (`VERDICT: PASS`, `VERDICT: PASS_WITH_MINOR_NOTES`, or `VERDICT: FAIL`) and return your complete referee report (`<=60L`, crisp and dense, citing exact file & line numbers) directly in your final response. Do NOT write or modify any files.
