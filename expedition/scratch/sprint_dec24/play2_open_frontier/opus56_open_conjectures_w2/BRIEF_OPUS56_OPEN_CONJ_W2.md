# Pure Mathematics & Init-Only Lean 4.37.1 Open-Conjecture Attack (Wave 2)

Attack a genuinely open conjecture from `google-deepmind/formal-conjectures` (`N0` verified open across `1337isnot1337/solved-conjectures` and PR threads), produce a complete unconditional mathematical resolution (proof OR explicit counterexample/disproof), and certify it in an `Init`-only Lean 4.37.1 package (`[propext, Quot.sound]` only, zero Mathlib, zero `sorry`, zero `Classical.choice`, `leanchecker --fresh` RC=0).

## Primary & Secondary Targets (All Raw Papers & Diffs Already On Disk!)
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_open_conjectures_w2/OPEN_CONJECTURES_W2_DOSSIER.md` and the exact source files in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_open_conjectures_w2/raw/`.

### Target A (FAST HIGHEST-LEVERAGE CHECK FIRST — Existential Open Question!)
- **Nontrivial Cycle-Wilf Equivalence (`arXiv:2612.29990` Question 7.1 · `google-deepmind/formal-conjectures#12708/#12709`):**
  - Raw files: `raw/finalists_exact_diffs.txt` (`#12709` diff), `raw/arxiv_2612.29990.txt`, `raw/cycle_wilf_k6_n10_analysis.txt`, `raw/cycle_wilf_fixedpoint_phenomenon.txt`, `raw/cycle_wilf_candidates_k6.txt`.
  - **Question 7.1:** Does there exist `k > 0` and `σ, τ ∈ S_k` with `cav_n(σ) = cav_n(τ)` for ALL `n ∈ ℕ`, and `τ ∉ {σ, σ⁻¹, rc(σ), rc(σ)⁻¹}`?
  - **CRITICAL LEAD ALREADY IN `raw/`:** Four explicit `k = 6` fixed-point + 5-cycle pairs already match `cav_n(σ) = cav_n(τ)` for every `n ≤ 10` (`3,628,800` permutations)!
  - **Stage A Protocol (spend up to 15-20 min here first):**
    1. Read `raw/cycle_wilf_fixedpoint_phenomenon.txt`, `raw/cycle_wilf_k6_n10_analysis.txt`, and `raw/arxiv_2612.29990.txt` (§2.1, §4.1, Question 7.1) carefully — verify the EXACT definition of `CycleContains` in BOTH the paper and PR `#12709` Lean diff (beware subtle edge cases like fixed points / cycle deletion / standardization!).
    2. Analyze mathematically WHY those `k = 6` pairs match through `n = 10`! Is there an **exact all-`n` bijection on `S_n`** preserving `¬CycleContains π σ ↔ ¬CycleContains φ(π) τ` (for example, a cycle-by-cycle involution or block reversal acting independently on non-fixed cycles vs fixed points, or an explicit generating-function / insertion equivalence)?
    3. Test adversarial `n = 11` (or smaller/structured witnesses) if uncertain — NEVER claim all-`n` equality from finite `n ≤ 10` alone!
    4. **If you find a rock-solid, 100% rigorous ALL-`n` mathematical proof** (explicit witness `(k, σ, τ)`, proof that `τ ∉ {σ, σ⁻¹, rc(σ), rc(σ)⁻¹}`, AND unconditional proof `∀ n, cav_n(σ) = cav_n(τ)` matching BOTH `arXiv:2612.29990` AND PR `#12709`'s exact Lean definition): **LOCK ONTO TARGET A AND FORMALIZE THE COMPLETE PROOF IN `Init`-ONLY LEAN 4.37.1!**

### Target B (IMMEDIATE PIVOT IF TARGET A FAILS AT `n=11` OR COLLAPSES TO A TRIVIAL/KNOWN SYMMETRY)
- **Rajchgot Generating-Function Polynomial Numerator (`arXiv:2612.29788` Conjecture 5.11 · `google-deepmind/formal-conjectures#12712/#12713`):**
  - Raw files: `raw/finalists_exact_diffs.txt` (`#12713` diff), `raw/arxiv_2612.29788.txt` (§5 Conj. 5.11, Remark 5.12, Table 1), `raw/quick_checks.txt`.
  - **Conjecture 5.11:** For ALL `i, j ∈ ℕ`, `V_{i,j}(x) := ∑_{n≥1} #{w ∈ S_n : raj(w) = inv(w) + i ∧ raj(w) = maj(w) + j} x^n` satisfies `V_{i,j}(x) * (2x - 1)^{i+1} * (x - 1)^j ∈ ℤ[x]`.
  - **Attack:** Follow Remark 5.12's transfer-graph / finite-state decomposition (directed graphs with `i` double self-loops, `j` single self-loops, no other directed cycles -> transfer matrix `(I - x A)^{-1}` has denominator dividing `(1 - 2x)^{i+1} (1 - x)^j`, or check if the exponent is `i+1` vs `i` carefully!), prove the universal `(i, j)` theorem rigorously (or find a genuine counterexample if false for some `(i, j)`!), cross-check against Table 1 and exact Python enumeration, and formalize unconditionally in `Init`-only Lean 4.37.1!

## Strict Mathematical, Lean & Hygiene Standards
- Output directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_open_conjectures_w2/deliverable/` (create work scripts in `work/`).
- **Lean 4.37.1 `Init`-only ONLY:** `"packages": []`, toolchain `leanprover/lean4:v4.37.1`. ZERO Mathlib, ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO `native_decide`, ZERO `Lean.ofReduceBool`, ZERO `Lean.trustCompiler`, ZERO `Classical.choice` (remember: avoid `List.getD` and `Int` `!=`; use structural recursion and `!decide (a = b)`).
- **Exact Statement Fidelity:** Your main Lean theorem MUST faithfully match the exact mathematical definition in the target paper and `formal-conjectures` PR diff (verify every quantifier, base index, and edge case; zero vacuous definitions!).
- **Lean Pool Guard:** Wrap EVERY `lake build`, `lake env lean`, and `leanchecker --fresh` command with:
  `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --pool lean --wait-seconds 600 -- <cmd>`
  Run `lake build --wfail`, `AxiomAudit.lean` (iterating ALL package declarations via `Lean.collectAxioms`, asserting `[propext, Quot.sound]` only), and `lake env "$HOME/.local/bin/leanchecker" --fresh <RootModule>` as separate synchronous commands.
- **External Prose (`apros`):** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` before writing `deliverable/README.md`. Verify `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict deliverable/README.md` passes `0/0` (zero em dashes, zero internal IDs, zero host paths).
- **Clean Deliverable:** Delete `deliverable/.lake/` after final `leanchecker --fresh` verification (and isolated-copy verification), write `deliverable/SHA256SUMS` and verify `(cd deliverable && sha256sum -c SHA256SUMS)` passes 100%.
- **Final Report:** Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_open_conjectures_w2/OPUS56_OPEN_CONJ_W2_REPORT.md` (<= 55 lines) with honest status (`STATUS: COMPLETE` only if 100% built, axiom-audited `[propext, Quot.sound]`, `leanchecker --fresh` RC=0, `apros 0/0`, `SHA256SUMS` OK; else `STATUS: INCOMPLETE` with exact resume checklist), which target was solved (and why if pivoted), exact proof outline, exact module/theorem/axiom/runtime counts, and exact independent Python cross-check results!
